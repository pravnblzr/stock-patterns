import 'dotenv/config';
import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import express from 'express';
import cors from 'cors';
import { WebSocketServer } from 'ws';

import {
  NSE_EQUITIES,
  NSE_INDICES,
  NSE_SECTORS,
  DEFAULT_LIQUID_SYMBOLS,
  normalizeSymbol,
  getInstrumentBySymbol,
  isIndexSymbol,
  toFyersSymbol,
  toYahooSymbol,
  searchUniverse,
} from './server/nseUniverse.js';

import {
  configureFyers,
  getFyersCredentialsInternal,
  getProviderStatus,
  getHistoricalCandles,
  getMarketUniverseCandles,
  getQuotes,
  getMarketDepth,
  getStockNews,
  getGeneralMarketNews,
} from './server/marketDataService.js';

import {
  fyersWebSocket,
  connectFyersWs,
  reconnectFyersWs,
  getFyersWsStatus,
  subscribeDataSymbols,
  unsubscribeDataSymbols,
  subscribeTbtSymbols,
  startFallbackPolling,
  stopFallbackPolling,
} from './server/fyersWebSocket.js';

import {
  toIstDateString,
  normalizeArchiveResolution,
  saveBarArchive,
  startRecording,
  stopRecording,
  getRecorderStatus,
  listArchives,
  loadReplayStream,
  getAvailableDatesForSymbol,
  exportArchiveBundle,
  importArchiveBundle,
} from './server/tickRecorder.js';

import {
  computeIndicators,
  buildRsRankMatrix,
  analyzeStock,
  analyzeUniverse,
  evaluateFilters,
  computeMarketBreadth,
  computeSectorRotation,
} from './server/patternEngine.js';

import { runBacktest } from './server/backtestEngine.js';

import {
  configureGeminiKey,
  getAiStatus,
  generateAiInsight,
} from './server/aiInsights.js';

import {
  getAdminDb,
  getAdminStatus,
  verifyIdTokenMiddleware,
  optionalAuthMiddleware,
  sanitizeForPersistence,
} from './server/firebaseAdmin.js';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const DIST_DIR = path.resolve(__dirname, 'dist');

const PORT = Number(process.env.PORT || 8080);
const HOST = process.env.K_SERVICE ? '0.0.0.0' : '127.0.0.1';

// In-memory universe scan state (real NSE candles only — zero synthetic data)
const universeState = {
  scanning: false,
  progress: {
    completed: 0,
    total: DEFAULT_LIQUID_SYMBOLS.length,
    percent: 0,
    currentSymbol: null,
  },
  candlesBySymbol: {}, // symbol -> Array<Candle>
  analysis: null, // result of analyzeUniverse()
  indexSnapshots: [],
  breadthCache: new Map(), // key -> { ts, data }
  sectorRotation: null,
  prevStageBySymbol: new Map(),
  lastUpdatedAt: null,
  lastError: null,
  provenance: {
    source: 'yahoo_fallback',
    fyersCount: 0,
    yahooCount: 0,
    fetchedAt: null,
    isFallback: true,
    fallbackReason: 'Warming NSE universe cache...',
  },
};

const BREADTH_CACHE_TTL_MS = 10 * 60 * 1000;
const UNIVERSE_REFRESH_INTERVAL_MS = 20 * 60 * 1000;
const UNIVERSE_RANGE = '3Y';

function getMarketSessionIst() {
  const now = new Date();
  const istStr = now.toLocaleString('en-US', { timeZone: 'Asia/Kolkata' });
  const ist = new Date(istStr);
  const day = ist.getDay();
  const mins = ist.getHours() * 60 + ist.getMinutes();
  const serverTimeIst = now.toLocaleString('en-IN', {
    timeZone: 'Asia/Kolkata',
    hour12: false,
    year: 'numeric',
    month: 'short',
    day: '2-digit',
    hour: '2-digit',
    minute: '2-digit',
    second: '2-digit',
  });
  if (day === 0 || day === 6) return { marketSession: 'CLOSED', serverTimeIst };
  if (mins >= 540 && mins < 555) return { marketSession: 'PRE_OPEN', serverTimeIst };
  if (mins >= 555 && mins <= 930) return { marketSession: 'OPEN', serverTimeIst };
  if (mins > 930 && mins <= 960) return { marketSession: 'POST_CLOSE', serverTimeIst };
  return { marketSession: 'CLOSED', serverTimeIst };
}

function toChartCandle(c) {
  if (!c) return null;
  const rawUnix = Number(c.unix);
  const rawTs = Number(c.ts);
  const timeSec = Number.isFinite(rawUnix) && rawUnix > 0
    ? Math.floor(rawUnix)
    : Number.isFinite(rawTs) && rawTs > 0
    ? Math.floor(rawTs > 1e12 ? rawTs / 1000 : rawTs)
    : Math.floor(new Date(c.time || c.date).getTime() / 1000);
  if (!Number.isFinite(timeSec) || timeSec <= 0) return null;
  return {
    time: timeSec,
    ts: Number.isFinite(rawTs) && rawTs > 0 ? (rawTs > 1e12 ? rawTs : rawTs * 1000) : timeSec * 1000,
    date: c.date || toIstDateString(timeSec * 1000),
    open: Number(c.open),
    high: Number(c.high),
    low: Number(c.low),
    close: Number(c.close),
    volume: Number(c.volume || 0),
  };
}

function mapStageToScreenedStock(s, prov) {
  const inst = getInstrumentBySymbol(s.symbol);
  const b = s.base;
  const pivot = b?.pivot ?? s.price;
  const baseLow = b?.lowestLow ?? s.low52w ?? s.price;
  const stopLoss = pivot ? Number((pivot * 0.92).toFixed(2)) : undefined;
  const riskPct = pivot && stopLoss ? Number((((pivot - stopLoss) / pivot) * 100).toFixed(2)) : 8;

  const pattern = b
    ? {
        id: `${s.symbol}_${b.startDate || 'active'}`,
        symbol: s.symbol,
        type: s.screens?.includes('vcp')
          ? 'VCP'
          : s.screens?.includes('blue_sky')
          ? 'BLUE_SKY'
          : s.screens?.includes('multi_year')
          ? 'MULTI_YEAR'
          : s.screens?.includes('ipo_base')
          ? 'IPO_BASE'
          : 'COIL',
        matchedScreens: s.screens || [],
        stage: s.stage || 'forming',
        timeframe: '1D',
        pivotPrice: b.pivot,
        baseLow: b.lowestLow,
        baseHigh: b.highestHigh,
        stopLossPrice: stopLoss,
        riskPct,
        startTs: b.startDate ? new Date(`${b.startDate}T00:00:00Z`).getTime() : 0,
        endTs: b.endDate ? new Date(`${b.endDate}T00:00:00Z`).getTime() : 0,
        startDate: b.startDate,
        endDate: b.endDate,
        breakoutDate: b.breakoutDate,
        breakoutPrice: b.breakoutPrice,
        sessionsSinceBreakout: b.sessionsSinceBreakout,
        contractions: (b.contractions || []).map((c, idx) => ({
          ...c,
          label: c.label || `T${idx + 1}`,
        })),
        markers: [
          ...(b.breakouts || []).map((m) => ({
            ts: m.ts || (m.date ? new Date(`${m.date}T00:00:00Z`).getTime() : 0),
            date: m.date,
            price: m.price ?? b.pivot,
            type: 'breakout',
            rvol: m.rvol,
            note: m.note,
          })),
          ...(b.squats || []).map((m) => ({
            ts: m.ts || (m.date ? new Date(`${m.date}T00:00:00Z`).getTime() : 0),
            date: m.date,
            price: m.price ?? m.high ?? b.pivot,
            type: 'squat',
            rvol: m.rvol,
            note: m.note,
          })),
          ...(b.failedPokes || []).map((m) => ({
            ts: m.ts || (m.date ? new Date(`${m.date}T00:00:00Z`).getTime() : 0),
            date: m.date,
            price: m.price ?? m.high ?? b.pivot,
            type: 'failed_poke',
            rvol: m.rvol,
            note: m.note,
          })),
        ].sort((x, y) => x.ts - y.ts),
        metrics: {
          contractionCount: b.contractionCount ?? (b.contractions?.length || 0),
          contractionDepthsPct: (b.contractions || []).map((c) => c.depthPct),
          baseDepthPct: b.depthPct,
          baseLengthWeeks: b.lengthWeeks,
          baseLengthBars: b.lengthDays,
          distanceToPivotPct: b.distFromPivotPct,
          rsRating: s.rsRating ?? 50,
          relativeVolume: s.rvol ?? 1,
          volumeDryUpRatio: b.volDryUpRatio ?? 1,
          adr20Pct: s.adrPct20 ?? 0,
          atr14Pct: s.atrPct ?? 0,
          rsi14: s.rsi14 ?? undefined,
          tightnessScore:
            b.tightRangePct !== null && b.tightRangePct !== undefined
              ? Math.max(0, Math.min(100, Math.round(100 - b.tightRangePct * 4)))
              : 50,
          qualityScore: Math.max(
            0,
            Math.min(
              100,
              Math.round(
                (s.rsRating ?? 50) * 0.55 +
                  (b.isContracting ? 20 : 0) +
                  (b.hasVolDryUp ? 15 : 0) +
                  (b.isTight ? 10 : 0)
              )
            )
          ),
          aboveSma50: Boolean(s.aboveSma50),
          aboveSma150: Boolean(s.aboveSma150),
          aboveSma200: Boolean(s.aboveSma200),
          pctFromAth: s.distFromAthPct,
          pctFrom52wHigh: s.distFrom52wHighPct,
          pctFrom52wLow: s.distFrom52wLowPct,
          ema21: s.ema?.[21] ?? undefined,
          sma50: s.sma?.[50] ?? undefined,
          sma150: s.sma?.[150] ?? undefined,
          sma200: s.sma?.[200] ?? undefined,
        },
        rationale: [
          b.isContracting ? `Contracting volatility (${b.contractionCount || 0} swings)` : null,
          b.hasVolDryUp ? `Volume dry-up (${b.volDryUpRatio}x vs 50D avg)` : null,
          b.isTight ? `Tight right-side range (${b.tightRangePct}%)` : null,
          b.playedOutReason || null,
        ].filter(Boolean),
        invalidatedReason: b.playedOutReason || undefined,
      }
    : null;

  return {
    ...s,
    stock: {
      symbol: s.symbol,
      fyersSymbol: inst?.fyersSymbol || toFyersSymbol(s.symbol),
      yahooSymbol: inst?.yahooSymbol || toYahooSymbol(s.symbol),
      name: s.name || inst?.name || s.symbol,
      sector: s.sector || inst?.sector || 'Unclassified',
      industry: s.industry || inst?.industry || s.sector || 'Unclassified',
      indices: s.indices || inst?.indices || [],
      exchange: 'NSE',
      ltp: s.price,
      close: s.price,
      changePct: s.changePct,
      volume: s.volume,
      relativeVolume: s.rvol,
      high52w: s.high52w,
      low52w: s.low52w,
      ath: s.ath,
      medianTurnoverCr: s.medianTurnover20 ? Number((s.medianTurnover20 / 1e7).toFixed(2)) : undefined,
      provenance: prov,
    },
    pattern,
    matchedScreens: s.screens || [],
    signalStrength: pattern ? pattern.metrics.qualityScore : s.rsRating ?? 0,
    dailyChangePct: s.changePct ?? 0,
    weeklyChangePct: s.returns?.['1W'] ?? undefined,
    monthlyChangePct: s.returns?.['1M'] ?? undefined,
    lastBarTs: s.date ? new Date(`${s.date}T09:55:00Z`).getTime() : Date.now(),
    provenance: prov,
  };
}

function normalizeBreadthPayload(rawBreadth, provenance) {
  const series = (rawBreadth.series || []).map((p) => {
    const ts = p.date ? new Date(`${p.date}T00:00:00Z`).getTime() : 0;
    return {
      ...p,
      ts,
      pctWithin5Ath: p.pctWithinAth?.[5] ?? 0,
      pctWithin10Ath: p.pctWithinAth?.[10] ?? 0,
      pctWithin15Ath: p.pctWithinAth?.[15] ?? p.pctWithinAthTarget ?? 0,
      pctWithin25Ath: p.pctWithinAth?.[25] ?? 0,
      pctAboveSma10: p.pctAboveSma?.[10] ?? 0,
      pctAboveSma20: p.pctAboveSma?.[20] ?? 0,
      pctAboveSma50: p.pctAboveSma?.[50] ?? 0,
      pctAboveSma100: p.pctAboveSma?.[100] ?? 0,
      pctAboveSma150: p.pctAboveSma?.[150] ?? 0,
      pctAboveSma200: p.pctAboveSma?.[200] ?? 0,
      pctAboveEma10: p.pctAboveEma?.[10] ?? 0,
      pctAboveEma20: p.pctAboveEma?.[20] ?? 0,
      pctAboveEma50: p.pctAboveEma?.[50] ?? 0,
      pctAboveEma150: p.pctAboveEma?.[150] ?? 0,
      pctAboveEma200: p.pctAboveEma?.[200] ?? 0,
      advancers: p.advancing ?? 0,
      decliners: p.declining ?? 0,
    };
  });

  const latest = series[series.length - 1] || null;
  const stageCounts = universeState.analysis?.summary?.stageCounts || {};
  const squatCount = latest?.squats ?? 0;
  const rawRegime = rawBreadth.summary?.regime || 'Unknown';
  const regimeCode = rawRegime.includes('Risk-On')
    ? 'RISK_ON'
    : rawRegime.includes('Constructive')
    ? 'CONSTRUCTIVE'
    : rawRegime.includes('Selective')
    ? 'CHOPPY'
    : rawRegime.includes('Defensive')
    ? 'PRESSURE'
    : 'UNAVAILABLE';

  return {
    window: rawBreadth.window,
    athThresholdPct: rawBreadth.athThresholdPct,
    universeSize: rawBreadth.totalUniverse || 0,
    advancers: latest?.advancers ?? 0,
    decliners: latest?.decliners ?? 0,
    unchanged: latest?.unchanged ?? 0,
    adRatio: latest?.advanceDeclineRatio ?? 0,
    pctConfirmedUptrend: latest?.pctConfirmedUptrend ?? 0,
    pctAboveEma21: latest?.pctAboveEma20 ?? 0,
    pctAboveSma50: latest?.pctAboveSma50 ?? 0,
    pctAboveSma150: latest?.pctAboveSma150 ?? 0,
    pctAboveSma200: latest?.pctAboveSma200 ?? 0,
    new52wHighs: latest?.new52wHighs ?? 0,
    new52wLows: latest?.new52wLows ?? 0,
    breakoutCount: stageCounts.fresh_breakout ?? latest?.breakouts ?? 0,
    climbingCount: stageCounts.climbing ?? 0,
    formingCount: stageCounts.forming ?? 0,
    squatCount,
    failedPokeCount: (universeState.analysis?.stocks || []).reduce(
      (sum, st) => sum + (st.base?.failedPokeCount || 0),
      0
    ),
    playedOutCount: stageCounts.played_out ?? 0,
    regime: regimeCode,
    regimeLabel: rawRegime,
    regimeSummary: latest
      ? `${latest.pctConfirmedUptrend ?? 0}% in confirmed uptrend, ${latest.pctAboveSma50 ?? 0}% above 50D SMA, ${latest.new52wHighs} new 52W highs vs ${latest.new52wLows} lows.`
      : 'Breadth warming up from real NSE daily candles.',
    summary: rawBreadth.summary,
    series,
    indices: universeState.indexSnapshots,
    computedAt: new Date().toISOString(),
    provenance,
  };
}

function normalizeSectorPayload(rawRotation) {
  const sectors = (rawRotation?.sectors || []).map((s, i) => ({
    ...s,
    stockCount: s.count,
    avgChange1D: s.avgDayReturnPct,
    avgChange1W: s.avg1wReturnPct ?? 0,
    avgChange1M: s.avg1mReturnPct,
    avgChange3M: s.avg3mReturnPct,
    avgRsRating: s.avgRs,
    breakoutCount: s.freshBreakouts,
    leaderSymbols: (s.topStocks || []).map((t) => t.symbol),
    rank: i + 1,
    momentumScore: s.rsMomentum,
  }));
  return {
    sectors,
    benchmark: rawRotation?.benchmark || { avgRs: 50, avg1mReturnPct: 0, avg3mReturnPct: 0 },
    allBreakoutsToday: rawRotation?.allBreakoutsToday || [],
  };
}

function normalizeAiInsight(raw, symbol) {
  const score = Number(raw?.convictionScore ?? 50);
  const convictionLabel = score >= 70 ? 'HIGH' : score >= 52 ? 'MODERATE' : score >= 35 ? 'LOW' : 'AVOID';
  const keyLevels = {};
  if (Array.isArray(raw?.levels)) {
    for (const l of raw.levels) {
      const label = String(l.label || '').toLowerCase();
      const numVal = Number(String(l.value || '').replace(/[₹,%+,\s]/g, ''));
      if (!Number.isFinite(numVal)) continue;
      if (label.includes('pivot')) keyLevels.pivot = numVal;
      else if (label.includes('stop')) keyLevels.stop = numVal;
      else if (label.includes('support') || label.includes('sma50') || label.includes('50d')) keyLevels.support = numVal;
      else if (label.includes('target 1') || label.includes('t1')) keyLevels.target1 = numVal;
      else if (label.includes('target 2') || label.includes('t2')) keyLevels.target2 = numVal;
    }
  }
  return {
    ...raw,
    symbol: symbol || raw?.symbol || undefined,
    convictionLabel,
    keyInsights: raw?.keyPoints || [],
    checklist: raw?.actionChecklist || [],
    keyLevels: Object.keys(keyLevels).length > 0 ? keyLevels : undefined,
  };
}

function getScanStatusSnapshot() {
  return {
    scanning: universeState.scanning,
    progress: { ...universeState.progress },
    loadedSymbols: Object.keys(universeState.candlesBySymbol).length,
    totalUniverse: DEFAULT_LIQUID_SYMBOLS.length,
    lastUpdatedAt: universeState.lastUpdatedAt,
    lastError: universeState.lastError,
  };
}

async function refreshIndicesSnapshots() {
  try {
    const syms = NSE_INDICES.map((i) => i.symbol);
    const { quotes, provenance } = await getQuotes(syms);
    universeState.indexSnapshots = quotes.map((q) => {
      const meta = getInstrumentBySymbol(q.symbol);
      return {
        symbol: q.symbol,
        name: meta?.name || q.name || q.symbol,
        yahooSymbol: meta?.yahooSymbol || toYahooSymbol(q.symbol),
        fyersSymbol: meta?.fyersSymbol || toFyersSymbol(q.symbol),
        ltp: q.ltp,
        prevClose: q.prevClose ?? q.ltp,
        change: q.change ?? 0,
        changePct: q.changePct ?? 0,
        high: q.high,
        low: q.low,
        provenance,
      };
    });
  } catch (err) {
    console.warn('[server] Index quote refresh warning:', err.message);
  }
}

let broadcastLiveFn = null;

async function refreshUniverse(forceRefresh = false) {
  if (universeState.scanning) return;
  universeState.scanning = true;
  universeState.lastError = null;
  universeState.progress = {
    completed: 0,
    total: DEFAULT_LIQUID_SYMBOLS.length,
    percent: 0,
    currentSymbol: null,
  };

  try {
    // 1. Refresh indices concurrently with universe scan
    const indicesPromise = refreshIndicesSnapshots();

    const result = await getMarketUniverseCandles({
      symbols: DEFAULT_LIQUID_SYMBOLS,
      resolution: '1D',
      range: UNIVERSE_RANGE,
      concurrency: 7,
      forceRefresh,
      onProgress: (completed, total, currentSymbol) => {
        universeState.progress = {
          completed,
          total,
          percent: Math.round((completed / total) * 100),
          currentSymbol,
        };
      },
    });

    const candlesBySymbol = {};
    const stockRecords = [];

    for (const [sym, data] of Object.entries(result.bySymbol)) {
      if (!data?.candles || data.candles.length < 21) continue;
      candlesBySymbol[sym] = data.candles;
      const inst = getInstrumentBySymbol(sym);
      stockRecords.push({
        symbol: sym,
        name: inst?.name || sym,
        sector: inst?.sector || 'Unclassified',
        industry: inst?.industry || inst?.sector || 'Unclassified',
        indices: inst?.indices || [],
        candles: data.candles,
        provenance: data.provenance,
      });
    }

    if (stockRecords.length > 0) {
      const analysis = analyzeUniverse(stockRecords);
      universeState.candlesBySymbol = candlesBySymbol;
      universeState.analysis = analysis;
      universeState.sectorRotation = computeSectorRotation(analysis.stocks);
      universeState.breadthCache.clear();
      universeState.lastUpdatedAt = new Date().toISOString();
      universeState.provenance = {
        ...result.provenance,
        fetchedAt: universeState.lastUpdatedAt,
      };

      // Broadcast real stage transitions to /ws/live clients
      if (typeof broadcastLiveFn === 'function') {
        for (const s of analysis.stocks) {
          const prev = universeState.prevStageBySymbol.get(s.symbol);
          if (prev && prev !== s.stage) {
            broadcastLiveFn({
              type: 'stage_change',
              payload: {
                symbol: s.symbol,
                name: s.name,
                sector: s.sector,
                fromStage: prev,
                toStage: s.stage,
                date: s.date,
                rsRating: s.rsRating,
                changePct: s.changePct,
                pivotPrice: s.base?.pivot ?? undefined,
                ltp: s.price,
              },
            });
          }
          universeState.prevStageBySymbol.set(s.symbol, s.stage);
        }
      } else {
        for (const s of analysis.stocks) {
          universeState.prevStageBySymbol.set(s.symbol, s.stage);
        }
      }

      console.log(
        `[server] Universe scan complete: ${analysis.summary.scannedCount}/${DEFAULT_LIQUID_SYMBOLS.length} NSE equities ` +
          `(source: ${result.provenance.source}, fresh breakouts: ${analysis.summary.stageCounts.fresh_breakout}, ` +
          `climbing: ${analysis.summary.stageCounts.climbing})`
      );
    }

    await indicesPromise;
  } catch (err) {
    universeState.lastError = err.message;
    console.error('[server] Universe refresh error:', err.message);
  } finally {
    universeState.scanning = false;
  }
}

function getCachedBreadth(window = '1Y', athThresholdPct = 15) {
  const normWin = String(window || '1Y').trim();
  const ath = Math.max(0, Math.min(50, Number(athThresholdPct) || 15));
  const key = `${normWin}:${ath}`;
  const hit = universeState.breadthCache.get(key);
  if (hit && Date.now() - hit.ts < BREADTH_CACHE_TTL_MS) {
    return hit.data;
  }
  const raw = computeMarketBreadth(universeState.candlesBySymbol, {
    window: normWin,
    athThresholdPct: ath,
  });
  const payload = normalizeBreadthPayload(raw, universeState.provenance);
  if (payload.series.length > 0) {
    universeState.breadthCache.set(key, { ts: Date.now(), data: payload });
  }
  return payload;
}

function parseBoolParam(v) {
  return v === true || v === 'true' || v === '1';
}

function parseOptionalNum(v) {
  if (v === undefined || v === null || v === '') return undefined;
  const n = Number(v);
  return Number.isFinite(n) ? n : undefined;
}

function getEffectiveProvenance() {
  return universeState.provenance || {
    source: getFyersCredentialsInternal().configured ? 'fyers_prime' : 'yahoo_fallback',
    fetchedAt: new Date().toISOString(),
    isFallback: !getFyersCredentialsInternal().configured,
  };
}

// =========================================================================
// Express Application
// =========================================================================
const app = express();
app.use(cors({ origin: true, credentials: true }));
app.use(express.json({ limit: '50mb' }));

// Health check responds immediately (<200ms) regardless of background universe warm
app.get('/api/health', (_req, res) => {
  res.json({
    ok: true,
    service: 'patternpulse-nse',
    uptimeSec: Math.round(process.uptime()),
    timestamp: new Date().toISOString(),
  });
});

app.get('/api/status', async (_req, res) => {
  try {
    const provider = getProviderStatus();
    const ws = getFyersWsStatus();
    const recorder = await getRecorderStatus();
    const ai = getAiStatus();
    const firebase = getAdminStatus();
    const { marketSession, serverTimeIst } = getMarketSessionIst();

    res.json({
      ok: true,
      primary: provider.primary,
      fyersConfigured: provider.fyers.configured,
      fyersTier: provider.fyers.configured ? provider.fyers.tier : 'none',
      fyersAppIdMasked: provider.fyers.appIdMasked,
      yahooAvailable: true,
      aiEngine: ai.activeEngine,
      geminiConfigured: ai.geminiConfigured,
      marketSession,
      serverTimeIst,
      provider,
      ws,
      recorder,
      ai,
      firebase,
      scanProgress: getScanStatusSnapshot(),
      lastUpdatedAt: universeState.lastUpdatedAt,
      lastCheckedAt: new Date().toISOString(),
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// -------------------------------------------------------------------------
// Overview (Hero stories + KPI counts + Breadth snapshot + Provenance)
// -------------------------------------------------------------------------
app.get('/api/overview', async (_req, res) => {
  try {
    const prov = getEffectiveProvenance();
    const analysis = universeState.analysis;

    if (!analysis || analysis.stocks.length === 0) {
      return res.json({
        ok: true,
        warming: true,
        scanProgress: getScanStatusSnapshot(),
        kpis: {
          scanned: 0,
          liquid: 0,
          freshBreakouts: 0,
          climbing: 0,
          forming: 0,
          playedOut: 0,
        },
        heroStories: [],
        whatChanged: [],
        indices: universeState.indexSnapshots,
        breadthSnapshot: null,
        sectors: [],
        provenance: prov,
      });
    }

    const screenedAll = analysis.stocks.map((s) => mapStageToScreenedStock(s, prov));

    // Pick diverse real breakout & setup stories across stages/screens for hero carousel
    const fresh = screenedAll
      .filter((s) => s.stage === 'fresh_breakout')
      .sort((a, b) => (b.rsRating ?? 0) - (a.rsRating ?? 0));
    const climbing = screenedAll
      .filter((s) => s.stage === 'climbing')
      .sort((a, b) => (b.rsRating ?? 0) - (a.rsRating ?? 0));
    const forming = screenedAll
      .filter((s) => s.stage === 'forming' && s.pattern)
      .sort((a, b) => (b.rsRating ?? 0) - (a.rsRating ?? 0));

    const heroPool = [];
    const seen = new Set();
    const pushUnique = (item) => {
      if (!item || seen.has(item.symbol) || heroPool.length >= 6) return;
      seen.add(item.symbol);
      heroPool.push(item);
    };

    fresh.slice(0, 3).forEach(pushUnique);
    climbing.slice(0, 2).forEach(pushUnique);
    forming.slice(0, 2).forEach(pushUnique);

    // Attach compact recent daily candles (last 90 sessions) so hero story charts animate immediately
    const heroStories = heroPool.map((item) => {
      const rawCandles = universeState.candlesBySymbol[item.symbol] || [];
      const recent = rawCandles.slice(-110).map(toChartCandle).filter(Boolean);
      const peers = analysis.stocks
        .filter((st) => st.sector === item.sector && st.symbol !== item.symbol)
        .sort((a, b) => (b.rsRating ?? 0) - (a.rsRating ?? 0))
        .slice(0, 4)
        .map((st) => ({
          symbol: st.symbol,
          name: st.name,
          price: st.price,
          changePct: st.changePct,
          rsRating: st.rsRating,
          stage: st.stage,
        }));
      return { ...item, candles: recent, peers };
    });

    const breadthSnapshot = getCachedBreadth('3M', 15);
    const sectorSummary = normalizeSectorPayload(universeState.sectorRotation).sectors.slice(0, 8);
    const sc = analysis.summary.stageCounts;

    res.json({
      ok: true,
      warming: false,
      scanProgress: getScanStatusSnapshot(),
      kpis: {
        scanned: analysis.summary.scannedCount,
        liquid: analysis.summary.liquidCount || analysis.summary.scannedCount,
        freshBreakouts: sc.fresh_breakout || 0,
        climbing: sc.climbing || 0,
        forming: sc.forming || 0,
        playedOut: sc.played_out || 0,
        vcpCount: analysis.summary.screenCounts?.vcp || 0,
        blueSkyCount: analysis.summary.screenCounts?.blue_sky || 0,
        multiYearCount: analysis.summary.screenCounts?.multi_year || 0,
        ipoBaseCount: analysis.summary.screenCounts?.ipo_base || 0,
      },
      latestDate: analysis.summary.latestDate,
      heroStories,
      whatChanged: analysis.whatChanged.slice(0, 20),
      indices: universeState.indexSnapshots,
      breadthSnapshot: {
        regime: breadthSnapshot.regime,
        regimeLabel: breadthSnapshot.regimeLabel,
        pctConfirmedUptrend: breadthSnapshot.pctConfirmedUptrend,
        pctAboveSma50: breadthSnapshot.pctAboveSma50,
        pctAboveSma200: breadthSnapshot.pctAboveSma200,
        new52wHighs: breadthSnapshot.new52wHighs,
        new52wLows: breadthSnapshot.new52wLows,
        advancers: breadthSnapshot.advancers,
        decliners: breadthSnapshot.decliners,
        adRatio: breadthSnapshot.adRatio,
        series: breadthSnapshot.series.slice(-45),
      },
      sectors: sectorSummary,
      provenance: prov,
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// -------------------------------------------------------------------------
// Screens (House screens + custom dials + stage tabs + what changed)
// -------------------------------------------------------------------------
app.get('/api/screens', (req, res) => {
  try {
    const prov = getEffectiveProvenance();
    const analysis = universeState.analysis;

    if (!analysis || analysis.stocks.length === 0) {
      return res.json({
        ok: true,
        warming: true,
        items: [],
        grouped: { forming: [], fresh_breakout: [], climbing: [], played_out: [] },
        stageCounts: { forming: 0, fresh_breakout: 0, climbing: 0, played_out: 0 },
        screenCounts: { vcp: 0, blue_sky: 0, multi_year: 0, ipo_base: 0 },
        sectors: NSE_SECTORS,
        whatChanged: [],
        scanProgress: getScanStatusSnapshot(),
        provenance: prov,
      });
    }

    const filters = {
      screen: req.query.screen || req.query.screenId || 'all',
      stages: req.query.stage || req.query.stages || undefined,
      sectors: req.query.sector || req.query.sectors || undefined,
      indices: req.query.index || req.query.indices || undefined,
      minRs: parseOptionalNum(req.query.minRs),
      maxRs: parseOptionalNum(req.query.maxRs),
      maxBaseDepthPct: parseOptionalNum(req.query.maxBaseDepthPct),
      minBaseWeeks: parseOptionalNum(req.query.minBaseWeeks),
      maxBaseWeeks: parseOptionalNum(req.query.maxBaseWeeks),
      maxDistFromPivotPct: parseOptionalNum(req.query.maxDistFromPivotPct),
      minDistFromPivotPct: parseOptionalNum(req.query.minDistFromPivotPct),
      minRvol: parseOptionalNum(req.query.minRvol),
      minPrice: parseOptionalNum(req.query.minPrice),
      aboveSma50: parseBoolParam(req.query.aboveSma50),
      aboveSma150: parseBoolParam(req.query.aboveSma150),
      aboveSma200: parseBoolParam(req.query.aboveSma200),
      requireBase: parseBoolParam(req.query.requireBase),
      search: req.query.q || req.query.search || '',
      sortBy: req.query.sortBy || 'rsRating',
      sortDir: req.query.sortDir || 'desc',
    };

    const filtered = evaluateFilters(analysis.stocks, filters);
    const items = filtered.items.map((s) => mapStageToScreenedStock(s, prov));

    // Also provide grouped stage arrays for the pipeline tabs
    const noStageFilters = { ...filters, stages: undefined };
    const preStage = evaluateFilters(analysis.stocks, noStageFilters);
    const grouped = {
      forming: [],
      fresh_breakout: [],
      climbing: [],
      played_out: [],
    };
    for (const s of preStage.items) {
      if (s.stage && grouped[s.stage]) {
        grouped[s.stage].push(mapStageToScreenedStock(s, prov));
      }
    }

    res.json({
      ok: true,
      warming: false,
      totalMatched: filtered.totalMatched,
      totalBeforeStage: filtered.totalBeforeStage,
      items,
      grouped,
      stageCounts: filtered.stageCounts,
      screenCounts: analysis.summary.screenCounts,
      sectors: NSE_SECTORS,
      whatChanged: analysis.whatChanged.slice(0, 30),
      scanProgress: getScanStatusSnapshot(),
      provenance: prov,
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// -------------------------------------------------------------------------
// Stock search
// -------------------------------------------------------------------------
app.get('/api/stocks/search', (req, res) => {
  const q = String(req.query.q || '').trim();
  const limit = Math.min(50, Math.max(1, Number(req.query.limit) || 20));
  const matches = searchUniverse(q, limit);
  const stockBySym = new Map((universeState.analysis?.stocks || []).map((s) => [s.symbol, s]));

  const results = matches.map((m) => {
    const analyzed = stockBySym.get(m.symbol);
    return {
      ...m,
      ltp: analyzed?.price ?? null,
      changePct: analyzed?.changePct ?? null,
      rsRating: analyzed?.rsRating ?? null,
      stage: analyzed?.stage ?? null,
    };
  });

  res.json({ ok: true, query: q, results });
});

// -------------------------------------------------------------------------
// Stock detail (candles + pattern analysis + peers + news + quick backtest)
// -------------------------------------------------------------------------
app.get('/api/stocks/:symbol', async (req, res) => {
  try {
    const rawSym = req.params.symbol;
    const normSym = normalizeSymbol(rawSym);
    if (!normSym) {
      return res.status(400).json({ ok: false, error: 'Valid NSE symbol required' });
    }

    const resolution = String(req.query.resolution || '1D').trim();
    const defaultRange =
      resolution === '1D' || resolution === '1W' || resolution === '1M'
        ? '3Y'
        : ['1', '1m'].includes(resolution)
        ? '7D'
        : ['5S', '10S', '15S', '30S', '45S'].includes(resolution.toUpperCase())
        ? '7D'
        : '60D';
    const range = String(req.query.range || defaultRange).trim();
    const preferRecorded = parseBoolParam(req.query.preferRecorded);
    const includeBacktest = req.query.backtest !== 'false';

    const inst = getInstrumentBySymbol(normSym);
    const histRes = await getHistoricalCandles(normSym, {
      resolution,
      range,
      preferRecorded,
    });

    const chartCandles = (histRes.candles || []).map(toChartCandle).filter(Boolean);

    // Daily analysis always runs on 3Y daily candles for institutional accuracy
    let dailyCandles = universeState.candlesBySymbol[normSym] || [];
    let dailyProv = universeState.provenance;
    if (dailyCandles.length < 25) {
      const dailyFetch = await getHistoricalCandles(normSym, { resolution: '1D', range: '3Y' });
      dailyCandles = dailyFetch.candles || [];
      dailyProv = dailyFetch.provenance;
    }

    const existingUniverseItem = universeState.analysis?.stocks?.find((s) => s.symbol === normSym);
    let analysis = null;
    if (dailyCandles.length >= 21) {
      analysis = analyzeStock({
        symbol: normSym,
        name: inst?.name || normSym,
        sector: inst?.sector || 'Unclassified',
        industry: inst?.industry || inst?.sector || 'Unclassified',
        indices: inst?.indices || [],
        candles: dailyCandles,
        rsRating: existingUniverseItem?.rsRating ?? null,
        rsRawScore: existingUniverseItem?.rsRawScore ?? null,
        rsCoverage: existingUniverseItem?.rsCoverage ?? 'partial',
        includeHistoricalBases: true,
        includeSeries: false,
      });
    }

    // Indicator overlays for the requested chart resolution
    let indicatorSeries = null;
    if (chartCandles.length >= 10) {
      const { series } = computeIndicators(chartCandles);
      indicatorSeries = {
        sma: {
          10: series.sma[10],
          20: series.sma[20],
          50: series.sma[50],
          150: series.sma[150],
          200: series.sma[200],
        },
        ema: {
          10: series.ema[10],
          20: series.ema[20],
          21: series.ema[21],
          50: series.ema[50],
          150: series.ema[150],
          200: series.ema[200],
        },
        volSma20: series.volSma20,
        volSma50: series.volSma50,
      };
    }

    // Sector peers from scanned universe
    const peers = (universeState.analysis?.stocks || [])
      .filter((s) => inst && s.sector === inst.sector && s.symbol !== normSym)
      .sort((a, b) => (b.rsRating ?? 0) - (a.rsRating ?? 0))
      .slice(0, 8)
      .map((s) => ({
        symbol: s.symbol,
        name: s.name,
        sector: s.sector,
        price: s.price,
        changePct: s.changePct,
        rsRating: s.rsRating,
        rvol: s.rvol,
        stage: s.stage,
        pivot: s.base?.pivot ?? null,
        distFromPivotPct: s.base?.distFromPivotPct ?? null,
        baseWeeks: s.base?.lengthWeeks ?? null,
      }));

    // Real news/filings (non-fatal if upstream slow)
    let news = [];
    let newsWarning = null;
    try {
      const newsRes = await getStockNews(normSym, { limit: 10 });
      news = newsRes.items || [];
      newsWarning = newsRes.warning || null;
    } catch (err) {
      newsWarning = err.message;
    }

    // Optional single-stock backtest preview over real daily candles
    let backtestPreview = null;
    if (includeBacktest && !isIndexSymbol(normSym) && dailyCandles.length >= 120) {
      try {
        const records = [
          {
            symbol: normSym,
            name: inst?.name || normSym,
            sector: inst?.sector || 'Unclassified',
            candles: dailyCandles,
          },
        ];
        backtestPreview = runBacktest(records, {
          symbol: normSym,
          screenId: 'all',
          initialCapital: 500000,
          maxPositions: 1,
          sizingMode: 'equal_money',
          maxPositionCapPct: 100,
          stopPct: 8,
          exitLine: 'sma50',
          entryMode: 'at_pivot',
        });
      } catch (err) {
        console.warn(`[server] Single-stock backtest preview failed for ${normSym}:`, err.message);
      }
    }

    const screened = analysis ? mapStageToScreenedStock(analysis, dailyProv) : null;

    res.json({
      ok: true,
      symbol: normSym,
      stock: screened?.stock || {
        symbol: normSym,
        fyersSymbol: inst?.fyersSymbol || toFyersSymbol(normSym),
        yahooSymbol: inst?.yahooSymbol || toYahooSymbol(normSym),
        name: inst?.name || normSym,
        sector: inst?.sector || 'Unclassified',
        industry: inst?.industry || 'Unclassified',
        indices: inst?.indices || [],
        exchange: 'NSE',
        ltp: chartCandles[chartCandles.length - 1]?.close,
        provenance: histRes.provenance,
      },
      resolution,
      range,
      candles: chartCandles,
      indicatorSeries,
      pattern: screened?.pattern || null,
      base: analysis?.base || null,
      historicalBases: analysis?.historicalBases || [],
      stage: analysis?.stage || 'no_base',
      prevStage: analysis?.prevStage || null,
      rsRating: analysis?.rsRating ?? null,
      indicators: analysis?.indicators || null,
      events: analysis?.events || [],
      screens: analysis?.screens || [],
      peers,
      news,
      newsWarning,
      backtestPreview,
      provenance: histRes.provenance,
      dailyProvenance: dailyProv,
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// -------------------------------------------------------------------------
// Market Breadth & Sector Rotation
// -------------------------------------------------------------------------
app.get('/api/market/breadth', (req, res) => {
  try {
    const window = String(req.query.window || '1Y').trim();
    const athThresholdPct = Number(req.query.athThresholdPct || req.query.ath || 15);
    const data = getCachedBreadth(window, athThresholdPct);
    res.json({ ok: true, ...data });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.get('/api/market/sectors', (_req, res) => {
  try {
    const prov = getEffectiveProvenance();
    const rotation = normalizeSectorPayload(
      universeState.sectorRotation || computeSectorRotation(universeState.analysis?.stocks || [])
    );
    res.json({
      ok: true,
      ...rotation,
      indices: universeState.indexSnapshots,
      allSectorNames: NSE_SECTORS,
      scanProgress: getScanStatusSnapshot(),
      provenance: prov,
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// -------------------------------------------------------------------------
// Compare (normalized return % and RS rank series on real candles)
// -------------------------------------------------------------------------
app.get('/api/compare', async (req, res) => {
  try {
    const rawSyms = String(req.query.symbols || 'RELIANCE,TCS,HDFCBANK,NIFTY50');
    const symbols = [...new Set(rawSyms.split(',').map((s) => normalizeSymbol(s)).filter(Boolean))].slice(0, 8);
    const range = String(req.query.range || '1Y').toUpperCase();

    if (symbols.length === 0) {
      return res.status(400).json({ ok: false, error: 'At least one symbol is required' });
    }

    const rangeDaysMap = {
      '1M': 35,
      '3M': 95,
      '6M': 185,
      YTD: 366,
      '1Y': 370,
      '3Y': 1100,
      '5Y': 1850,
      MAX: 3650,
    };
    const cutoffDate = (() => {
      if (range === 'YTD') return `${new Date().getFullYear()}-01-01`;
      const days = rangeDaysMap[range] || 370;
      const d = new Date(Date.now() - days * 86400 * 1000);
      return toIstDateString(d.getTime());
    })();

    const candleMap = {};
    const stats = [];
    let primaryProv = getEffectiveProvenance();

    await Promise.all(
      symbols.map(async (sym) => {
        let candles = universeState.candlesBySymbol[sym];
        let prov = universeState.provenance;
        if (!candles || candles.length < 5 || range === '5Y' || range === 'MAX') {
          const fetched = await getHistoricalCandles(sym, {
            resolution: '1D',
            range: range === '5Y' || range === 'MAX' ? 'MAX' : '3Y',
          });
          candles = fetched.candles || [];
          prov = fetched.provenance;
          primaryProv = prov;
        }
        const filtered = candles.filter((c) => (c.date || toIstDateString((c.ts || c.unix * 1000))) >= cutoffDate);
        if (filtered.length > 0) {
          candleMap[sym] = filtered;
        }
      })
    );

    // Compute RS rank series across cached universe + compared symbols
    const rsUniverse = { ...universeState.candlesBySymbol };
    for (const [sym, c] of Object.entries(candleMap)) {
      if (!rsUniverse[sym] && !isIndexSymbol(sym)) rsUniverse[sym] = c;
    }
    const rsMatrix = Object.keys(rsUniverse).length >= 5
      ? buildRsRankMatrix(rsUniverse, { step: 2, maxDates: 500 })
      : { bySymbolDate: new Map(), seriesBySymbol: new Map() };

    // Build unified date axis
    const dateSet = new Set();
    const bySymDate = {};
    for (const [sym, arr] of Object.entries(candleMap)) {
      const m = new Map();
      for (const c of arr) {
        const d = c.date || toIstDateString((c.ts || c.unix * 1000));
        m.set(d, c);
        dateSet.add(d);
      }
      bySymDate[sym] = m;
    }
    const dates = [...dateSet].sort();

    // Base closes for normalization
    const baseClose = {};
    const baseRs = {};
    const lastRs = {};
    for (const sym of Object.keys(candleMap)) {
      const first = candleMap[sym][0];
      baseClose[sym] = first?.close || 1;
      const rsArr = rsMatrix.seriesBySymbol?.get?.(sym);
      const matchingRs = rsArr?.find((pt) => pt.date >= (dates[0] || ''));
      baseRs[sym] = matchingRs?.rs ?? null;
      lastRs[sym] = baseRs[sym];
    }

    const series = dates.map((date) => {
      const row = { date };
      for (const sym of Object.keys(candleMap)) {
        const c = bySymDate[sym]?.get(date);
        if (c && baseClose[sym] > 0) {
          row[sym] = Number((((c.close - baseClose[sym]) / baseClose[sym]) * 100).toFixed(2));
        }
        const rsEntry = rsMatrix.bySymbolDate?.get?.(sym)?.get?.(date);
        if (rsEntry !== undefined) {
          lastRs[sym] = rsEntry;
        }
        if (lastRs[sym] !== null && baseRs[sym] !== null) {
          row[`${sym}_rs`] = lastRs[sym];
          row[`${sym}_rsChange`] = Number((lastRs[sym] - baseRs[sym]).toFixed(1));
        }
      }
      return row;
    });

    const analyzedMap = new Map((universeState.analysis?.stocks || []).map((s) => [s.symbol, s]));
    for (const sym of Object.keys(candleMap)) {
      const arr = candleMap[sym];
      const first = arr[0];
      const last = arr[arr.length - 1];
      const retPct = first?.close > 0 ? Number((((last.close - first.close) / first.close) * 100).toFixed(2)) : 0;
      let peak = -Infinity;
      let maxDd = 0;
      for (const c of arr) {
        if (c.high > peak) peak = c.high;
        const dd = peak > 0 ? ((c.close - peak) / peak) * 100 : 0;
        if (dd < maxDd) maxDd = dd;
      }
      const inst = getInstrumentBySymbol(sym);
      const analyzed = analyzedMap.get(sym);
      stats.push({
        symbol: sym,
        name: inst?.name || sym,
        sector: inst?.sector || 'Index',
        latestPrice: last?.close ?? null,
        returnPct: retPct,
        maxDrawdownPct: Number(maxDd.toFixed(2)),
        rsRating: analyzed?.rsRating ?? null,
        stage: analyzed?.stage ?? null,
        aboveSma50: analyzed?.aboveSma50 ?? null,
        bars: arr.length,
      });
    }

    res.json({
      ok: true,
      range,
      symbols: Object.keys(candleMap),
      missingSymbols: symbols.filter((s) => !candleMap[s]),
      series,
      stats,
      provenance: primaryProv,
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// -------------------------------------------------------------------------
// News (real Google News RSS + Yahoo Search News)
// -------------------------------------------------------------------------
app.get('/api/news', async (req, res) => {
  try {
    const symbol = String(req.query.symbol || '').trim();
    const topic = String(req.query.topic || '').trim();
    const limit = Math.min(40, Math.max(1, Number(req.query.limit) || 24));

    const data = symbol
      ? await getStockNews(symbol, { limit })
      : topic
      ? await getStockNews(topic, { limit })
      : await getGeneralMarketNews({ limit });

    res.json({ ok: true, ...data });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message, items: [] });
  }
});

// -------------------------------------------------------------------------
// Backtest Runner (zero hindsight, real NSE candles only)
// -------------------------------------------------------------------------
app.post('/api/backtest/run', async (req, res) => {
  try {
    const rawConfig = req.body?.config || req.body || {};
    const targetSymbols = Array.isArray(rawConfig.symbols) && rawConfig.symbols.length > 0
      ? rawConfig.symbols.map((s) => normalizeSymbol(s)).filter(Boolean)
      : rawConfig.symbol
      ? [normalizeSymbol(rawConfig.symbol)].filter(Boolean)
      : [];

    const wantDeepHistory = rawConfig.startDate && String(rawConfig.startDate) < '2024-01-01';
    const rangeToFetch = wantDeepHistory ? '10Y' : '3Y';

    const stockRecords = [];
    const symbolsSkipped = [];

    if (targetSymbols.length > 0 && targetSymbols.length <= 5) {
      // Single-stock or small basket: fetch deep real history directly
      await Promise.all(
        targetSymbols.map(async (sym) => {
          const hist = await getHistoricalCandles(sym, { resolution: '1D', range: rangeToFetch });
          if (!hist.candles || hist.candles.length < 30) {
            symbolsSkipped.push({ symbol: sym, reason: hist.provenance?.warning || 'Insufficient real candles' });
            return;
          }
          const inst = getInstrumentBySymbol(sym);
          stockRecords.push({
            symbol: sym,
            name: inst?.name || sym,
            sector: inst?.sector || 'Unclassified',
            candles: hist.candles,
          });
        })
      );
      // Include cached universe context for RS ranking if testing single stock
      for (const [sym, candles] of Object.entries(universeState.candlesBySymbol)) {
        if (targetSymbols.includes(sym)) continue;
        if (candles.length >= 30) {
          const inst = getInstrumentBySymbol(sym);
          stockRecords.push({
            symbol: sym,
            name: inst?.name || sym,
            sector: inst?.sector || 'Unclassified',
            candles,
          });
        }
      }
    } else {
      // Portfolio-wide screen backtest over real cached universe
      const pool = targetSymbols.length > 0
        ? targetSymbols
        : Object.keys(universeState.candlesBySymbol);

      if (pool.length === 0) {
        return res.status(503).json({
          ok: false,
          error: 'NSE universe candles are still warming up. Please retry in a few seconds.',
        });
      }

      for (const sym of pool) {
        const candles = universeState.candlesBySymbol[sym];
        if (!candles || candles.length < 30) {
          symbolsSkipped.push({ symbol: sym, reason: 'Not yet loaded or fewer than 30 bars' });
          continue;
        }
        const inst = getInstrumentBySymbol(sym);
        stockRecords.push({
          symbol: sym,
          name: inst?.name || sym,
          sector: inst?.sector || 'Unclassified',
          candles,
        });
      }
    }

    if (stockRecords.length === 0) {
      return res.status(400).json({
        ok: false,
        error: 'No real candle history available for the requested symbols.',
        symbolsSkipped,
      });
    }

    // Benchmark NIFTY 50 real candles for alpha comparison
    let benchmarkCandles = [];
    try {
      const bench = await getHistoricalCandles('NIFTY50', { resolution: '1D', range: rangeToFetch });
      benchmarkCandles = bench.candles || [];
    } catch {
      benchmarkCandles = [];
    }

    const result = runBacktest(
      stockRecords,
      {
        ...rawConfig,
        ...(targetSymbols.length === 1 ? { symbol: targetSymbols[0] } : {}),
      },
      { benchmarkCandles }
    );

    res.json({
      ok: true,
      result: {
        id: `bt_${Date.now()}`,
        ...result,
        symbolsTested: targetSymbols.length > 0 ? targetSymbols : stockRecords.map((r) => r.symbol),
        symbolsSkipped,
        provenance: getEffectiveProvenance(),
        executedAt: new Date().toISOString(),
      },
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// -------------------------------------------------------------------------
// Grounded AI Insights (enriches strictly with real server-computed data)
// -------------------------------------------------------------------------
app.post('/api/ai/insight', async (req, res) => {
  try {
    const section = String(req.body?.section || 'home').toLowerCase();
    const rawPayload = req.body?.payload && typeof req.body.payload === 'object' ? { ...req.body.payload } : {};
    const symbol = normalizeSymbol(req.body?.symbol || rawPayload.symbol || '');

    const enrichedContext = { ...rawPayload };

    if (section === 'home' || section === 'market') {
      const breadth = universeState.analysis ? getCachedBreadth('3M', 15) : null;
      if (breadth) {
        enrichedContext.regime = enrichedContext.regime || breadth.regimeLabel;
        enrichedContext.pctConfirmedUptrend = enrichedContext.pctConfirmedUptrend ?? breadth.pctConfirmedUptrend;
        enrichedContext.pctAboveSma50 = enrichedContext.pctAboveSma50 ?? breadth.pctAboveSma50;
        enrichedContext.pctAboveSma200 = enrichedContext.pctAboveSma200 ?? breadth.pctAboveSma200;
        enrichedContext.new52wHighs = enrichedContext.new52wHighs ?? breadth.new52wHighs;
        enrichedContext.new52wLows = enrichedContext.new52wLows ?? breadth.new52wLows;
        enrichedContext.advancers = enrichedContext.advancers ?? breadth.advancers;
        enrichedContext.decliners = enrichedContext.decliners ?? breadth.decliners;
      }
      if (universeState.analysis) {
        enrichedContext.stageCounts = enrichedContext.stageCounts || universeState.analysis.summary.stageCounts;
        enrichedContext.universeSize = enrichedContext.universeSize ?? universeState.analysis.summary.scannedCount;
      }
      if (universeState.sectorRotation) {
        enrichedContext.leadingSectors =
          enrichedContext.leadingSectors ||
          universeState.sectorRotation.sectors
            .filter((s) => s.quadrant === 'Leading')
            .slice(0, 4)
            .map((s) => s.sector);
      }
    }

    if ((section === 'stock' || section === 'replay') && symbol) {
      let analyzed = universeState.analysis?.stocks?.find((s) => s.symbol === symbol);
      if (!analyzed) {
        let dailyCandles = universeState.candlesBySymbol[symbol] || [];
        if (dailyCandles.length < 21) {
          try {
            const fetched = await getHistoricalCandles(symbol, { resolution: '1D', range: '3Y' });
            dailyCandles = fetched.candles || [];
          } catch {
            dailyCandles = [];
          }
        }
        if (dailyCandles.length >= 21) {
          const inst = getInstrumentBySymbol(symbol);
          analyzed = analyzeStock({
            symbol,
            name: inst?.name || symbol,
            sector: inst?.sector || 'Unclassified',
            candles: dailyCandles,
          });
        }
      }
      if (analyzed) {
        enrichedContext.symbol = analyzed.symbol;
        enrichedContext.name = analyzed.name;
        enrichedContext.sector = analyzed.sector;
        enrichedContext.price = analyzed.price;
        enrichedContext.changePct = analyzed.changePct;
        if (Number.isFinite(analyzed.rsRating)) {
          enrichedContext.rsRating = analyzed.rsRating;
        }
        enrichedContext.rvol = analyzed.rvol;
        enrichedContext.stage = analyzed.stage;
        enrichedContext.base = analyzed.base || enrichedContext.base;
        enrichedContext.sma50 = analyzed.sma?.[50];
        enrichedContext.sma150 = analyzed.sma?.[150];
        enrichedContext.sma200 = analyzed.sma?.[200];
        enrichedContext.distFrom52wHighPct = analyzed.distFrom52wHighPct;
      }
    }

    if (section === 'screen' && universeState.analysis) {
      enrichedContext.stageCounts = enrichedContext.stageCounts || universeState.analysis.summary.stageCounts;
      enrichedContext.screenCounts = enrichedContext.screenCounts || universeState.analysis.summary.screenCounts;
      enrichedContext.universeSize = enrichedContext.universeSize ?? universeState.analysis.summary.scannedCount;
    }

    if (section === 'news' && (!Array.isArray(enrichedContext.headlines) || enrichedContext.headlines.length === 0)) {
      const newsData = symbol
        ? await getStockNews(symbol, { limit: 10 })
        : await getGeneralMarketNews({ limit: 12 });
      enrichedContext.headlines = (newsData.items || []).slice(0, 10).map((i) => i.title);
      enrichedContext.articleCount = (newsData.items || []).length;
    }

    const rawInsight = await generateAiInsight({
      section,
      context: enrichedContext,
      payload: enrichedContext,
    });

    res.json({ ok: true, insight: normalizeAiInsight(rawInsight, symbol) });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// -------------------------------------------------------------------------
// FYERS API v3 Prime & Recorder Configuration (never persists secrets!)
// -------------------------------------------------------------------------
app.get('/api/fyers/status', (_req, res) => {
  res.json({
    ok: true,
    provider: getProviderStatus(),
    ws: getFyersWsStatus(),
    ai: getAiStatus(),
  });
});

const requireAuthOnCloudRun = (req, res, next) => {
  if (process.env.K_SERVICE) {
    return verifyIdTokenMiddleware(req, res, next);
  }
  return next();
};

app.post('/api/fyers/configure', requireAuthOnCloudRun, async (req, res) => {
  try {
    const { appId, accessToken, tier, geminiApiKey, connectWs = true } = req.body || {};

    // Update FYERS runtime credentials in memory ONLY (never echoed back, never written to DB/disk)
    if (typeof appId === 'string' || typeof accessToken === 'string' || tier === 'prime' || tier === 'standard') {
      configureFyers({
        ...(typeof appId === 'string' ? { appId } : {}),
        ...(typeof accessToken === 'string' ? { accessToken } : {}),
        ...(tier ? { tier } : {}),
      });
    }

    // Update Gemini API key in memory ONLY (if supplied)
    if (typeof geminiApiKey === 'string') {
      configureGeminiKey(geminiApiKey);
    }

    let wsStatus = getFyersWsStatus();
    if (connectWs && getFyersCredentialsInternal().configured) {
      wsStatus = await reconnectFyersWs();
    }

    res.json({
      ok: true,
      message: getFyersCredentialsInternal().configured
        ? 'FYERS session credentials updated in server memory.'
        : 'Session configuration updated.',
      provider: getProviderStatus(),
      ws: wsStatus,
      ai: getAiStatus(),
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.post('/api/settings/fyers', verifyIdTokenMiddleware, async (req, res) => {
  // Strictly authenticated alias — still keeps secrets strictly in memory, NEVER Firestore!
  const { appId, accessToken, tier, geminiApiKey } = req.body || {};
  if (typeof appId === 'string' || typeof accessToken === 'string' || tier === 'prime' || tier === 'standard') {
    configureFyers({
      ...(typeof appId === 'string' ? { appId } : {}),
      ...(typeof accessToken === 'string' ? { accessToken } : {}),
      ...(tier ? { tier } : {}),
    });
  }
  if (typeof geminiApiKey === 'string') {
    configureGeminiKey(geminiApiKey);
  }
  const wsStatus = getFyersCredentialsInternal().configured ? await reconnectFyersWs() : getFyersWsStatus();
  res.json({
    ok: true,
    provider: getProviderStatus(),
    ws: wsStatus,
    ai: getAiStatus(),
  });
});

app.get('/api/recorder/status', async (_req, res) => {
  try {
    const status = await getRecorderStatus();
    res.json({
      ok: true,
      status: {
        ...status,
        symbols: status.watchedSymbols,
        sessionTickCount: status.recordedThisSession,
        bufferedTicks: status.queuedCount,
        totalBytes: status.totalStoredBytes,
        includeDepth50: status.recordDepth50,
        lastFlushAt: status.lastRecordedAt,
      },
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.post('/api/recorder/start', async (req, res) => {
  try {
    const symbols = Array.isArray(req.body?.symbols)
      ? req.body.symbols.map((s) => normalizeSymbol(s)).filter(Boolean)
      : [];
    const tbtSymbols = Array.isArray(req.body?.tbtSymbols)
      ? req.body.tbtSymbols.map((s) => normalizeSymbol(s)).filter(Boolean).slice(0, 15)
      : [];
    const includeDepth50 = req.body?.includeDepth50 !== false;
    const enableFallbackPoll = Boolean(req.body?.enableFallbackPoll);

    const status = await startRecording(symbols, {
      recordDepth50: includeDepth50,
      recordAll: symbols.length === 0,
      resetCounters: Boolean(req.body?.resetCounters),
    });

    if (getFyersCredentialsInternal().configured) {
      if (symbols.length > 0) subscribeDataSymbols(symbols);
      if (includeDepth50 && tbtSymbols.length > 0) subscribeTbtSymbols(tbtSymbols);
      connectFyersWs().catch(() => {});
    } else if (enableFallbackPoll && symbols.length > 0) {
      startFallbackPolling(symbols, 15000);
    }

    res.json({ ok: true, status, ws: getFyersWsStatus() });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.post('/api/recorder/stop', async (_req, res) => {
  try {
    const status = await stopRecording();
    res.json({ ok: true, status });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.get('/api/recorder/archives', async (req, res) => {
  try {
    const archives = await listArchives({
      symbol: req.query.symbol || undefined,
      date: req.query.date || undefined,
      resolution: req.query.resolution || undefined,
      source: req.query.source || undefined,
    });
    res.json({ ok: true, archives });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.post('/api/recorder/snapshot', async (req, res) => {
  try {
    const symbols = Array.isArray(req.body?.symbols) && req.body.symbols.length > 0
      ? req.body.symbols.map((s) => normalizeSymbol(s)).filter(Boolean).slice(0, 15)
      : ['RELIANCE'];
    const requestedRes = String(req.body?.resolution || (getFyersCredentialsInternal().configured ? '5S' : '1m')).trim();
    const date = req.body?.date ? String(req.body.date).trim() : undefined;
    const range = requestedRes.endsWith('S') ? '5D' : requestedRes === '1m' || requestedRes === '1' ? '7D' : '30D';

    const saved = [];
    const errors = [];

    for (const sym of symbols) {
      try {
        const hist = await getHistoricalCandles(sym, {
          resolution: requestedRes,
          range,
          from: date,
          to: date,
          forceRefresh: true,
        });
        if (!hist.candles || hist.candles.length === 0) {
          errors.push({
            symbol: sym,
            error: hist.provenance?.warning || `No real ${requestedRes} bars returned for ${sym}`,
          });
          continue;
        }
        const metas = await saveBarArchive({
          symbol: sym,
          date,
          resolution: requestedRes,
          bars: hist.candles,
          source: hist.provenance?.source || 'yahoo_fallback',
        });
        saved.push(...metas);
      } catch (err) {
        errors.push({ symbol: sym, error: err.message });
      }
    }

    res.json({
      ok: saved.length > 0,
      saved,
      errors,
      message:
        saved.length > 0
          ? `Archived ${saved.length} real intraday dataset(s).`
          : errors[0]?.error || 'No real intraday data could be archived.',
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.get('/api/recorder/export', async (req, res) => {
  try {
    const idsParam = String(req.query.ids || '').trim();
    const ids = idsParam ? idsParam.split(',').map((s) => s.trim()).filter(Boolean) : [];
    const bundle = await exportArchiveBundle(ids);
    res.setHeader('Content-Type', 'application/json');
    res.setHeader(
      'Content-Disposition',
      `attachment; filename="patternpulse_archives_${toIstDateString()}.json"`
    );
    res.send(JSON.stringify(bundle));
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.post('/api/recorder/import', async (req, res) => {
  try {
    const bundle = req.body?.bundle || req.body;
    const result = await importArchiveBundle(bundle);
    res.json({ ok: result.imported > 0 || result.errors.length === 0, ...result });
  } catch (err) {
    res.status(400).json({ ok: false, error: err.message });
  }
});

// -------------------------------------------------------------------------
// Replay Availability & Bars API (honest windows, zero fake data)
// -------------------------------------------------------------------------
app.get('/api/replay/availability', async (req, res) => {
  try {
    const symbol = normalizeSymbol(req.query.symbol || 'RELIANCE');
    const archives = await getAvailableDatesForSymbol(symbol);
    const fyersCreds = getFyersCredentialsInternal();
    const isPrime = fyersCreds.configured && fyersCreds.tier === 'prime';

    const tickArchives = archives.filter((a) => String(a.resolution).toUpperCase() === 'TICK');
    const barArchives = archives.filter((a) => String(a.resolution).toUpperCase() !== 'TICK');

    const windows = [
      {
        source: 'fyers_recorded',
        resolution: 'TICK',
        label: 'Recorded Ticks & 50-Depth',
        available: tickArchives.length > 0,
        dates: [...new Set(tickArchives.map((a) => a.date))].sort(),
        hasDepth50: tickArchives.some((a) => a.hasDepth50),
        archiveCount: tickArchives.length,
        note:
          tickArchives.length > 0
            ? `${tickArchives.length} tick archive(s) stored locally`
            : 'Start the live Tick Recorder with FYERS Prime during market hours to capture ticks & 50-depth.',
      },
      {
        source: 'fyers_recorded',
        resolution: barArchives[0]?.resolution || '1m',
        label: 'Archived Intraday Bars',
        available: barArchives.length > 0,
        dates: [...new Set(barArchives.map((a) => a.date))].sort(),
        hasDepth50: barArchives.some((a) => a.hasDepth50),
        archiveCount: barArchives.length,
        note:
          barArchives.length > 0
            ? `${barArchives.length} archived intraday snapshot(s) ready for offline replay`
            : 'Use "Capture Real Intraday Snapshot Now" in Settings to archive intraday bars.',
      },
      {
        source: 'fyers_prime',
        resolution: '5S',
        label: 'FYERS Prime 5-Second (30d)',
        available: isPrime,
        fromDate: isPrime ? toIstDateString(Date.now() - 30 * 86400 * 1000) : undefined,
        toDate: isPrime ? toIstDateString() : undefined,
        hasDepth50: false,
        note: isPrime
          ? 'Real 5S candles available from FYERS API v3 Prime (last 30 days).'
          : 'Requires FYERS API v3 Prime credentials in Settings.',
      },
      {
        source: 'fyers_prime',
        resolution: '1m',
        label: 'FYERS Prime 1-Minute (9y)',
        available: fyersCreds.configured,
        fromDate: fyersCreds.configured
          ? toIstDateString(Date.now() - (isPrime ? 9 : 1) * 365 * 86400 * 1000)
          : undefined,
        toDate: fyersCreds.configured ? toIstDateString() : undefined,
        hasDepth50: false,
        note: fyersCreds.configured
          ? `Real 1m history from FYERS API v3 (${isPrime ? '9 years' : '1 year'}).`
          : 'Configure FYERS API v3 credentials for extended 1m history.',
      },
      {
        source: 'yahoo_fallback',
        resolution: '1m',
        label: 'Yahoo Real 1-Minute (7d)',
        available: true,
        fromDate: toIstDateString(Date.now() - 7 * 86400 * 1000),
        toDate: toIstDateString(),
        hasDepth50: false,
        note: 'Real 1m OHLCV bars from Yahoo Finance (last 7 calendar days; candle-only, no depth).',
      },
      {
        source: 'yahoo_fallback',
        resolution: '5m',
        label: 'Yahoo Real 5m/15m/60m (60d)',
        available: true,
        fromDate: toIstDateString(Date.now() - 60 * 86400 * 1000),
        toDate: toIstDateString(),
        hasDepth50: false,
        note: 'Real intraday OHLCV bars from Yahoo Finance (last 60 days).',
      },
      {
        source: 'yahoo_fallback',
        resolution: '1D',
        label: 'Yahoo Real Daily (Max)',
        available: true,
        fromDate: '2016-01-01',
        toDate: toIstDateString(),
        hasDepth50: false,
        note: 'Real daily OHLCV bars from Yahoo Finance.',
      },
    ];

    res.json({
      ok: true,
      symbol,
      archives,
      windows,
      fyersConfigured: fyersCreds.configured,
      fyersTier: fyersCreds.configured ? fyersCreds.tier : 'none',
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

async function loadReplayData({ symbol, date, resolution, fromTs, toTs }) {
  const normSym = normalizeSymbol(symbol || 'RELIANCE');
  const normRes = normalizeArchiveResolution(resolution || '1m');

  // 1. Check exact local recorded archive first when TICK or matching date/res exists
  if (normRes === 'TICK' || date) {
    const rec = await loadReplayStream({
      symbol: normSym,
      date: date || undefined,
      resolution: normRes === 'TICK' ? undefined : normRes,
      fromTs,
      toTs,
    });
    if (rec?.found && rec.records.length > 0) {
      const frames = rec.records.map((r, index) => ({
        index,
        total: rec.records.length,
        ts: Number(r.ts),
        ltp: Number(r.ltp ?? r.close),
        open: Number(r.open ?? r.ltp ?? r.close),
        high: Number(r.high ?? r.ltp ?? r.close),
        low: Number(r.low ?? r.ltp ?? r.close),
        close: Number(r.close ?? r.ltp),
        volume: Number(r.volume ?? 0),
        bid: r.bid,
        ask: r.ask,
        bidQty: r.bidQty,
        askQty: r.askQty,
        depth: r.depth50 || undefined,
        source: r.source || rec.source || 'fyers_recorded',
      }));
      return {
        ok: true,
        symbol: normSym,
        date: rec.date,
        resolution: rec.resolution,
        hasDepth50: rec.hasDepth50,
        frames,
        provenance: {
          source: 'fyers_recorded',
          resolution: rec.resolution,
          fetchedAt: new Date().toISOString(),
          isFallback: false,
          barCount: frames.length,
          archiveId: rec.meta?.id,
        },
      };
    }
  }

  // 2. Fetch real historical bars from FYERS Prime or Yahoo Finance fallback
  const range =
    normRes === '1D'
      ? '3Y'
      : normRes.endsWith('S')
      ? '5D'
      : normRes === '1m'
      ? '7D'
      : '60D';
  const hist = await getHistoricalCandles(normSym, {
    resolution: normRes,
    range,
    from: date || undefined,
    to: date || undefined,
  });

  let bars = hist.candles || [];
  if (date) {
    const exactDay = bars.filter((b) => toIstDateString(b.ts || (b.unix * 1000)) === date);
    if (exactDay.length > 0) bars = exactDay;
  }
  if (fromTs) bars = bars.filter((b) => (b.ts || b.unix * 1000) >= Number(fromTs));
  if (toTs) bars = bars.filter((b) => (b.ts || b.unix * 1000) <= Number(toTs));

  const frames = bars.map((b, index) => {
    const ts = b.ts ? (b.ts > 1e12 ? b.ts : b.ts * 1000) : b.unix * 1000;
    return {
      index,
      total: bars.length,
      ts,
      ltp: Number(b.close),
      open: Number(b.open),
      high: Number(b.high),
      low: Number(b.low),
      close: Number(b.close),
      volume: Number(b.volume || 0),
      source: hist.provenance?.source || 'yahoo_fallback',
    };
  });

  return {
    ok: frames.length > 0,
    symbol: normSym,
    date: date || (frames[0] ? toIstDateString(frames[0].ts) : null),
    resolution: normRes,
    hasDepth50: false,
    frames,
    provenance: {
      ...hist.provenance,
      barCount: frames.length,
    },
  };
}

app.get('/api/replay/bars', async (req, res) => {
  try {
    const data = await loadReplayData({
      symbol: req.query.symbol,
      date: req.query.date,
      resolution: req.query.resolution,
      fromTs: req.query.fromTs,
      toTs: req.query.toTs,
    });
    res.json(data);
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message, frames: [] });
  }
});

// Market depth endpoint (honest unavailable state without FYERS Prime TBT)
app.get('/api/market/depth/:symbol', async (req, res) => {
  try {
    const depth = await getMarketDepth(req.params.symbol);
    res.json({ ok: true, depth });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// -------------------------------------------------------------------------
// Authenticated Persistence Endpoints (strict verifyIdToken + ownerId)
// -------------------------------------------------------------------------
function requireFirestore(res) {
  const db = getAdminDb();
  if (!db) {
    res.status(503).json({
      ok: false,
      error: 'Server database connection is unavailable locally; use signed-in client sync.',
    });
    return null;
  }
  return db;
}

app.get('/api/watchlists', verifyIdTokenMiddleware, async (req, res) => {
  const db = requireFirestore(res);
  if (!db) return;
  try {
    const snap = await db.collection('watchlists').where('ownerId', '==', req.user.uid).get();
    const watchlists = snap.docs.map((d) => ({ id: d.id, ...d.data() }));
    res.json({ ok: true, watchlists });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.post('/api/watchlists', verifyIdTokenMiddleware, async (req, res) => {
  const db = requireFirestore(res);
  if (!db) return;
  try {
    const name = String(req.body?.name || 'My Watchlist').trim().slice(0, 80);
    const symbols = Array.isArray(req.body?.symbols)
      ? [...new Set(req.body.symbols.map((s) => normalizeSymbol(s)).filter(Boolean))].slice(0, 200)
      : [];
    const notes = String(req.body?.notes || '').slice(0, 1000);
    const now = new Date().toISOString();
    const docId = req.body?.id ? String(req.body.id) : db.collection('watchlists').doc().id;
    const ref = db.collection('watchlists').doc(docId);
    const existing = await ref.get();
    if (existing.exists && existing.data()?.ownerId !== req.user.uid) {
      return res.status(403).json({ ok: false, error: 'Forbidden' });
    }
    const data = {
      ownerId: req.user.uid,
      name,
      symbols,
      notes,
      createdAt: existing.exists ? existing.data().createdAt : now,
      updatedAt: now,
    };
    await ref.set(data, { merge: true });
    res.json({ ok: true, watchlist: { id: ref.id, ...data } });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.delete('/api/watchlists/:id', verifyIdTokenMiddleware, async (req, res) => {
  const db = requireFirestore(res);
  if (!db) return;
  try {
    const ref = db.collection('watchlists').doc(req.params.id);
    const doc = await ref.get();
    if (!doc.exists) return res.status(404).json({ ok: false, error: 'Watchlist not found' });
    if (doc.data()?.ownerId !== req.user.uid) return res.status(403).json({ ok: false, error: 'Forbidden' });
    await ref.delete();
    res.json({ ok: true, id: req.params.id });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.get('/api/paper/orders', verifyIdTokenMiddleware, async (req, res) => {
  const db = requireFirestore(res);
  if (!db) return;
  try {
    const snap = await db.collection('paperOrders').where('ownerId', '==', req.user.uid).get();
    const orders = snap.docs
      .map((d) => ({ id: d.id, ...d.data() }))
      .sort((a, b) => String(b.createdAt || '').localeCompare(String(a.createdAt || '')));
    res.json({ ok: true, orders });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.post('/api/paper/orders', verifyIdTokenMiddleware, async (req, res) => {
  const db = requireFirestore(res);
  if (!db) return;
  try {
    const sym = normalizeSymbol(req.body?.symbol);
    const side = String(req.body?.side || 'BUY').toUpperCase() === 'SELL' ? 'SELL' : 'BUY';
    const quantity = Math.max(1, Math.floor(Number(req.body?.quantity) || 0));
    if (!sym || quantity < 1) {
      return res.status(400).json({ ok: false, error: 'Valid symbol and quantity >= 1 required' });
    }
    const now = new Date().toISOString();
    const clean = sanitizeForPersistence(req.body);
    const fillPrice = Number(clean.avgFillPrice || clean.price || 0);
    const orderData = {
      ownerId: req.user.uid,
      accountId: String(clean.accountId || `acct_${req.user.uid}`),
      symbol: sym,
      side,
      orderType: ['MARKET', 'LIMIT', 'STOP', 'STOP_LIMIT'].includes(clean.orderType)
        ? clean.orderType
        : 'MARKET',
      product: clean.product === 'MIS' ? 'MIS' : 'CNC',
      quantity,
      ...(fillPrice > 0 ? { price: fillPrice, avgFillPrice: fillPrice } : {}),
      filledQuantity: clean.status === 'FILLED' ? quantity : 0,
      status: ['OPEN', 'FILLED', 'CANCELLED', 'REJECTED'].includes(clean.status) ? clean.status : 'FILLED',
      ...(clean.stopLoss ? { stopLoss: Number(clean.stopLoss) } : {}),
      ...(clean.target ? { target: Number(clean.target) } : {}),
      ...(clean.patternTag ? { patternTag: String(clean.patternTag).slice(0, 60) } : {}),
      ...(clean.notes ? { notes: String(clean.notes).slice(0, 500) } : {}),
      sourceMode: clean.sourceMode === 'REPLAY' ? 'REPLAY' : 'LIVE',
      createdAt: now,
      updatedAt: now,
    };
    const ref = await db.collection('paperOrders').add(orderData);
    res.json({ ok: true, order: { id: ref.id, ...orderData } });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.get('/api/paper/portfolio', verifyIdTokenMiddleware, async (req, res) => {
  const db = requireFirestore(res);
  if (!db) return;
  try {
    const [acctSnap, posSnap, ordSnap] = await Promise.all([
      db.collection('paperAccounts').where('ownerId', '==', req.user.uid).get(),
      db.collection('paperPositions').where('ownerId', '==', req.user.uid).get(),
      db.collection('paperOrders').where('ownerId', '==', req.user.uid).get(),
    ]);
    res.json({
      ok: true,
      accounts: acctSnap.docs.map((d) => ({ id: d.id, ...d.data() })),
      positions: posSnap.docs.map((d) => ({ id: d.id, ...d.data() })),
      orderCount: ordSnap.size,
    });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.get('/api/backtest/runs', verifyIdTokenMiddleware, async (req, res) => {
  const db = requireFirestore(res);
  if (!db) return;
  try {
    const snap = await db.collection('backtestRuns').where('ownerId', '==', req.user.uid).get();
    const runs = snap.docs
      .map((d) => ({ id: d.id, ...d.data() }))
      .sort((a, b) => String(b.createdAt || '').localeCompare(String(a.createdAt || '')));
    res.json({ ok: true, runs });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

async function saveBacktestRunHandler(req, res) {
  const db = requireFirestore(res);
  if (!db) return;
  try {
    const clean = sanitizeForPersistence(req.body);
    const data = {
      ownerId: req.user.uid,
      name: String(clean.name || 'Backtest Run').slice(0, 100),
      config: clean.config || {},
      metrics: clean.metrics || {},
      tradeCount: Number(clean.tradeCount || 0),
      provenance: clean.provenance || getEffectiveProvenance(),
      createdAt: new Date().toISOString(),
    };
    const ref = await db.collection('backtestRuns').add(data);
    res.json({ ok: true, run: { id: ref.id, ...data } });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
}

app.post('/api/backtest/runs', verifyIdTokenMiddleware, saveBacktestRunHandler);
app.post('/api/backtest/save', verifyIdTokenMiddleware, saveBacktestRunHandler);

app.get('/api/user/settings', verifyIdTokenMiddleware, async (req, res) => {
  const db = requireFirestore(res);
  if (!db) return;
  try {
    const doc = await db.collection('userSettings').doc(req.user.uid).get();
    res.json({ ok: true, settings: doc.exists ? doc.data() : null });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

app.post('/api/user/settings', verifyIdTokenMiddleware, async (req, res) => {
  const db = requireFirestore(res);
  if (!db) return;
  try {
    // Strictly sanitize — never allow brokerage tokens/secrets in Firestore
    const clean = sanitizeForPersistence(req.body);
    const data = {
      ownerId: req.user.uid,
      theme: clean.theme === 'dark' ? 'dark' : 'light',
      defaultResolution: String(clean.defaultResolution || '1D'),
      defaultCapital: Math.max(1000, Number(clean.defaultCapital) || 500000),
      defaultRiskPct: Math.min(10, Math.max(0.1, Number(clean.defaultRiskPct) || 1)),
      defaultUniverse: String(clean.defaultUniverse || 'NSE_LIQUID'),
      ...(clean.driveFolderId ? { driveFolderId: String(clean.driveFolderId) } : {}),
      ...(clean.driveFolderName ? { driveFolderName: String(clean.driveFolderName) } : {}),
      compactTables: Boolean(clean.compactTables),
      showFallbackBanner: clean.showFallbackBanner !== false,
      updatedAt: new Date().toISOString(),
    };
    await db.collection('userSettings').doc(req.user.uid).set(data, { merge: true });
    res.json({ ok: true, settings: data });
  } catch (err) {
    res.status(500).json({ ok: false, error: err.message });
  }
});

// Return JSON 404 for unknown /api/* routes (never return HTML)
app.use('/api', optionalAuthMiddleware, (_req, res) => {
  res.status(404).json({ ok: false, error: 'API endpoint not found' });
});

// Serve built React Vite bundle from dist/
if (fs.existsSync(DIST_DIR)) {
  app.use(express.static(DIST_DIR));
}

// Express 5 compatible SPA fallback (excludes /api and /ws)
app.use((req, res) => {
  if (req.path.startsWith('/ws')) {
    return res.status(426).json({ ok: false, error: 'WebSocket upgrade required' });
  }
  const indexPath = path.join(DIST_DIR, 'index.html');
  if (fs.existsSync(indexPath)) {
    return res.sendFile(indexPath);
  }
  return res.status(200).send('PatternPulse API is running. Build the frontend with `npm run build`.');
});

// =========================================================================
// HTTP + WebSocket Servers (/ws/live and /ws/replay)
// =========================================================================
const server = http.createServer(app);
const liveWss = new WebSocketServer({ noServer: true });
const replayWss = new WebSocketServer({ noServer: true });

const liveClients = new Set();

function sendJson(ws, obj) {
  if (ws && ws.readyState === 1) {
    try {
      ws.send(JSON.stringify(obj));
    } catch {
      // ignore closed socket race
    }
  }
}

function broadcastLive(msg) {
  const payload = JSON.stringify(msg);
  for (const client of liveClients) {
    if (client.readyState === 1) {
      try {
        client.send(payload);
      } catch {
        liveClients.delete(client);
      }
    }
  }
}
broadcastLiveFn = broadcastLive;

// Forward real FYERS WS / Yahoo fallback poll ticks & status to all /ws/live clients
fyersWebSocket.on('tick', (tick) => {
  broadcastLive({ type: 'tick', payload: tick });
  if (tick.depth50) {
    broadcastLive({ type: 'depth', payload: { symbol: tick.symbol, ts: tick.ts, ...tick.depth50, source: tick.source } });
  }
});

fyersWebSocket.on('status', (status) => {
  broadcastLive({ type: 'status', payload: status });
});

liveWss.on('connection', async (ws) => {
  liveClients.add(ws);
  sendJson(ws, { type: 'status', payload: getFyersWsStatus() });
  try {
    const recStatus = await getRecorderStatus();
    sendJson(ws, { type: 'recorder', payload: recStatus });
  } catch {
    // ignore
  }

  ws.on('message', (raw) => {
    try {
      const msg = JSON.parse(String(raw));
      const action = String(msg.action || '').toLowerCase();
      if (action === 'subscribe' && Array.isArray(msg.symbols)) {
        subscribeDataSymbols(msg.symbols);
      } else if (action === 'unsubscribe' && Array.isArray(msg.symbols)) {
        unsubscribeDataSymbols(msg.symbols);
      } else if (action === 'subscribe_tbt' && Array.isArray(msg.symbols)) {
        subscribeTbtSymbols(msg.symbols);
      } else if (action === 'start_poll' && Array.isArray(msg.symbols)) {
        startFallbackPolling(msg.symbols, Number(msg.intervalMs) || 15000);
      } else if (action === 'stop_poll') {
        stopFallbackPolling();
      } else if (action === 'ping') {
        sendJson(ws, { type: 'heartbeat', ts: Date.now() });
      }
    } catch (err) {
      sendJson(ws, { type: 'error', message: err.message });
    }
  });

  ws.on('close', () => {
    liveClients.delete(ws);
  });
});

// Stateful real-data replay WebSocket session
replayWss.on('connection', (ws) => {
  const session = {
    frames: [],
    index: 0,
    playing: false,
    speed: 1,
    timer: null,
    symbol: null,
    date: null,
    resolution: '1m',
    hasDepth50: false,
    provenance: null,
  };

  const stopTimer = () => {
    if (session.timer) {
      clearInterval(session.timer);
      session.timer = null;
    }
  };

  const emitState = (done = false) => {
    sendJson(ws, {
      type: 'replay_state',
      payload: {
        playing: session.playing,
        index: session.index,
        total: session.frames.length,
        speed: session.speed,
        symbol: session.symbol,
        date: session.date,
        resolution: session.resolution,
        hasDepth50: session.hasDepth50,
        provenance: session.provenance,
        done,
      },
    });
  };

  const emitFrame = (idx) => {
    const f = session.frames[idx];
    if (!f) return;
    sendJson(ws, {
      type: 'replay_frame',
      payload: { ...f, index: idx, total: session.frames.length },
    });
    if (f.depth) {
      sendJson(ws, {
        type: 'depth',
        payload: { symbol: session.symbol, ts: f.ts, ...f.depth, source: f.source },
      });
    }
  };

  const startPlayback = () => {
    stopTimer();
    if (session.frames.length === 0) return;
    if (session.index >= session.frames.length - 1) session.index = 0;
    session.playing = true;
    emitState(false);

    const intervalMs = Math.max(40, Math.round(1000 / Math.max(0.25, session.speed)));
    session.timer = setInterval(() => {
      if (!session.playing || ws.readyState !== 1) {
        stopTimer();
        return;
      }
      if (session.index >= session.frames.length) {
        session.playing = false;
        stopTimer();
        emitState(true);
        return;
      }
      emitFrame(session.index);
      session.index += 1;
      if (session.index >= session.frames.length) {
        session.playing = false;
        stopTimer();
        emitState(true);
      } else if (session.index % 5 === 0) {
        emitState(false);
      }
    }, intervalMs);
  };

  ws.on('message', async (raw) => {
    try {
      const msg = JSON.parse(String(raw));
      const action = String(msg.action || '').toLowerCase();

      if (action === 'load') {
        stopTimer();
        session.playing = false;
        const data = await loadReplayData({
          symbol: msg.symbol,
          date: msg.date,
          resolution: msg.resolution,
          fromTs: msg.fromTs,
          toTs: msg.toTs,
        });
        session.frames = data.frames || [];
        session.index = 0;
        session.symbol = data.symbol;
        session.date = data.date;
        session.resolution = data.resolution;
        session.hasDepth50 = Boolean(data.hasDepth50);
        session.provenance = data.provenance;
        emitState(session.frames.length === 0);
        if (session.frames.length > 0) {
          emitFrame(0);
          session.index = 1;
        } else {
          sendJson(ws, {
            type: 'error',
            message:
              data.provenance?.warning ||
              `No real ${data.resolution} replay data available for ${data.symbol}.`,
          });
        }
      } else if (action === 'play') {
        if (msg.speed) session.speed = Math.min(60, Math.max(0.25, Number(msg.speed) || 1));
        startPlayback();
      } else if (action === 'pause') {
        session.playing = false;
        stopTimer();
        emitState(false);
      } else if (action === 'step') {
        session.playing = false;
        stopTimer();
        const stepCount = Math.max(1, Math.min(50, Number(msg.count) || 1));
        for (let i = 0; i < stepCount && session.index < session.frames.length; i++) {
          emitFrame(session.index);
          session.index += 1;
        }
        emitState(session.index >= session.frames.length);
      } else if (action === 'seek') {
        const target = Math.max(0, Math.min(session.frames.length - 1, Number(msg.index) || 0));
        session.index = target;
        if (session.frames.length > 0) {
          emitFrame(target);
          session.index = Math.min(session.frames.length, target + 1);
        }
        emitState(false);
      } else if (action === 'speed') {
        session.speed = Math.min(60, Math.max(0.25, Number(msg.speed) || 1));
        if (session.playing) {
          startPlayback();
        } else {
          emitState(false);
        }
      } else if (action === 'reset') {
        session.playing = false;
        stopTimer();
        session.index = 0;
        if (session.frames.length > 0) {
          emitFrame(0);
          session.index = 1;
        }
        emitState(false);
      }
    } catch (err) {
      sendJson(ws, { type: 'error', message: err.message });
    }
  });

  ws.on('close', () => {
    stopTimer();
  });
});

// Route WebSocket upgrades cleanly
server.on('upgrade', (req, socket, head) => {
  try {
    const pathname = new URL(req.url || '/', `http://${req.headers.host || 'localhost'}`).pathname;
    if (pathname === '/ws/live') {
      liveWss.handleUpgrade(req, socket, head, (ws) => liveWss.emit('connection', ws, req));
    } else if (pathname === '/ws/replay') {
      replayWss.handleUpgrade(req, socket, head, (ws) => replayWss.emit('connection', ws, req));
    } else {
      socket.destroy();
    }
  } catch {
    socket.destroy();
  }
});

// Periodic heartbeat & recorder telemetry broadcast
const heartbeatTimer = setInterval(async () => {
  if (liveClients.size === 0) return;
  broadcastLive({ type: 'heartbeat', ts: Date.now() });
  try {
    const rec = await getRecorderStatus();
    broadcastLive({ type: 'recorder', payload: rec });
  } catch {
    // ignore
  }
}, 15000);
if (typeof heartbeatTimer.unref === 'function') heartbeatTimer.unref();

server.listen(PORT, HOST, () => {
  console.log(`[server] PatternPulse NSE running at http://localhost:${PORT} (bound ${HOST}:${PORT})`);

  // Connect FYERS WS automatically only if credentials are already configured via env
  if (getFyersCredentialsInternal().configured) {
    connectFyersWs().catch((err) => {
      console.warn('[server] Initial FYERS WS connect skipped:', err.message);
    });
  }

  // Non-blocking background NSE universe warm so healthcheck responds immediately in <200ms
  setImmediate(() => {
    refreshUniverse(false).catch((err) => {
      console.error('[server] Initial universe warm error:', err.message);
    });
  });

  const refreshTimer = setInterval(() => {
    refreshUniverse(false).catch(() => {});
  }, UNIVERSE_REFRESH_INTERVAL_MS);
  if (typeof refreshTimer.unref === 'function') refreshTimer.unref();
});
