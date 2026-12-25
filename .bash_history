ls
cd src
ls
cd ..
ls
gh auth status
git add .
git commit -m "Initial commit: PatternPulse NSE"
gh repo create stock-patterns --private --source=. --remote=origin --push
gh auth login
ls
cat <<'EOF' > .gitignore
# Dependencies & build output
node_modules/
dist/
*.tsbuildinfo
.cache/
.turbo/
coverage/

# Environment variables, local secrets & service accounts (CRITICAL)
.env
.env.*
!.env.example
*firebase-adminsdk*.json
*service-account*.json
*.pem
*.key

# Firebase / Cloud tooling caches
.firebase/
firestore-debug.log
ui-debug.log

# Runtime market caches
data/cache/

# Recorded tick archives (comment out if you want pre-seeded ticks tracked in Git)
data/ticks/

# Logs, IDE & OS files
*.log
npm-debug.log*
yarn-debug.log*
pnpm-debug.log*
.DS_Store
Thumbs.db
.vscode/
.idea/
EOF

ls
git init
ls
git branch -M main
git add .
git status
ls -a
git commit -m "Initial commit: Stock-Patterns"
git remote add origin https://github.com/pravnblzr/stock-patterns.git
git push -u origin main
git remote add origin git@github.com:pravnblzr/stock-patterns.git
git push -u origin main
gh auth status
gh auth refresh -h github.com -s repo
zip -r antigravity-project.zip antigravity/
