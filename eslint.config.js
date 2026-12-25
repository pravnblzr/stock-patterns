import securityRules from '@firebase/eslint-plugin-security-rules';

export default [
  {
    ignores: ['node_modules/**', 'dist/**', 'data/**'],
  },
  securityRules.configs['flat/recommended'],
];
