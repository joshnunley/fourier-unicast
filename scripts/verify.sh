#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

runner=(lake env)
if [[ "${1:-}" == --env ]]; then runner=(); shift; fi
case "${1:-}" in
  --fetch|--core) [[ $# == 1 ]] || exit 2 ;;
  --source) [[ $# == 2 ]] || exit 2 ;;
  *) echo "Usage: bash scripts/verify.sh [--env] (--fetch | --source PATH | --core)" >&2; exit 2 ;;
esac
if command -v sha256sum >/dev/null; then
  sha256sum --check evidence/lean.sha256
else
  shasum -a 256 -c evidence/lean.sha256
fi
if [[ "${#runner[@]}" == 0 ]]; then exec bash lean/check.sh "$@"; fi
exec "${runner[@]}" bash lean/check.sh "$@"
