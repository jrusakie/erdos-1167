#!/usr/bin/env bash
# Full acceptance is the default. --quick is explicitly partial.
set -euo pipefail
umask 077
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [ "$#" -gt 1 ]; then echo "usage: verify.sh [--accept|--quick]" >&2; exit 2; fi
case "${1:---accept}" in
  --accept|--checkers) mode=accept ;;
  --quick) mode=quick ;;
  *) echo "usage: verify.sh [--accept|--quick]" >&2; exit 2 ;;
esac
exec python3 -B "$here/checks/verify.py" "$mode"
