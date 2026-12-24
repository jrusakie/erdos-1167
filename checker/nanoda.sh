#!/usr/bin/env bash
# usage: checker/nanoda.sh WORKDIR [LOGDIR]
#
# Checks the theorems with nanoda, a type checker for Lean written in Rust. lean4export writes all
# constants on which the theorems in roots.txt depend to a file, and nanoda checks this file.
#
# Needed: git, cargo, python3. The project must have been built (lake build in lean/). WORKDIR is
# created if necessary; nanoda_lib and lean4export are fetched into it at fixed commits. The log is
# written to LOGDIR/nanoda.log (default: WORKDIR). The axioms propext, Classical.choice, Quot.sound are
# permitted, any other axiom in the file is an error. The exit code is not 0 if a check fails, if the
# number of declarations is 0, or if the control (a theorem with the type False) is not rejected.
set -euo pipefail
nanoda_commit=7aa17cf6d5aca6a298db935f5a317076db2d1e25
export_commit=076e8e57707e813375e8f9da8bf989799ace9680 # tag v4.34.0
usage() { awk 'NR > 1 && /^#/ { sub(/^# ?/, ""); print; next } NR > 1 { exit }' "$0" >&2; exit 2; }
if [ $# -lt 1 ] || [ $# -gt 2 ]; then usage; fi
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project=$(cd "$here/../lean" && pwd)
mkdir -p "$1" "${2:-$1}"
work=$(cd "$1" && pwd)
logs=$(cd "${2:-$1}" && pwd)

die() { echo "nanoda.sh: $*" >&2; exit 1; }

[ -f "$project/.lake/build/lib/lean/FirstOrder/Final.olean" ] || die "build the project first: lake build in lean/"
command -v cargo >/dev/null || die "cargo was not found"

fetch() { # URL COMMIT FOLDER
  [ -d "$3/.git" ] || { git init -q "$3"; git -C "$3" remote add origin "$1"; }
  git -C "$3" cat-file -e "$2^{commit}" 2>/dev/null || git -C "$3" fetch -q --depth 1 origin "$2"
  git -C "$3" checkout -q -f --detach "$2"
  git -C "$3" clean -fdq
  [ "$(git -C "$3" rev-parse HEAD)" = "$2" ] || die "wrong commit in $3"
}
fetch https://github.com/ammkrn/nanoda_lib "$nanoda_commit" "$work/nanoda_lib"
fetch https://github.com/leanprover/lean4export "$export_commit" "$work/lean4export"
# The exporter reads the compiled files of the project, so it must be built with the same version of Lean.
cp "$project/lean-toolchain" "$work/lean4export/lean-toolchain"

sha256() { # FILE
  python3 - "$1" <<'PY'
import hashlib, sys
h = hashlib.sha256()
with open(sys.argv[1], 'rb') as f:
    for block in iter(lambda: f.read(1 << 20), b''):
        h.update(block)
print(h.hexdigest())
PY
}

nanoda() { # CONFIG; the exit code is that of nanoda
  (cd "$work" && nanoda_lib/target/release/nanoda_bin "$1") >"$work/output.txt" 2>&1
}

config() { # NAME [statements]: nanoda-main.json with another input file, with or without printed statements
  python3 - "$here/nanoda-main.json" "$work/$1.json" "$1" "${2:-}" <<'PY'
import json, sys
source, target, name, statements = sys.argv[1:]
with open(source, encoding='utf-8') as f:
    c = json.load(f)
c['export_file_path'] = name + '.ndjson'
if statements:
    c['pp_output_path'] = name + '.pp'
else:
    del c['pp_declars'], c['pp_output_path']
with open(target, 'w', encoding='utf-8') as f:
    json.dump(c, f)
PY
}

check() { # prints the log
  local modules code n
  echo "# $(date -u '+%Y-%m-%d %H:%M UTC')  checker/nanoda.sh"
  echo "nanoda_lib commit $nanoda_commit, lean4export commit $export_commit, $(cat "$project/lean-toolchain")"
  (cd "$work/nanoda_lib" && cargo build --release --locked) >"$work/build-nanoda.txt" 2>&1 || { tail -n 40 "$work/build-nanoda.txt"; return 1; }
  (cd "$work/lean4export" && lake build lean4export) >"$work/build-export.txt" 2>&1 || { tail -n 40 "$work/build-export.txt"; return 1; }
  modules='Transfer.Main Transfer.Literal Transfer.Sanity Transfer.KnownCases Erdos1167 FirstOrder.Final FirstOrder.Controls FirstOrder.Textbook'
  # lean4export panics if a name in roots.txt does not exist; without the variable it would continue.
  # shellcheck disable=SC2046,SC2086 # lists of names without spaces or special characters
  (cd "$project" && LEAN_ABORT_ON_PANIC=1 lake env "$work/lean4export/.lake/build/bin/lean4export" $modules -- $(cat "$here/roots.txt")) \
    >"$work/main.ndjson" 2>"$work/export-errors.txt" || { tail -n 20 "$work/export-errors.txt"; return 1; }
  echo "== the theorems in roots.txt: export with sha256 $(sha256 "$work/main.ndjson")"
  : >"$work/main.pp"
  config main statements || return 1
  code=0
  nanoda main.json || code=$?
  cat "$work/output.txt"
  echo "exit $code"
  [ "$code" -eq 0 ] || return 1
  n=$(sed -n 's/^Checked \([0-9][0-9]*\) declarations with no errors$/\1/p' "$work/output.txt")
  if [ -z "$n" ] || [ "$n" -eq 0 ]; then echo "no declarations were checked"; return 1; fi
  echo "== control: the theorem FO.not_provable gets the type False, everything else is unchanged (must be rejected)"
  python3 "$here/corrupt_export.py" "$work/main.ndjson" "$work/control.ndjson" Erdos1167.FO.not_provable || return 1
  config control || return 1
  code=0
  nanoda control.json || code=$?
  head -n 5 "$work/output.txt"
  echo "exit $code"
  if [ "$code" -eq 0 ]; then echo "the control was accepted"; return 1; fi
  if ! grep -q 'assertion failed' "$work/output.txt"; then echo "the control failed for another reason"; return 1; fi
  echo "== statements as printed by nanoda"
  cat "$work/main.pp"
  echo
  echo "== result: passed"
}

if (check) >"$logs/nanoda.log" 2>&1; then
  echo "nanoda: $(sed -n 's/^Checked \([0-9]*\) declarations with no errors$/\1/p' "$logs/nanoda.log") declarations checked; control passed"
else
  tail -n 40 "$logs/nanoda.log" >&2
  die "failed"
fi
