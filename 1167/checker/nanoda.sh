#!/usr/bin/env bash
# usage: checker/nanoda.sh WORKDIR [LOGDIR]
#
# Checks the theorems with nanoda, a type checker for Lean written in Rust. lean4export writes all
# constants on which the theorems in roots.txt depend to a file, and nanoda checks this file.
#
# Local changes: pinned isolated builds, full inventory, type and argument controls.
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

[ -f "$project/.lake/build/lib/lean/Enlace/Todos.olean" ] || die "build all modules first"
command -v cargo >/dev/null || die "cargo was not found"
[ ! -e "$logs/nanoda.log" ] || die "log already exists"
python3 "$here/../checks/protocol.py"
python3 "$here/../checks/sources.py" nanoda_lib "$work"
python3 "$here/../checks/sources.py" lean4export "$work"
[ "$(git -C "$work/nanoda_lib" rev-parse HEAD)" = "$nanoda_commit" ] || die "nanoda revision"
[ "$(git -C "$work/lean4export" rev-parse HEAD)" = "$export_commit" ] || die "exporter revision"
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
  (cd "$work" && RUST_BACKTRACE=0 nanoda_lib/target/release/nanoda_bin "$1") >"$work/output.txt" 2>&1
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
  modules='Enlace.Todos'
  echo "binary sha256 $(sha256 "$work/nanoda_lib/target/release/nanoda_bin")"
  echo "exporter sha256 $(sha256 "$work/lean4export/.lake/build/bin/lean4export")"
  echo "configuration sha256 $(sha256 "$here/nanoda-main.json")"
  # lean4export panics if a name in roots.txt does not exist; without the variable it would continue.
  # shellcheck disable=SC2046,SC2086 # lists of names without spaces or special characters
  (cd "$project" && LEAN_ABORT_ON_PANIC=1 lake env "$work/lean4export/.lake/build/bin/lean4export" $modules -- $(cat "$here/roots.txt")) \
    >"$work/main.ndjson" 2>"$work/export-errors.txt" || { tail -n 20 "$work/export-errors.txt"; return 1; }
  echo "== the theorems in roots.txt: export with sha256 $(sha256 "$work/main.ndjson")"
  python3 "$here/../checks/export.py" "$work/main.ndjson" "$logs" || return 1
  : >"$work/main.pp"
  config main statements || return 1
  code=0
  nanoda main.json || code=$?
  cat "$work/output.txt"
  echo "exit $code"
  [ "$code" -eq 0 ] || return 1
  n=$(sed -n 's/^Checked \([0-9][0-9]*\) declarations with no errors$/\1/p' "$work/output.txt")
  if [ -z "$n" ] || [ "$n" -eq 0 ]; then echo "no declarations were checked"; return 1; fi
  [ "$n" -eq "$(wc -l <"$logs/nanoda.names")" ] || { echo "wrong inventory count"; return 1; }
  for root in $(head -5 "$here/roots.txt"); do
    grep -Fq "theorem $root " "$work/main.pp" || { echo "no printed type for $root"; return 1; }
  done
  local what
  for what in wrongtype wrongarg; do
    echo "== rejection control $what"
    config "$what" || return 1
    code=0
    nanoda "$what.json" || code=$?
    cat "$work/output.txt"
    echo "exit $code"
    if [ "$code" -eq 0 ]; then echo "the control was accepted"; return 1; fi
    grep -Fq 'assertion failed: self.def_eq(u, v)' "$work/output.txt" ||
      { echo "the control failed for another reason"; return 1; }
  done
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
