#!/usr/bin/env bash
# usage: checker/lean4lean.sh WORKDIR [LOGDIR]
#
# Checks the theorems with Lean4Lean, a type checker for Lean written in Lean, in two variants: the
# original with the driver of driver.patch, and the strict variant of strict.patch, which tests that
# the terms in a reduction step are well typed. All constants on which the theorems in roots.txt
# depend are checked, beginning with the empty environment.
#
# Local changes: lock the roots, emit a full inventory and add an argument control.
# The project must have been built (lake build in lean/). WORKDIR is created if necessary; Lean4Lean
# is fetched into it at a fixed commit. The two logs are written to LOGDIR (default: WORKDIR).
# The exit code is not 0 if a check fails, if the number of declarations is 0, if an axiom other than
# propext, Classical.choice, Quot.sound occurs, or if a control does not behave as expected.
set -euo pipefail
commit=d51e8adaabaaed19d838adbece49757d2a770b3c
usage() { awk 'NR > 1 && /^#/ { sub(/^# ?/, ""); print; next } NR > 1 { exit }' "$0" >&2; exit 2; }
if [ $# -lt 1 ] || [ $# -gt 2 ]; then usage; fi
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project=$(cd "$here/../lean" && pwd)
mkdir -p "$1" "${2:-$1}"
work=$(cd "$1" && pwd)
logs=$(cd "${2:-$1}" && pwd)
src=$work/lean4lean
bin=$src/.lake/build/bin
export LEAN_ABORT_ON_PANIC=1

die() { echo "lean4lean.sh: $*" >&2; exit 1; }

[ -f "$project/.lake/build/lib/lean/Enlace/Todos.olean" ] || die "build all modules first"
python3 "$here/../checks/protocol.py"
python3 "$here/../checks/sources.py" lean4lean "$work"
[ "$(git -C "$src" rev-parse HEAD)" = "$commit" ] || die "wrong commit of Lean4Lean"
for variant in original strict; do
  [ ! -e "$logs/lean4lean-$variant.log" ] || die "log already exists for $variant"
done

# A line "checked N declarations" with N > 0, only the three axioms, nothing unsafe, partial, nested or mutual.
judge() { # FILE
  local n axioms a
  n=$(sed -n 's/^checked \([0-9][0-9]*\) declarations.*/\1/p' "$1")
  if [ -z "$n" ] || [ "$n" -eq 0 ]; then echo "no declarations were checked"; return 1; fi
  if ! grep -q '; unsafe or partial #\[\]; nested or mutual inductive types #\[\];' "$1"; then
    echo "unsafe, partial, nested or mutual declarations"; return 1
  fi
  if ! grep -q '^axioms #\[.*\]; unsafe' "$1"; then echo "no list of axioms"; return 1; fi
  axioms=$(sed -n 's/^axioms #\[\([^]]*\)\]; unsafe.*/\1/p' "$1" | tr ',' ' ')
  for a in $axioms; do
    case $a in
      propext | Classical.choice | Quot.sound) ;;
      *) echo "unexpected axiom $a"; return 1 ;;
    esac
  done
}

closure() { # OUTPUT [OPTION]; the exit code is that of the checker
  local roots
  read -r -d '' -a roots <"$here/roots.txt" || true
  if [ "${#roots[@]}" -eq 0 ]; then echo "no names in roots.txt" >"$1"; return 1; fi
  (cd "$project" && lake env "$bin/closurecheck" "$modules" "${roots[@]}" ${2+"$2"}) >"$1" 2>&1
}

modules=Enlace.Todos

check() { # VARIANT; prints the log
  local out=$work/output.txt code
  echo "# $(date -u '+%Y-%m-%d %H:%M UTC')  checker/lean4lean.sh, $1 variant"
  echo "Lean4Lean commit $commit"
  (cd "$src" && lake build closurecheck stricttests) >"$work/build-$1.txt" 2>&1 || { tail -n 40 "$work/build-$1.txt"; return 1; }
  tail -n 1 "$work/build-$1.txt"
  echo "== the theorems in roots.txt"
  code=0
  # A compiled Lean program continues with a default value after a panic, unless this variable is set.
  echo "binary sha256 $(python3 -c 'from pathlib import Path; import hashlib,sys; print(hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest())' "$bin/closurecheck")" || return 1
  LEAN_ABORT_ON_PANIC=1 L4L_INVENTORY="$logs/lean4lean-$1.names" closure "$out" || code=$?
  cat "$out"
  echo "exit $code"
  [ "$code" -eq 0 ] || return 1
  judge "$out" || return 1
  python3 "$here/../checks/checked_names.py" "$out" "$logs/lean4lean-$1.names" || return 1
  grep -Fxq 'REJECTED Erdos1167.Certificate.independence_of_zfc declTypeMismatch' "$out" || return 1
  grep -Fxq 'REJECTED Erdos1167.Certificate.weaken_consistency appTypeMismatch' "$out" || return 1
  echo "== controls for the conversion steps"
  (cd "$project" && lake env "$bin/stricttests") >"$out" 2>&1 || { cat "$out"; return 1; }
  cat "$out"
  # The original accepts all eleven; the strict variant accepts exactly the three that are well typed.
  awk -v strict="$([ "$1" = strict ] && echo 1 || echo 0)" '
    { n++; accepted = ($0 ~ /: accepted$/); good = ($0 ~ /, well typed: /) || !strict; if (accepted != good) bad = 1 }
    END { exit (bad || n != 11) }' "$out" || { echo "unexpected result of these controls"; return 1; }
  echo "== result: passed"
}

run() { # VARIANT
  if (check "$1") >"$logs/lean4lean-$1.log" 2>&1; then
    echo "lean4lean, $1: $(sed -n 's/^checked \([0-9]*\) declarations.*/\1/p' "$logs/lean4lean-$1.log") declarations checked; controls passed"
  else
    tail -n 40 "$logs/lean4lean-$1.log" >&2
    die "the $1 variant failed"
  fi
}

git -C "$src" apply "$here/driver.patch"
git -C "$src" apply "$here/inventory.patch"
run original
git -C "$src" apply "$here/strict.patch"
run strict
