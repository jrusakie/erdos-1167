#!/usr/bin/env bash
# usage: verify.sh [--quick | --checkers]
#
# Builds the Lean project and checks it. Needed: elan, git, python3. Before the first run download the
# compiled Mathlib with (cd lean && lake exe cache get). The script runs from any directory.
#
#   (no option)  compare the statement with the pinned text of Formal Conjectures; search the sources;
#                build; check the theorems and their axioms, the controls, the axioms of all
#                declarations and the dependencies of the theorems; replay every module with the kernel
#                of Lean (leanchecker), one module per process
#   --quick      the same without leanchecker
#   --checkers   in addition check the theorems with Lean4Lean and nanoda, which are fetched and built
#                in a temporary directory (see checker/); this needs cargo and a network connection
#
# The output of each step is written to a file in the directory $LOG_DIR, by default a new temporary
# directory. The script stops at the first step that fails, with an exit code other than 0.
set -euo pipefail
usage() { awk 'NR > 1 && /^#/ { sub(/^# ?/, ""); print; next } NR > 1 { exit }' "$0" >&2; exit 2; }

replay=1 checkers=0
if [ $# -gt 1 ]; then usage; fi
case ${1:-} in
  '') ;;
  --quick) replay=0 ;;
  --checkers) checkers=1 ;;
  *) usage ;;
esac

if [ -n "${LOG_DIR:-}" ]; then mkdir -p "$LOG_DIR"; else LOG_DIR=$(mktemp -d); fi
logs=$(cd "$LOG_DIR" && pwd)
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "${work:?}"' EXIT
echo "logs in $logs"

# Run a command, write its output to a file, and print one line.
step() { # NAME LOG_FILE TEXT COMMAND [ARGUMENT...]; TEXT describes the command in the first line of the log
  local name=$1 log=$logs/$2 text=$3 start=$SECONDS
  shift 3
  echo "# $(date -u '+%Y-%m-%d %H:%M UTC')  $text" >"$log"
  if "$@" >>"$log" 2>&1; then
    echo "ok      $name ($((SECONDS - start)) s)"
  else
    echo "FAILED  $name; the end of $log:" >&2
    tail -n 40 "$log" >&2
    exit 1
  fi
}

# `set -e` has no effect in the functions that `step` calls, so each command is followed by `|| return 1`.
statement() {
  python3 checks/compare.py --controls || return 1
}

sources() {
  python3 checks/scan_sources.py --self-test || return 1
  python3 checks/scan_sources.py || return 1
}

lean_file() { # FILE
  (cd lean && lake env lean "$1") || return 1
}

lean_file_with_axioms() { # FILE [THEOREM...]
  local file=$1 output=$work/output.txt code=0
  shift
  python3 checks/axiom_lists.py --self-test || return 1
  lean_file "$file" >"$output" 2>&1 || code=$?
  cat "$output"
  [ "$code" -eq 0 ] || return 1
  python3 checks/axiom_lists.py "lean/$file" "$output" "$@" || return 1
}

build() {
  (cd lean && lake build) || return 1
}

leanchecker_all() ( # a subshell
  cd lean || return 1
  # leanchecker takes a name as a prefix, so the name of the module Erdos1167 would select all modules
  # Erdos1167.*, in one process. That module declares nothing: it contains only imports.
  if grep -vE '^(import [A-Za-z0-9_.]+)?$' Erdos1167.lean; then echo "Erdos1167.lean must contain only imports"; return 1; fi
  modules=$({ find Erdos1167 Transfer FirstOrder -name '*.lean' && cd vendor && find OAI ForcingToolkit -name '*.lean'; } |
    sed 's/\.lean$//; s,/,.,g' | LC_ALL=C sort) || return 1
  n=0
  for module in $modules; do
    LEAN_NUM_THREADS=1 lake env leanchecker -v "$module" || return 1
    n=$((n + 1))
  done
  echo "$n modules replayed"
  [ "$n" -gt 0 ] || return 1
)

step "statement of Formal Conjectures" statement.log "python3 checks/compare.py --controls" statement
step "search of the sources" sources.log "python3 checks/scan_sources.py" sources
step "build" build.log "lake build" build
step "theorems and their axioms" check.log "lake env lean Check.lean" lean_file_with_axioms Check.lean \
  FO.faithful forced_PhiV FO.exists_model FO.not_provable FO.consistent_not_Q holds_of_generic \
  Textbook.statement_of_gch_of_jensen Textbook.not_refutable_of_jensen
step "controls and their axioms" controls.log "lake env lean CheckControls.lean" lean_file_with_axioms CheckControls.lean
step "axioms of all declarations" audit.log "lake env lean AxiomAudit.lean" lean_file AxiomAudit.lean
step "dependencies of the theorems" dependencies.log "lake env lean Dependencies.lean" lean_file Dependencies.lean
if [ "$replay" -eq 1 ]; then
  step "replay of every module" leanchecker.log "leanchecker, one process per module" leanchecker_all
fi
if [ "$checkers" -eq 1 ]; then
  bash checker/lean4lean.sh "$work/lean4lean" "$logs"
  bash checker/nanoda.sh "$work/nanoda" "$logs"
fi
echo "All steps passed."
