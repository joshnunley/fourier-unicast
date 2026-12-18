#!/usr/bin/env bash
# Run under lake env or a matching Lean/Mathlib environment.
set -euo pipefail
cd "$(dirname "$0")/.."
out="$(mktemp -d "${TMPDIR:-/tmp}/unicast.XXXXXXXX")"
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
version="$(lean --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.33.1,"* ]] || { echo 'Expected Lean 4.33.1.' >&2; exit 1; }
modules=(
  Cycles Protocol Machine Delivery Circuit Stages
  Placement Transform Links Balls Routing Capacity
  Comparison Coordinates Integral Clear Scaled Groups
  Enlarge Overlay Abelian Layer Universal Digits
  Fourier Radices Sizing Reduction Recipe Schedule
  Cluster Cubic Simulation Regular Growth Rate
  Exponent Exchange Separate Sessions Partners
)
case "${1:-}" in
  --core) ;;
  --source|--fetch) modules+=(Programs Main) ;;
  *) echo "Use --core, --source PATH or --fetch." >&2; exit 2 ;;
esac
reports=0
for mod in "${modules[@]}"; do
  if [[ "$mod" == "Programs" ]]; then
    python3 scripts/upstream.py "$out" "$@"
    for number in 0 1 2 3; do
      name="PrimeGroup$number"
      echo "Checking upstream $name"
      if ! lean -j2 -DautoImplicit=false -R "$out" -o "$out/$name.olean" "$out/$name.lean" > "$out/$name.log" 2>&1; then
        cat "$out/$name.log"
        exit 1
      fi
      sed "s|$out/||g" "$out/$name.log"
      if grep -Eq 'sorry|error:' "$out/$name.log"; then exit 1; fi
    done
  fi
  src="lean/$mod.lean"
  log="$out/$mod.log"
  printf '\nChecking %s\n' "$src"
  if grep -En '(^|[^[:alnum:]_])(axiom|admit|sorry|sorryAx|unsafe|native_decide|run_tac|implemented_by|extern)([^[:alnum:]_]|$)' "$src"; then
    echo "Unexpected construct in $src" >&2
    exit 1
  fi
  if ! lean -DwarningAsError=true -R lean -o "$out/$mod.olean" "$src" > "$log" 2>&1; then
    cat "$log"
    exit 1
  fi
  cat "$log"
  # A report is required for every explicit #print command, in source order.
  sed -n 's/^#print axioms //p' "$src" > "$out/names"
  test -s "$out/names"
  sed -nE "s/^'([^']+)' (depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms)$/\1/p" "$log" > "$out/reports"
  if ! diff -u "$out/names" "$out/reports" || grep -Eq 'warning:|error:|sorryAx' "$log"; then
    echo "Check diagnostics and dependencies for $mod" >&2
    exit 1
  fi
  reports=$((reports + $(wc -l < "$out/reports")))
done
for f in lean/*.lean; do
  if [[ "$1" == --core && ( "$f" == lean/Main.lean || "$f" == lean/Programs.lean ) ]]; then continue; fi
  test -f "$out/$(basename "$f" .lean).olean" || { echo "Omitted $f" >&2; exit 1; }
done
printf '\nChecked %d modules and %d axiom reports.\n' "${#modules[@]}" "$reports"
