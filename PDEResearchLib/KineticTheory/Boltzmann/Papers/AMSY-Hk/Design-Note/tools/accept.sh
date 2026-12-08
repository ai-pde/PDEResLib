#!/bin/bash
# Design acceptance tests of REFACTOR-ROADMAP §11 item 7, on the main AMSY-Hk folders
# (Supplementary/ excluded). Read-only: it only runs find, grep, wc and awk.
# usage: bash accept.sh [REPO]   (default REPO = ~/pde_ai)
REPO=${1:-$HOME/pde_ai}
A=$REPO/PDEResLib/KineticTheory/Boltzmann/Papers/AMSY-Hk
[ -d "$A" ] || { echo "no AMSY-Hk folder under $REPO"; exit 1; }
cd "$A" || exit 1
G() { grep -rn --include='*.lean' --exclude-dir=Supplementary "$@" . ; }
GL() { grep -rl --include='*.lean' --exclude-dir=Supplementary "$@" . ; }
cnt() { G "$@" | wc -l; }
FAIL=0
res() { if [ "$1" = PASS ]; then echo "  -> PASS"; else echo "  -> $1"; FAIL=$((FAIL + 1)); fi; }
hdr() { echo; echo "== $1"; }
show() { sed 's/^/     /' | cut -c1-150 | head -${1:-15}; }

hdr "1. Solution notion: main statements use the paper's weak formulation"
n=$(grep -c 'IsPaperWeakSolution' Main/LocalStatement.lean Main/GlobalStatement.lean \
  | awk -F: '{s += $2} END {print s}')
echo "  IsPaperWeakSolution in Main/*Statement.lean: $n"
# the mode-wise predicate only: `P.IsWeakSolution` etc. (the framework's notion) is not counted
MW='(?<![.\w])IsWeakSolution\b'
m=$(grep -cP "$MW" Main/LocalStatement.lean Main/GlobalStatement.lean \
  | awk -F: '{s += $2} END {print s}')
echo "  mode-wise IsWeakSolution in Main/*Statement.lean: $m"
echo "  main files mentioning the mode-wise IsWeakSolution (expected: only the equivalence files):"
GL -P "$MW" | sort | show 40
k=$(GL -P "$MW" | grep -v 'PaperWeakForm/Equivalence' | wc -l)
echo "  files outside Spaces/PaperWeakForm/Equivalence*: $k"
if [ "$n" -gt 0 ] && [ "$m" -eq 0 ] && [ "$k" -eq 0 ]; then res PASS
elif [ "$n" -gt 0 ] && [ "$m" -eq 0 ]; then res "PARTIAL (statements pass; IsWeakSolution still used in $k files)"
else res FAIL; fi

hdr "2. No Galerkin in x"
n=$(cnt 'ProjectedEvolutionData\|FrozenGalerkin\|galerkin')
echo "  grep ProjectedEvolutionData|FrozenGalerkin|galerkin: $n"
G 'ProjectedEvolutionData\|FrozenGalerkin\|galerkin' | show
echo "  (case-insensitive 'galerkin', informational: $(cnt -i galerkin))"
G -i galerkin | show 5
l=$(grep -c 'exists_weak_solution' LocalExistence/Linear/FrozenFramework.lean)
echo "  exists_weak_solution used in LocalExistence/Linear/FrozenFramework.lean: $l"
if [ "$n" -eq 0 ] && [ "$l" -gt 0 ]; then res PASS; else res FAIL; fi

hdr "3. Real, typed spaces"
n=$(grep -c 'IsReal' Main/LocalStatement.lean Main/GlobalStatement.lean \
  | awk -F: '{s += $2} END {print s}')
echo "  IsReal in Main/*Statement.lean: $n"
grep -n 'IsReal' Main/LocalStatement.lean Main/GlobalStatement.lean | show
s=$(cnt 'scoped instance\|attribute \[local instance')
echo "  scoped instance | attribute [local instance: $s"
G 'scoped instance\|attribute \[local instance' | show
if [ "$s" -eq 0 ] && [ "$n" -eq 0 ]; then res PASS
else res "CHECK (IsReal lines above may be the uniform auxiliary statement)"; fi
echo "  (named global instances on statement types: not grep-checkable; review by hand)"

hdr "4. Performance"
echo "  maxHeartbeats options above 1000000 (not allowed):"
G -o 'maxHeartbeats [0-9]*' \
  | awk '{v = $NF + 0; if (v > 1000000) print v "\t" $0}' | sort -n | show 40
echo "  maxHeartbeats options in (400000, 1000000] (each needs a reason in REFACTOR-LOG.md):"
G -o 'maxHeartbeats [0-9]*' \
  | awk '{v = $NF + 0; if (v > 400000 && v <= 1000000) print v "\t" $0}' | sort -n | show 80
hi=$(G -o 'maxHeartbeats [0-9]*' | awk '{if ($NF + 0 > 1000000) c++} END {print c + 0}')
mid=$(G -o 'maxHeartbeats [0-9]*' | awk '{v = $NF + 0; if (v > 400000 && v <= 1000000) c++}
  END {print c + 0}')
tot=$(cnt 'set_option .*maxHeartbeats')
echo "  heartbeat options total: $tot; in (400k, 1M]: $mid; above 1M: $hi"
r=$(cnt 'respectTransparency')
echo "  respectTransparency: $r"
G 'respectTransparency' | show 5
echo "  exists_mixed_force_clause (re-measure by hand):"
G -B3 'theorem exists_mixed_force_clause' | grep -i 'heartbeat\|theorem' | show 5
if [ "$r" -eq 0 ] && [ "$hi" -eq 0 ]; then
  res "PASS for >1M and respectTransparency; check the $mid options in (400k, 1M] have a reason in REFACTOR-LOG.md"
else res FAIL; fi

hdr "5. One collision operator"
b=$(cnt 'GlobalGaussianCollisionBridge')
f=$(find . -path ./Supplementary -prune -o -name 'GlobalGaussianCollisionBridge*' -print | wc -l)
echo "  GlobalGaussianCollisionBridge: $b mentions, $f files"
echo "  single interface file: $(ls Spectral/PhysicalCollisionForm.lean 2>/dev/null)"
if [ "$b" -eq 0 ] && [ "$f" -eq 0 ]; then res PASS; else res FAIL; fi

hdr "6. One solution notion for f2 (no mild-solution energy or mild => weak files in main)"
echo "  main files with 'Mild' in the name:"
find . -path ./Supplementary -prune -o -iname '*mild*' -print | show
echo "  main files mentioning 'mild' (informational):"
GL -i 'mild' | sort | show 30
n=$(find . -path ./Supplementary -prune -o -iname '*mild*' -print | wc -l)
u=$(find "$REPO/PDEResLib/Toolkit/PDE/LinearEvolution" -iname '*mild*' 2>/dev/null | wc -l)
echo "  mild files in Toolkit/PDE/LinearEvolution (U3' fallback): $u"
if [ "$n" -eq 0 ]; then res PASS; else res "CHECK ($n main files named *mild*)"; fi

hdr "7. One conjugation API, one Fourier coefficient, one Gaussian space, one velocity cutoff"
echo "  conjugation definitions in main:"
G -E '^(noncomputable )?(def|abbrev) [A-Za-z.]*[Cc]onjugation' | show
echo "  Fourier coefficient definitions in main:"
G -E '^(noncomputable )?(def|abbrev) [A-Za-z.]*(FourierCoeff|ModeCoeff)\b' | show
echo "  phaseFourierCoeff is torusModeCoeff:"
G 'def phaseFourierCoeff' -A2 | show 4
echo "  Gaussian space definitions in main:"
G -E '^(noncomputable )?(def|abbrev|structure) [A-Za-z.]*Gaussian[A-Za-z]*Space\b' | show
echo "  velocity cutoff definitions in main:"
G -E '^(noncomputable )?(def|abbrev) [A-Za-z.]*(velocityCutoff|VelocityCutoff|speedCutoff)' | show
echo "  -> REVIEW (definitions listed above; U1 and §9.3 judged by hand)"

hdr "8. Names and statements"
j=$(cnt -i 'jet')
echo "  grep -i jet: $j"
G -i 'jet' | show 10
a=$(grep -c 'AMSYKernel' Main/LocalTheorem.lean Main/GlobalTheorem.lean \
  | awk -F: '{s += $2} END {print s}')
echo "  AMSYKernel in Main/LocalTheorem.lean and Main/GlobalTheorem.lean: $a"
echo "  named weight thresholds (definitions with Threshold in the name):"
G -E '^(noncomputable )?(def|abbrev) [A-Za-z.]*([Tt]hreshold)' | show
if [ "$j" -eq 0 ] && [ "$a" -gt 0 ]; then res PASS; else res FAIL; fi

hdr "9. Layout"
echo "  .lean files per folder (main):"
find . -path ./Supplementary -prune -o -type d -print | sort | while read -r d; do
  c=$(find "$d" -maxdepth 1 -name '*.lean' | wc -l)
  [ "$c" -gt 0 ] && printf '     %3d %s\n' "$c" "${d#./}"
done
mx=$(find . -path ./Supplementary -prune -o -type d -print | while read -r d; do
  find "$d" -maxdepth 1 -name '*.lean' | wc -l; done | sort -n | tail -1)
echo "  largest folder: $mx files"
ex=0; for d in Existence LinearInstance; do [ -d "$d" ] && { echo "  $d/ still exists"; ex=1; }; done
for d in LocalExistence GlobalExistence; do [ -d "$d" ] || { echo "  $d/ missing"; ex=1; }; done
if [ "$mx" -le 21 ] && [ "$ex" -eq 0 ]; then res PASS; else res FAIL; fi

hdr "10. Closure"
echo "  not a grep test: recompute the contribution closure (roadmap §11 item 4)."
echo "  Supplementary imports from main files (should be none):"
s=$(G 'import .*«AMSY-Hk»\.Supplementary' | wc -l)
G 'import .*«AMSY-Hk»\.Supplementary' | show
echo "  main files importing Supplementary: $s"
if [ "$s" -eq 0 ]; then res "PASS for imports; closure itself by hand"; else res FAIL; fi

echo
echo "Main AMSY-Hk: $(find . -path ./Supplementary -prune -o -name '*.lean' -print | wc -l) files,"\
  "$(find . -path ./Supplementary -prune -o -name '*.lean' -print0 | xargs -0 cat | wc -l) lines"
echo "Tests not passing (FAIL, PARTIAL, CHECK): $FAIL"
