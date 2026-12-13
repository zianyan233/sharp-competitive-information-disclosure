# Verification record

**Status: release v1.0.0.** The first Lean build, the second independent
clean build, the aggregate axiom audit, the printed-signature inspection,
exact rational tests and paper layout checks passed. The informal and formal
claims are distinguished in [FORMALIZATION.md](FORMALIZATION.md).

## Lean 4

- Lean 4.33.1, revision 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- Mathlib v4.33.1, revision 0df444a360eaa60ab8c11dca51a86af692955474.
- Direct serial compiler, -j1 -DwarningAsError=true, with freshly built
  project objects ahead of pinned dependencies on the search path.
- Every row below exited 0 for the delivered source. The first project
  build began with empty output and continued across separate sessions.
  Two failed draft modules were corrected before acceptance, without
  reusing a failed object. All retained dependencies were digest-checked.
  The independent direct build is separately recorded below; neither is a Lake run.

| Module | Compiler seconds | Probe seconds | Probes |
|:--|--:|--:|--:|
| Area | 11.276 | 12.882 | 10 |
| Geometry | 40.700 | 42.964 | 6 |
| Envelope | 41.351 | 31.356 | 17 |
| Marking | 43.268 | 34.471 | 9 |
| Aggregate | 40.141 | 31.905 | 6 |
| Law | 38.005 | 37.522 | 9 |
| Lower | 41.460 | 39.202 | 7 |
| Sharpness | 39.418 | 37.723 | 11 |
| Witness | 36.608 | 46.434 | 4 |
| Disclosure | 34.764 | — | — |
| Audit | 42.055 | — | 79 aggregate |

The 79 per-module probes and the 79 in the aggregate [Audit](lean/Audit.lean)
are the **same** set, not 158 different results. The aggregate
[output](verification/axioms.txt) matches the ordered individual reports
byte-for-byte. Every declaration reported exactly propext, Classical.choice
and Quot.sound. No additional axiom occurred. The output SHA-256 is
35d1be39e0674c6ad7dda039d8879fc2dd7a1d18182fb7c20fcebb22670b9571.

The original draft rewrote a square instead of the failure-probability
power in repeated_trial. The corrected proof specifies pow_succ (1-p) n.
The other repair was indentation of four continuation lines in
build_family's record literal. The changes are confined to proofs;
no hypothesis, conclusion or import was changed.

## Exact regression tests

The following checks use Python 3.12.16 with bytecode writes disabled.
The independently rerun source scan on the repaired tree found nine
modules and 79 names, matching the original scan.
The two numerical scripts depend only on the Python standard library,
not on Lean input. Both passed and match their earlier outputs exactly.
All three scripts rejected -O and -OO explicitly with exit 1.

- [Market and envelope checks](verification/check.py), 2.244 s:
  [full output](verification/market.txt). Includes 1,715 empirical laws,
  145,874 slope tests, 720 markets with varying k, 3,036 conditional
  marking checks, and the exact five-sender calculation.
- [Scalar regression checks](verification/check_algebra.py), 1.230 s:
  [full output](verification/algebra.txt). Includes 6,254 capped-primitive
  checks, 12,964 supporting-ray and segment checks, and 251 one-scale
  markets.

These are finite regressions, not proofs for arbitrary probability laws.

## Reproduction

Verify the manifest at the release root before building. The following
commands document a reproduction route, not an additional completed run.
Use a fresh writable copy, a compatible Lean toolchain and a local
Mathlib environment matching the revisions above.

```sh
sha256sum -c SHA256SUMS
python3 -B lean/check_source.py
python3 -B verification/check.py
python3 -B verification/check_algebra.py
```

From the lean directory, with the pinned dependencies available in
LEAN_PATH and the pinned compiler on PATH, the direct replay is:

```sh
set -eu
out=$(mktemp -d)
mkdir "$out/Disclosure"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:$LEAN_PATH"
for m in Area Geometry Envelope Marking Aggregate Law Lower Sharpness Witness; do
  lean -j1 -DwarningAsError=true -o "$out/Disclosure/$m.olean" "Disclosure/$m.lean"
done
lean -j1 -DwarningAsError=true -o "$out/Disclosure.olean" Disclosure.lean
lean -j1 -DwarningAsError=true Audit.lean > "$out/axioms.txt"
cmp "$out/axioms.txt" ../verification/axioms.txt
lean -j1 -DwarningAsError=true ../verification/Signatures.lean
```

The final command was replayed independently. It prints types and
record fields for comparison with the scope document.

## Independent cold verification

All nine modules and the root were independently recompiled from empty
project output with Lean 4.33.1 and a pinned Mathlib dependency cache.
All ten compiled object digests and the full aggregate audit output
matched the first build byte-for-byte. All 79 distinct probes reported
exactly the three standard axioms. Three independent Python replays
matched the reference output and six optimization-mode tests rejected
execution as expected. The nine theorem types and six records,
inductives or definitions in the [printed signatures](verification/signatures.txt)
were checked against the [formalization scope](FORMALIZATION.md).
See the [independent verification summary](verification/independent.md).

## Paper

Two serial pdfLaTeX passes with shell escape disabled produced the
six-page [PDF](paper/paper.pdf) from the [source](paper/paper.tex).
The auxiliary files matched after both passes. The final pass reported
no warnings, unresolved references, missing glyphs or overfull boxes.
Every page was rendered and visually inspected. The five-sender fraction
is displayed without changing its numerical value; the verification
paragraph explicitly separates the paper arguments from the Lean results.
