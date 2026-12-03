# Tanglegrams in Lean

The target is the question at the end of §1 of [the paper by Éva Czabarka, Alec Helm, and László A. Székely](https://arxiv.org/html/2505.00163v1#S1). If $k(T)$ is the number of four-leaf sets inducing a nonplanar tanglegram, is there a function $B$ such that $\mathrm{crt}(T) \leq B(k(T))$ for every $T$? The [English manuscript](../paper/main.pdf) proves the bound $\binom{4k(T)}{2}$. The [concordance](../paper/LEAN-CORRESPONDENCE.md) relates the manuscript to the formal proof.

The model assigns a shared label to the endpoints of each matching edge. Choosing the order of the children at each fork gives exactly the leaf orders of plane drawings, by the cluster interval characterization in Lemma 3 of the paper. Pair crossings are inversions between the orders read in the same direction along the two leaf lines. The restriction lemma `PlaneTree.restrictedFrontiers_eq_prune` identifies filtering the orders with pruning the trees. The paper's Theorem 1 then identifies the nonplanar induced quartets with its cross-responsible sets. [Model](Tanglegrams/Model.lean), [Restriction](Tanglegrams/Restriction.lean), [arXiv:2505.00163](https://arxiv.org/html/2505.00163v1)

## Main theorems

Import `Tanglegrams` to use these theorems. [TargetProof](Tanglegrams/TargetProof.lean)

| Theorem | Statement |
|---|---|
| `Tanglegrams.Tanglegram.cleanLayout` | Every tanglegram has a layout where each matching edge involved in a crossing belongs to some nonplanar induced quartet. |
| `Tanglegrams.quadraticBound` | Every tanglegram with $k$ nonplanar induced quartets has crossing number at most $\binom{4k}{2}$. |
| `Tanglegrams.boundedByBadQuartets` | There is a function of the number of nonplanar induced quartets that bounds the crossing number of every tanglegram. |

## Proof modules

| Formal result | Lean modules |
|---|---|
| Admissible orders, restrictions, crossing counts, bad quartets and the exact quantified target | [Model](Tanglegrams/Model.lean), [Restriction](Tanglegrams/Restriction.lean), [Bounds](Tanglegrams/Bounds.lean) |
| Unconditional induced-quartet planarity criterion | [KuratowskiProof](Tanglegrams/KuratowskiProof.lean), [KuratowskiMarked](Tanglegrams/KuratowskiMarked.lean), [KuratowskiInsertion](Tanglegrams/KuratowskiInsertion.lean) |
| Both sides of a clade split under rerooting, and transport of matching incidence | [RerootedTanglegram](Tanglegrams/RerootedTanglegram.lean), [RerootBushProjection](Tanglegrams/RerootBushProjection.lean), [AttachmentPortProjection](Tanglegrams/AttachmentPortProjection.lean) |
| Short and long obstructions on the real bush graph, the irreducible gap lemma, and the unconditional two-leaf result | [BushPaths](Tanglegrams/BushPaths.lean), [IrreducibleDepth](Tanglegrams/IrreducibleDepth.lean), [IrreducibleLayout](Tanglegrams/IrreducibleLayout.lean), [TwoProtected](Tanglegrams/TwoProtected.lean) |
| Paths of actual components, forced corners, and edge orientation requests | [SplitDirections](Tanglegrams/SplitDirections.lean), [ComponentPaths](Tanglegrams/ComponentPaths.lean), [ComponentAngles](Tanglegrams/ComponentAngles.lean), [EdgePortChoices](Tanglegrams/EdgePortChoices.lean) |
| Conflicting requests force three occupied tracks in one projected component | [CornerWitnesses](Tanglegrams/CornerWitnesses.lean), [FourPortProjection](Tanglegrams/FourPortProjection.lean), [FullEdgeConflicts](Tanglegrams/FullEdgeConflicts.lean) |
| Compatible orientations yield one absolute gap per component, then a layout of the full tanglegram | [RotationIntervals](Tanglegrams/RotationIntervals.lean), [AssembledBushBounds](Tanglegrams/AssembledBushBounds.lean), [PhysicalGapSides](Tanglegrams/PhysicalGapSides.lean), [CoherentRouteAssembly](Tanglegrams/CoherentRouteAssembly.lean) |
| Linear bound in the permutation-rank model of two caterpillars | [Caterpillars](Tanglegrams/Caterpillars.lean) |

## Left to Solve statement

The [standalone statement](left-to-solve/statements/tanglegram-bounded-by-bad-quartets.lean) is a submission template with one intentional `sorry` in the proof slot. It was checked with Lean and Mathlib 4.33.1. The proof library uses `Tanglegrams.boundedByBadQuartets` and builds on Lean 4.35.0. [Platform proposal format](https://lefttosolve.com/propose), [toolchain for the statement](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/9097e2f90e66/lean-toolchain)

## Verification

The proof library uses Lean and Mathlib 4.35.0. Have Git, Python 3.10 or later, and Elan available on the command path. Elan reads `lean-toolchain`. Lake uses `lake-manifest.json` to fix Mathlib and its transitive dependencies to exact Git revisions. The first dependency fetch needs network access. From this directory, fetch the precompiled Mathlib cache to speed up the first verification, then build and audit the project.

~~~sh
lake exe cache get
python -B verify.py
~~~

If the precompiled cache is unavailable, `python -B verify.py` can still build from the dependency sources.

For an existing Lake Mathlib cache, supply `--packages PATH`, the directory containing `mathlib` and its sibling packages, and optionally `--lean PATH`. The script checks that all proof modules are listed, checks that the export matches the model, builds the modules, and checks examples by kernel reduction. The audit checks the transitive axiom dependencies of the project's theorems and definitions against `propext`, `Classical.choice`, and `Quot.sound`. [Verification](Tanglegrams/Verification.lean)

## Citation and license

For the title and repository URL to cite, see the [project citation](../README.md#citation).

The Lean formalization, standalone statement template, and supporting code and configuration are licensed under [Apache 2.0](../LICENSES/Apache-2.0.txt). The project documentation is licensed under [CC BY 4.0](../LICENSES/CC-BY-4.0.txt). Mathlib is an external dependency under its [own Apache 2.0 license](https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.35.0/LICENSE). See the [license scope and third-party notices](../LICENSE.md).
