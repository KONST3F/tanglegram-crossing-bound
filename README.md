# Bounding the Tangle Crossing Number by Nonplanar Induced Quartets

[Read the paper (PDF)](paper/main.pdf) · [Main theorems in Lean](lean/Tanglegrams/TargetProof.lean) · [Paper-to-Lean concordance](paper/LEAN-CORRESPONDENCE.md)

A tanglegram pairs the leaves of two rooted binary trees. In a layout, the two trees are drawn without crossings on opposite sides of a strip, and the matching edges run across the strip. The tangle crossing number $\mathrm{crt}(T)$ is the minimum number of crossing pairs of matching edges over all layouts.

In [§1 of their paper](https://arxiv.org/html/2505.00163v1#S1), Éva Czabarka, Alec Helm, and László A. Székely ask whether this minimum can be bounded by a function of the number of four-leaf restrictions that are nonplanar, independently of the size of the tanglegram. They prove that the crossing number is exactly one when there is exactly one such restriction.

## Result

Let $k$ be the number of nonplanar induced quartets and $d$ the number of distinct matching labels in their union. A matching label is *clean* if it belongs to none of these quartets. The structural theorem gives **a single layout in which every clean label is protected from crossings**. Each crossing pair in that layout uses two of the $d$ remaining labels. Since $d\leq 4k$, this gives

$$
\mathrm{crt}(T) \leq \binom{d}{2} \leq \binom{4k}{2}.
$$

The article proves the structural theorem directly. The Lean development models leaf orders by choices at the forks and crossings by inversions between the two orders. The concordance explains the relation between the two proofs, including the use of absolute gap indices in the formal assembly.

| Lean declaration | What it establishes |
| --- | --- |
| [`Tanglegrams.Tanglegram.cleanLayout`](lean/Tanglegrams/TargetProof.lean#L20) | Simultaneous protection of all clean labels. |
| [`Tanglegrams.Tanglegram.crossingNumber_le_choose_dirty`](lean/Tanglegrams/Bounds.lean#L31) | The sharper bound in terms of $d$, given a layout with that protection. |
| [`Tanglegrams.quadraticBound`](lean/Tanglegrams/TargetProof.lean#L31) | The uniform bound in terms of $k$. |
| [`Tanglegrams.boundedByBadQuartets`](lean/Tanglegrams/TargetProof.lean#L35) | The existential statement asked for in the original paper. |

## Verify the Lean proof

Install Git, Python 3.10 or later, and [Elan](https://github.com/leanprover/elan). The [toolchain file](lean/lean-toolchain) selects Lean 4.35.0, and the [Lake manifest](lean/lake-manifest.json) pins Mathlib 4.35.0 and its transitive dependencies to exact Git revisions. The first dependency fetch requires network access.

```sh
cd lean
lake exe cache get
python -B verify.py
```

The cache command is optional and saves recompiling Mathlib. The [verification script](lean/verify.py) builds the project and runs the [axiom audit](lean/Tanglegrams/Verification.lean). The audit covers 1,860 theorems and 824 definitions and allows only `propext`, `Classical.choice`, and `Quot.sound` as transitive axiom dependencies. See the [Lean project guide](lean/README.md) for the module map and instructions for using an existing dependency cache.

The [Left to Solve statement template](lean/left-to-solve/statements/tanglegram-bounded-by-bad-quartets.lean) has one intentional `sorry` in its proof slot. The export check compares the template with the formal model. The checked proof is `Tanglegrams.boundedByBadQuartets` in the library, which does not import the template.

## Build the paper

From a fresh copy of the repository, run the following command using Tectonic. The checked build used Tectonic `0.17.0+20260731` with its standard v33 bundle. The first build may need to download the bundle files.

```sh
cd paper
tectonic main.tex
```

The [paper build guide](paper/README.md) gives the reproducible timestamp, the command for a cached build, and the source layout.

## AI use and review status

The mathematical proof, its formalization in Lean 4, and the accompanying manuscript were developed using a multi-agent AI system.

The formal proof has been verified in Lean 4. Independent external peer review has yet to take place. Independent peer review is welcome.

## Citation

Please cite this work by its title and repository URL.

> Bounding the Tangle Crossing Number by Nonplanar Induced Quartets (2026).\
> <https://github.com/KONST3F/tanglegram-crossing-bound>

## License

- Manuscript and documentation, including the LaTeX sources and figures, are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt).
- The Lean formalization and supporting code are licensed under [Apache 2.0](LICENSES/Apache-2.0.txt).

See the [license scope and third-party notices](LICENSE.md) for the applicable files and upstream terms.
