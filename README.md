# Abstract isomorphisms of Grassmannian Richardson varieties

**Akshat** · Preprint · 12 December 2026

[Read the paper](paper/Richardson.pdf) · [LaTeX source](paper/Richardson.tex) · [Main Lean theorem](lean/ComplexConjecture.lean) · [Expanded statement](lean/Audit.lean) · [Build log](lean/check.log)

## The question

Can the abstract variety determine the box order of its skew diagram? The paper gives a proof of [Conjecture 15 of Țarigradschi and Xu](https://arxiv.org/abs/2205.12814) for nonempty closed Richardson varieties in ordinary complex Grassmannians.

If two such varieties are isomorphic, their box posets admit a matching of connected components. Each matched pair is order-isomorphic or order-anti-isomorphic. The choice may vary across components. The two ambient Grassmannians may have different ranks and dimensions. The reverse implication is Proposition 14 of the same paper.

## How the argument works

1. Adjust the isomorphism to match the finite sets of coordinate planes. The paper uses conjugacy of maximal tori in a connected affine algebraic group. It does not require the coordinate tori themselves to be maximal.
2. Recover single exchanges of indices by studying the projective line joining two coordinate planes and the torus action fixing its endpoints.
3. Recover the skew box posets from the unlabelled basis exchange graph. The paper invokes the reconstruction theorems of [Pineda-Villavicencio and Schröter](https://arxiv.org/abs/2010.10227) and [Bonin and de Mier](https://arxiv.org/abs/math/0403337).

Appendix A gives a second proof of the alignment step using specialization and finite Sylow subgroups. Appendix B compares the definitions and proof routes.

## What Lean verifies

The [final declaration](lean/ComplexConjecture.lean) is `Richardson.Rows.complex_conjecture15 : Richardson.Rows.FlagConjecture15 ℂ`. The [audit module](lean/Audit.lean) spells out the chart regularity hypotheses and componentwise conclusion, constructs the identity isomorphism and checks a positive-dimensional example.

The formalization uses complex row spaces, opposite rank inequalities and regular maps expressed locally in affine pivot charts. It takes an ultraproduct route to positive characteristic, aligns the coordinate planes using finite groups, proves the needed exchange-line rigidity in charts, and reconstructs the box orders directly. The geometric comparison with classical varieties is explained in Appendix B. Lean does not check the paper line by line or compare this model to a separate formalization of schemes.

| Topic | Entry points |
|---|---|
| Subspaces, frames and rank loci | [RowSpace](lean/RowSpace.lean), [Rank](lean/Rank.lean), [Flags](lean/Flags.lean) |
| Regularity and isomorphisms | [RegularMaps](lean/RegularMaps.lean), [Atlas](lean/Atlas.lean), [Classical](lean/Classical.lean) |
| Complex transfer | [ComplexLimit](lean/ComplexLimit.lean), [TraceChart](lean/TraceChart.lean), [ComplexConjecture](lean/ComplexConjecture.lean) |
| Fixed points and Sylow conjugacy | [FiniteAlignment](lean/FiniteAlignment.lean), [AxisMatching](lean/AxisMatching.lean), [LocallyFinite](lean/LocallyFinite.lean) |
| Rigidity and adjacency | [TwoEnds](lean/TwoEnds.lean), [LineSupport](lean/LineSupport.lean), [MarkedEdges](lean/MarkedEdges.lean) |
| Reconstruction | [Proof guide](lean/ProofGuide.md), [Diagram](lean/Diagram.lean), [Reduction](lean/Reduction.lean) |

Some earlier modules prove conditional reductions for other proof strategies. The final complex theorem has no torus-conjugacy hypothesis.

## Reproduce the checks

With [elan](https://github.com/leanprover/elan), Git and Bash installed, start in the repository root. The first run downloads the pinned dependencies and compiled mathlib cache.

```bash
cd lean
lean --version
lake exe cache get
bash check.sh
```

The toolchain is Lean 4.19.0. The mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. To use an existing checkout of that revision with its dependencies and cache ready, run `MATHLIB_DIR=/absolute/path/to/mathlib4 bash check.sh` from the same directory. This second route produced the included log.

The script compiles all 52 local modules in a fresh temporary directory, treats warnings as errors and prints axiom reports. Expect `Checked 52 modules.` at the end. The complex theorem reports only `propext`, `Classical.choice` and `Quot.sound`. For persistent editor build products, run `lake build` in `lean/`.

### Compile the paper

With a current TeX Live installation including Latin Modern, TikZ, microtype, fancyhdr and the AMS packages, run from the repository root

```bash
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error Richardson.tex
```

### Check the small examples

Run `python3 checks/small_cases.py` from the repository root with Python 3.10 or newer and assertions enabled. This tests the subset and path descriptions, the diagram and its components, and compares graph invariants with the component shapes. For all 2,054 corridors with ambient size from 1 through 7, it finds 81 graph signatures and no signature shared by different shape classes. This finite test is a diagnostic only.

## Review status and acknowledgement

This is a research preprint for independent review. The [verification notes](VERIFICATION.md) record the scope of the checks. OpenAI’s ChatGPT assisted with mathematical development and checking, the LaTeX write-up, and conversion of the arguments into Lean 4.
