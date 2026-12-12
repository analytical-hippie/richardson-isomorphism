# Recovering a cominuscule skew shape from its Richardson variety

**Akshat · Research draft · 12 December 2026**

[Read the paper](Buch_conjecture.pdf) · [LaTeX source](Buch_conjecture.tex) · [Buch’s Conjecture 1.5](https://arxiv.org/html/2610.18680v1)

This draft proposes a proof for nonempty connected skew shapes over an algebraically closed field. It has not been independently refereed. The full geometric theorem has not been verified in Lean.

## Statement and convention

The proposed classification says that the abstract Richardson varieties are isomorphic exactly when their box orders agree up to reversal, preserving box lengths. The draft reads lengths in the minimal embedding. This agrees with the original lengths if a connected shape contains a long box. If all of its boxes are short in the original ambient space, it treats them as long. Section 1 explains the issue using two one-box varieties in LG(2,4).

## Reading the argument

1. **Section 2** uses Buch’s Picard-group calculation to fix an intrinsic polarization. Conjugating enlarged tori identifies the fixed points and invariant curves. The weighted shortest-path metric then recovers the fixed weights and the marked root system.
2. **Sections 3–5** recover the classical diagrams. The spinor case requires recovering a binary prefix interval when a signed permutation moves its parity coordinate.
3. **Section 6** handles the two exceptional diagrams by an exhaustive calculation.
4. **Section 7** recovers equal simple-root labels from the box order, then uses the first occurrence of each label to determine both endpoint weights. Buch announced the shape-to-variety implication in the paragraph following his conjecture.

The geometric arguments in Section 2 and the parity lemma in Section 5 are particularly useful places to start a review.

## Reproduce the checks

Use Python 3.10 or newer with assertions enabled. Run these commands from the directory containing this README.

```sh
python3 checks/exceptional.py
python3 checks/crosscheck.py
python3 checks/spin.py
python3 checks/type_c_intervals.py 8
```

| Calculation | Observed result |
|---|---|
| Exceptional heaps and distance signatures, as in the appendix | E₆ gives 77 full-support intervals and 41 signatures. E₇ gives 442 intervals and 226 signatures. Every paired signature passes the reversal test. |
| Independent weight-orbit enumeration | Same exceptional counts. Graph distances agree with half squared distances. Shifted label tests pass through staircase size 16. |
| Signed maps of even extensions in D₅ and D₆ | 40,320 and 1,935,360 maps tested. Every match gives the original bounds or their simultaneous complement. |
| Type C through rank 8 | 8,788 strict pairs and 4,433 complement orbits. No signature collisions across orbits. |

Only the exceptional calculation is used as a finite case split in the proof. The other programs are diagnostics. Rebuild the PDF with two passes of `pdflatex Buch_conjecture.tex`.

## Scope

The earlier ordinary Grassmannian project treats a different theorem. Its Lean certificate does not cover this manuscript. A separate partial formalization checks several combinatorial implications and some geometric reductions. In particular, construction of the geometric data from arbitrary Richardson varieties remains outside the formal proof.

OpenAI’s ChatGPT assisted in developing and checking the arguments, preparing the manuscript, writing the finite calculations and translating parts of the proposed proof into Lean.
