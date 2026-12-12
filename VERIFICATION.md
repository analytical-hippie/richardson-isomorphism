# Verification notes

**12 December 2026** · [Paper](paper/Richardson.pdf) · [Lean log](lean/check.log)

## Review of the mathematical argument

The following checks were made on the eight-page manuscript. They are a self-review. No independent referee assessment is claimed.

| Location | Check |
|---|---|
| Section 2 | For row `r` counted from the bottom, the two incidence tests bound the number of selected columns after `b_r` and before `a_r`. They give exactly `a_r ≤ i_r ≤ b_r`. In particular the suffix flag includes the coordinate at `a_r`. |
| Lemma 3 | Both torus images lie in the connected automorphism group. Their images in its abelian variety quotient vanish. A larger torus containing either image fixes each point of its finite fixed set, so passing to a maximal torus preserves that set. The conjugating element acts on the source. |
| Lemma 4 | The graph of the action on the family of lines is obtained by an automorphism over the torus. Flatness and connectedness keep degree one. The two fixed endpoints force the same line. This reasoning does not assume ambient linearity of the action. |
| Proposition 5 | Pulling the target action back fixes the two source endpoints. Contraction to every supported target pivot then gives at most two supported bases. A non-coordinate point has at least two. Basis exchange and the inverse map give both directions of adjacency. |
| Section 4 | The diagonal index is `t = x + h + 1`. Each nonempty run of diagonals is connected. Fixed steps give no boxes. The cited reconstruction results permit duality independently on each component. Both reflection and a half-turn reverse the prescribed order. |
| Appendix A | The defining radical identities survive specialization. The isomorphism and inverse descend together. The auxiliary prime exceeds both fixed-set sizes and differs from the characteristic. The chosen finite permutation group consists of words that lift to genuine automorphisms. |
| Appendix B | The prefix and suffix ranks agree with the two intersection conditions. Principal opens in the pivot charts give the two local regularity tests. The comparison with conventional varieties is an argument in the paper. |

The theorem numbering used for the matroid results follows the linked arXiv versions. The geometric argument uses Brion’s notes on projective automorphisms, Milne’s Theorems 8.27 and 17.10 and Hartshorne III.9.9. References are linked in the PDF.

## Reproducible checks

- The 52 Lean modules were rebuilt in a fresh output directory against the pinned mathlib checkout. The final axiom report contains only the three standard axioms listed in the README.
- The LaTeX manuscript was compiled with pdfLaTeX and checked for unresolved references and layout warnings. The typeset pages were rendered and inspected.
- The [Python test](checks/small_cases.py) enumerates every valid boundary pair for sizes 1 through 7. Its graph signature uses vertex degrees, neighbor degrees and common-neighbor counts. Equality of signatures is necessary for graph isomorphism. No claim of sufficiency in general is needed. The test checks whether a signature occurs with two inequivalent component shape lists in this finite range.

These checks do not guarantee that the prose is error-free or establish publication priority.
