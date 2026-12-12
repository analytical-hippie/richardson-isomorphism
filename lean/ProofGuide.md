# From a basis graph to a skew diagram

This guide follows the Lean proof of **Richardson.from_graph**. Positions are numbered from zero. A length-$n$ word is recorded by its prefix heights $x(t)$. Its bit at position $i$ is $x(i+1)-x(i)$. Every word starts at zero, ends at $k$, and satisfies $L(t)\le x(t)\le H(t)$ for two fixed binary paths $L,H$.

## 1. What an edge measures

Two words are adjacent if one selected position is replaced by another. Write $d(x,y)=k-|x\cap y|$. Each exchange changes this number by at most one. If $x$ rises above $y$ somewhere, freeze every position where their bits agree. Their pointwise minimum is still a path with these frozen bits. A descent of $x$ toward the minimum moves a one to a later zero between unfrozen positions, reducing $d(x,y)$ by one. If only $y$ rises above $x$, move $y$ instead. Induction shows that every graph isomorphism preserves $d$.

For $y=x-a+b$, cancellation gives

$$
d(y,z)-d(x,z)=\mathbf 1_z(a)-\mathbf 1_z(b).
$$

This recovers all such bit differences from graph data. See **Metric.lean**.

## 2. Recover the columns

Cut at all vertices where $L=H$. A piece is an interval between consecutive meetings of length at least two. The omitted steps have a fixed bit. An exchange cannot cross a meeting, since the two exchanged paths differ in height by one at every intervening cut.

Conversely, let $a<b$ be in one piece. Use the path

$$
u(t)=\begin{cases}
\min(H(t),H(a+1)-1) & t\le a,\\
H(t) & a<t\le b,\\
\max(L(t),H(b)) & t>b.
\end{cases}
$$

It selects $a$, omits $b$ and can be lowered by one on $a<t\le b$. This realizes the exchange. The construction works because the paths have a strict gap throughout the intervening cuts. See **Exchanges.lean**.

Fix one position $a$ in a piece. For each $b\ne a$ choose an edge exchanging $a$ for $b$ and inspect its image. The oriented images of any two chosen edges have the same initial position or the same final position. To see this, evaluate the distance identity for the second exchange at both ends of the first. Its value drops by at least one, so its initial bit has fallen or its final bit has risen. Only the two exchanged positions can change.

If two image edges have different initial positions, they share a final position, and every other image edge must share it too. Otherwise all initial positions agree. This gives a consistent sign on the piece. After possibly complementing the target bits, the differences agree. The common additive offset must be zero since every word on a nontrivial piece contains both a one and a zero.

Apply the argument in both directions. A pair of exchanged bits forces the matched piece to return to itself. Each position within a piece is distinguished from every other by some word. The round trip on positions either preserves every bit or complements every bit, so its square is the identity. This gives a bijection even for two-position pieces. Every local word extends to a global word by following $L$ elsewhere. Thus each whole local family is recovered up to relabelling and a possible complement. See **Columns.lean** and **WordProjection.lean**.

## 3. Why relabelling leaves only a possible half-turn

Consider a single piece, translated to start at zero. Let $\pi$ be a permutation carrying its family of words to another connected family. For an upper corner $t$ the upper word has bits $0,1$ at $t-1,t$. Call a word tight if its height at $t$ equals $H(t)$.

In the prefix and suffix separately the upper word starts with a one and ends with a zero. Moving any one to a later zero within either block preserves tightness. Consequently every position assumes both values among tight words. These moves also connect all positions in each block by exchanges. Each zero can be paired with the initial one and each one with the last zero.

Choose neighbouring target positions $j,k$ with $j$ coming from the prefix and $k$ from the suffix, in either order. Such a pair exists because both sets are nonempty. Let $m=\max(j,k)$ be the cut between them.

**Claim.** All images of tight words meet the same target boundary at $m$. If $j<k$ they meet the upper boundary, otherwise the lower one.

Choose three images of tight words $u,v,w$. Arrange $u_j=0$ and $v_k=1$ in bit notation. If the claim fails, take $w$ with slack in the required direction. Add their height paths and transfer one aggregate unit from position $k$ to $j$,

$$
A(i)=u(i)+v(i)+w(i)+[j<i]-[k<i].
$$

The aggregate bits lie between zero and three. Only height $m$ changes, and the slack guarantees that $A$ lies between three times the two target bounds. The three paths

$$
A_r(i)=\left\lfloor\frac{A(i)+r}{3}\right\rfloor,\qquad r=0,1,2,
$$

are allowed, and their sum is $A$. Pull their words back through $\pi$. The sum of their heights at the original prefix cut is now $3H(t)+1$, a contradiction. This proves the claim. The rounding is entirely over integers. See **Rounding.lean** and **Corners.lean**.

An exchange between two positions within a source block cannot cross $m$ in the target, since that would change the locked height. Connectivity within the two blocks forces the source prefix to become an initial or a final segment. Its size is $t$. The relative order of the images of the first and last positions decides which orientation occurs, simultaneously for every corner. Complementing all bits applies the same reasoning to lower corners.

The corner inequalities, endpoints and binary-step conditions determine the entire word family. For instance, on a flat part of the upper boundary it suffices to check the right endpoint, and on a rising part it suffices to check the left endpoint. Hence, after possibly reversing the target words, the families agree in the original order. The least and greatest paths are the boundaries themselves. This proves equality of the bounds or a half-turn. See **Prefix.lean**, **Separation.lean** and **Rigidity.lean**.

## 4. Return to boxes

At cut $t$ take the cells with $L(t)\le h<H(t)$ and lower-left corner $(t-1-h,h)$. A box can be joined to one in the previous nonempty slice by a grid edge, until reaching the unique first box of the piece. No edge can cross a meeting of the paths. Translation between a local piece and the full diagram preserves the induced order.

Complementing bits acts on cells by $(t,h)\mapsto(t,t-1-h)$. The half-turn acts by $(t,h)\mapsto(n-t,k-1-h)$. Each reverses right/down order. Their composition preserves order. The independent choices on pieces give exactly the required semi-isomorphism. See **Diagram.lean**, **Components.lean** and **Reduction.lean**.

## Context and scope

- [Tarigradschi and Xu, The isomorphism problem for Grassmannian Schubert varieties](https://arxiv.org/abs/2205.12814), Section 4. Their conjecture asks for the implication starting from an abstract isomorphism of varieties.
- [Pineda-Villavicencio and Schröter, Reconstructibility of matroid polytopes](https://arxiv.org/abs/2010.10227). The general result characterizes the ambiguity of reconstruction from a basis graph.
- [Bonin and de Mier, Lattice path matroids, structural properties](https://arxiv.org/abs/math/0403337), Theorem 5.6. The connected bounding paths are determined up to a half-turn.

The Lean development proves the needed combinatorial statements directly for path corridors. No assertion of novelty is made for these statements or for the proof techniques. The new geometric proof ends in ComplexConjecture.lean. See the [project overview](../README.md) for its scope.

