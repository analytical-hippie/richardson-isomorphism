"""Finite checks on the indexing, connected pieces and graph reconstruction.

Run with Python 3.10+ from the repository root. No external packages.
Coordinates and positions are one-based except for lower-left box corners.
"""
from collections import Counter
from itertools import combinations


def components(cells):
    pending = set(cells)
    result = []
    while pending:
        stack = [pending.pop()]
        piece = set(stack)
        while stack:
            x, y = stack.pop()
            for z in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
                if z in pending:
                    stack.append(z)
                    piece.add(z)
                    pending.remove(z)
        result.append(piece)
    return result


def shape_key(piece):
    # Identity, half-turn, diagonal reflection and their composition.
    keys = []
    for sign in (1, -1):
        for swap in (False, True):
            pts = [(sign*y, sign*x) if swap else (sign*x, sign*y) for x, y in piece]
            a, b = min(x for x, _ in pts), min(y for _, y in pts)
            keys.append(tuple(sorted((x-a, y-b) for x, y in pts)))
    return min(keys)


def graph_key(bases):
    # These invariants are necessary for isomorphism. We never assume sufficiency.
    masks = [sum(1 << j for j in I) for I in bases]
    adj = [{j for j, v in enumerate(masks) if (u ^ v).bit_count() == 2}
           for u in masks]
    return tuple(sorted((len(a), tuple(sorted((len(adj[j]), len(a & adj[j]))
                                              for j in a))) for a in adj))


def check(limit=7):
    signatures = {}
    count = 0
    for n in range(1, limit+1):
        for m in range(n+1):
            subsets = list(combinations(range(1, n+1), m))
            heights = {I: tuple(sum(i <= t for i in I) for t in range(n+1))
                       for I in subsets}
            for A in subsets:
                for B in subsets:
                    if any(a > b for a, b in zip(A, B)):
                        continue
                    count += 1
                    H, L = heights[A], heights[B]
                    bases = [I for I in subsets if all(a <= i <= b
                             for a, i, b in zip(A, I, B))]
                    assert bases == [I for I in subsets if all(l <= u <= h
                                     for l, u, h in zip(L, heights[I], H))]
                    rows = {(x, r-1) for r, (a, b) in enumerate(zip(A, B), 1)
                            for x in range(a-r, b-r)}
                    diag = {(t-1-h, h) for t in range(n+1) for h in range(L[t], H[t])}
                    assert rows == diag
                    cuts = [t for t in range(n+1) if L[t] == H[t]]
                    pieces = [{(x, y) for x, y in rows if a < x+y+1 < b}
                              for a, b in zip(cuts, cuts[1:]) if b-a > 1]
                    assert set(map(frozenset, pieces)) == set(map(frozenset, components(rows)))
                    key = graph_key(bases)
                    shape = tuple(sorted(map(shape_key, pieces)))
                    signatures.setdefault(key, set()).add(shape)
                    if (A, B) == ((1, 4, 5), (2, 6, 7)):
                        assert len(bases) == 12 and sorted(map(len, pieces)) == [1, 4]
                        assert Counter(d for d, _ in key) == {5: 12}
    clashes = sum(len(shapes) > 1 for shapes in signatures.values())
    print(f"Verified {count} corridors with 1 <= n <= {limit}.")
    print(f"{len(signatures)} graph signatures, {clashes} with multiple shape classes.")
    assert clashes == 0, "Graph invariants inconclusive. Investigate these cases separately."


if __name__ == '__main__':
    check()
