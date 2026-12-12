"""Finite test for a proposed type C reconstruction lemma. Python 3.10+.

Run python3 type_c_intervals.py 8
See Buch, arXiv:2610.18680, Conjecture 1.5, and Chen, Sanchez, Veliz
and Ying, arXiv:2311.15441, sections 2 and 4. Reverse the coordinate
order to replace suffix counts by prefix counts. Bit 0 is read first.

We test ONLY intervals with strict gap at every nonempty prefix.
Vertices are the feasible words. Join pairs at Hamming distance 1 or 2
with that distance as edge weight. Test whether this weighted graph
recovers the bounds up to simultaneous complementation and exchange.
This does not prove invariance under abstract variety isomorphisms.
"""
from itertools import combinations
from math import comb
import sys


def counts(x, n):
    return tuple((x & ((1 << i) - 1)).bit_count() for i in range(1, n + 1))


def signature(vertices, flips):
    """Exact invariant. A collision would warrant graph isomorphism testing."""
    edges = {x: [(w, x ^ mask) for w, mask in flips if x ^ mask in vertices]
             for x in vertices}
    colors = {x: (sum(w == 1 for w, _ in e), len(e)) for x, e in edges.items()}
    # The dependencies of each vertex color are local to the weighted graph.
    # Intern repeated neighborhood types to save memory without dropping data.
    return tuple(sorted(intern((colors[x], tuple(sorted((w, colors[y])
                                                        for w, y in e))))
                        for x, e in edges.items()))


types = {}


def intern(t):
    return types.setdefault(t, len(types))


def check(limit):
    seen = {}
    total = large = collisions = 0
    print("rank   strict pairs   complement orbits   pairs above 15 boxes")
    for n in range(1, limit + 1):
        all_bits = (1 << n) - 1
        steps = [1 << i for i in range(n)]
        flips = [(1, s) for s in steps] + [(2, s | t) for s, t in combinations(steps, 2)]
        heights = [counts(x, n) for x in range(1 << n)]
        above = [{x for x, h in enumerate(heights) if all(u <= v for u, v in zip(lo, h))}
                 for lo in heights]
        below = [{x for x, h in enumerate(heights) if all(u <= v for u, v in zip(h, hi))}
                 for hi in heights]
        pairs = orbits = big = 0
        for a, lo in enumerate(heights):
            for b, hi in enumerate(heights):
                if not all(u < v for u, v in zip(lo, hi)):
                    continue
                pairs += 1
                big += sum(hi) - sum(lo) > 15
                # Complement is a weight-preserving bijection of the two graphs.
                if (a, b) > (all_bits ^ b, all_bits ^ a):
                    continue
                orbits += 1
                vertices = above[a] & below[b]
                key = signature(vertices, flips)
                record = (n, lo, hi)
                if key in seen:
                    print("Check this pair by exact isomorphism:", seen[key], record)
                    collisions += 1
                else:
                    seen[key] = record
        assert pairs == comb(2*n - 1, n - 1)
        print(f"{n:4} {pairs:14} {orbits:19} {big:22}")
        total += pairs
        large += big
    print(f"{total} strict pairs, {large} above 15 boxes, "
          f"{len(seen)} distinct signatures, {collisions} collisions.")


if __name__ == "__main__":
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
