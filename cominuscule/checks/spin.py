"""Exhaust signed coordinate maps of full-support spin families in D5, D6.
The source and target use the same bit order. The final bit is parity.
"""
from itertools import permutations
from math import factorial

def heights(x, m):
    return tuple((x & ((1 << j)-1)).bit_count() for j in range(1,m+1))

def check(m):
    n = m+1
    H = [heights(x,m) for x in range(1 << m)]
    extended = [x | ((x.bit_count() % 2) << m) for x in range(1 << m)]
    families = {}
    for a,L in enumerate(H):
        for b,U in enumerate(H):
            if U[-1]-L[-1]<2 or any(i>=j for i,j in zip(L,U)):
                continue
            words = frozenset(extended[x] for x,h in enumerate(H)
                              if all(i<=j<=k for i,j,k in zip(L,h,U)))
            assert words not in families
            families[words] = (a,b)
    moved = matches = maps = 0
    mask = (1 << m)-1
    for perm in permutations(range(n)):
        table = {x: sum(((x >> i) & 1) << j for j,i in enumerate(perm))
                 for x in extended}
        for words,(a,b) in families.items():
            rotated = [table[x] for x in words]
            # A match between two nonempty even families flips an even number of bits.
            for shift in extended:
                maps += 1
                target = families.get(frozenset(y ^ shift for y in rotated))
                if target is None:
                    continue
                matches += 1
                moved += int(perm[-1] != m)
                assert target in [(a,b),(mask^b,mask^a)], (n,a,b,perm,shift,target)
    assert maps == len(families) * factorial(n) * (1 << m)
    print(f"D{n}: {len(families)} families, {maps} maps tested, "
          f"{matches} matches, {moved} moving parity")
if __name__ == "__main__":
    check(4)
    check(5)
