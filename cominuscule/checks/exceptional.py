"""Exact checks for the E6 and E7 cominuscule heaps. Run with python3."""
from collections import Counter, defaultdict

def check(n):
    # Chain 0,...,n-2 with extra node n-1 at 2. Mark the long-arm end n-2.
    adj = {frozenset((i,i+1)) for i in range(n-2)} | {frozenset((2,n-1))}
    C = [[2 if i == j else -int({i,j} in adj) for i in range(n)] for j in range(n)]
    weight = [int(i == n-2) for i in range(n)]
    word = []
    while 1 in weight:
        i = weight.index(1)
        word.append(i)
        weight = [x-y for x,y in zip(weight,C[i])]
    N = len(word)
    assert N == {6:16,7:27}[n]
    down = []
    for i,a in enumerate(word):
        d = {i}
        for j in range(i):
            if C[a][word[j]]:
                d |= down[j]
        down.append(d)
    # Consecutive occurrences of a simple label.
    pairs = set()
    last = {}
    for j,a in enumerate(word):
        if a in last:
            pairs.add((last[a],j))
        last[a] = j
    diamonds = set()
    for j in range(N):
        for i in down[j]-{j}:
            interval = {k for k in down[j] if i in down[k]}
            profile = sorted(len(down[k]&interval) for k in interval)
            t = (len(interval)-2)//2
            if t>=1 and profile == list(range(1,t+1))+[t+1]*2+list(range(t+3,2*t+3)):
                diamonds.add((i,j))
    assert pairs == diamonds
    ideals = [set()]
    for i in range(N):
        ideals += [I|{i} for I in ideals if down[i]-{i} <= I]
    assert len(ideals)=={6:27,7:56}[n]
    counts = [Counter(word[i] for i in I) for I in ideals]
    def distance(x,y):
        delta = [x[i]-y[i] for i in range(n)]
        return sum(C[i][j]*delta[i]*delta[j] for i in range(n) for j in range(n))
    D = [[distance(x,y) for y in counts] for x in counts]
    groups = defaultdict(list)
    for I in ideals:
        for J in ideals:
            if not I<=J or len({word[i] for i in J-I})<n:
                continue
            V = [i for i,K in enumerate(ideals) if I<=K<=J]
            key = tuple(sorted(tuple(sorted(D[i][j] for j in V)) for i in V))
            groups[key].append((I,J))
    print("E",n,"intervals",sum(map(len,groups.values())),
          "keys",len(groups),Counter(map(len,groups.values())))
    # Reverse each label chain. E6 exchanges its two arms of length two.
    rho = [4,3,2,1,0,5] if n == 6 else list(range(7))
    chains = [[i for i,c in enumerate(word) if c==a] for a in range(n)]
    rev = {i:j for a in range(n) for i,j in zip(chains[a],reversed(chains[rho[a]]))}
    assert len(rev)==N and all(rev[rev[i]]==i for i in range(N))
    assert all((i in down[j]) == (rev[j] in down[rev[i]]) for i in range(N) for j in range(N))
    def dual(I):
        return set(range(N))-{rev[i] for i in I}
    for g in groups.values():
        i,j=g[0]
        assert all((a,b) in [(i,j),(dual(j),dual(i))] for a,b in g)
    print("All checks passed.")
for n in [6,7]:
    check(n)
