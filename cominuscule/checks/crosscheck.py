"""Secondary diagnostics for the proof draft. Run with python3 crosscheck.py.
Regenerate exceptional weights by breadth-first reflection from the dominant
weight. Compare graph distances to squared distances on every full-support
interval. Also check the label rule directly in shifted coordinates.
This is separate from the exhaustive certificate in exceptional.py.
"""
from collections import Counter
def orbit(n):
    c = [[(2 if i==j else -int((max(i,j)<n-1 and abs(i-j)==1) or {i,j}=={n-1,2})) for i in range(n)] for j in range(n)]
    top=tuple(int(i==n-2) for i in range(n))
    seen={top:(0,)*n}
    queue=[top]
    for x in queue:
        for i,a in enumerate(x):
            if a==1:
                y=tuple(p-q for p,q in zip(x,c[i]))
                cnt=tuple(t+int(i==j) for j,t in enumerate(seen[x]))
                if y not in seen:
                    seen[y]=cnt;queue.append(y)
                else:assert seen[y]==cnt
    def sq(x,y):
        return sum((a-b)*(d-c) for a,b,c,d in zip(x,y,seen[x],seen[y]))
    def le(x,y):return all(a<=b for a,b in zip(seen[x],seen[y]))
    edges={x:{y for y in queue if sq(x,y)==2} for x in queue}
    num=0;cnt=Counter()
    for x in queue:
        for y in queue:
            if not all(a<b for a,b in zip(seen[x],seen[y])):continue
            V={z for z in queue if le(x,z) and le(z,y)}
            K=[]
            for u in V:
                d={u:0};q=[u]
                for v in q:
                    for w in (edges[v]&V)-d.keys():
                        d[w]=d[v]+1;q.append(w)
                for v in V:assert 2*d[v]==sq(u,v)
                K.append(tuple(sorted(d.values())))
            cnt[tuple(sorted(K))]+=1;num+=1
    assert (len(seen),num,dict(Counter(cnt.values()))) == {6:(27,77,{1:5,2:36}),7:(56,442,{1:10,2:216})}[n]
    print('Independent orbit and metric',n,len(seen),num,Counter(cnt.values()))
for n in [6,7]:orbit(n)
def check(m,spin):
    # Test the diamond rule on whole shifted staircases.
    A=[(r,c) for r in range(m) for c in range(r,m)]
    label=lambda r,c: (m-c+r if c!=r else m+(r%2 if spin else 0))
    prev={};true=set();guess=set()
    for b in A:
        k=label(*b)
        if k in prev:true.add((prev[k],b))
        prev[k]=b
        for a in A:
            if a==b or a[0]>b[0] or a[1]>b[1]:continue
            I=[(i,j) for i,j in A if a[0]<=i<=b[0] and a[1]<=j<=b[1]]
            t=(len(I)-2)//2
            if len(I)==4 or spin and len(I)==6:
                profile=sorted(sum(i<=x and j<=y for i,j in I) for x,y in I)
                if profile==list(range(1,t+1))+[t+1]*2+list(range(t+3,2*t+3)):guess.add((a,b))
            if not spin and len(I)==3 and a[0]==a[1] and b[0]==b[1]:guess.add((a,b))
    assert true==guess,(true-guess,guess-true)
for m in range(1,17):
    for s in [True,False]:check(m,s)
print("Shifted label checks OK")
