"""Independent normal-play checks. No formula is used to locate the cycle."""
import json
from pathlib import Path
from collections import Counter
from old61 import checkgames

here = Path(__file__).resolve().parent


def detect(moves, sg):
    # M consecutive values determine the rest. Once the terminal M-block
    # has a previous occurrence, the nearest occurrence gives the least
    # eventual period (the state is on a deterministic directed cycle).
    M = max(moves)
    out = bytearray()
    goal = 2*M
    options = sorted(moves)
    while True:
        for n in range(len(out), goal):
            if sg:
                values = {out[n-v] for v in options if v <= n}
                x = 0
                while x in values:
                    x += 1
            else:
                x = int(not any(out[n-v] for v in options if v <= n))
            out.append(x)
        # Allow overlapping states, exclude only the terminal occurrence.
        t = out.rfind(out[-M:], 0, len(out)-1)
        if t >= 0:
            p = len(out)-M-t
            q = next((i+1 for i in range(t-1, -1, -1) if out[i] != out[i+p]), 0)
            assert out[q:len(out)-p] == out[q+p:]
            return q,p,out
        goal *= 2


def at(rec, i):
    q,p,out = rec
    return out[i if i < q else q+(i-q)%p]


def lift(V):
    return {2,3,5,8,10} | {13*t-4 for t in V}


def test_pair(k):
    a,b,c = 2*k-1,4*k-1,4*k+1
    T = {a,b,c}
    V = T | {4*k}
    X,Y = lift(T),lift(V)
    assert len(X)==8 and Y-X=={52*k-4} and X<Y and max(X)==max(Y)==52*k+9
    A,B = detect(T,False),detect(V,False)
    G,H = detect(X,True),detect(Y,True)
    assert A[:2]==(6*k*k-8*k+3,2) and B[:2]==(c,6*k-2)
    assert G[:2]==(13*(6*k*k-2*k+3)-4,26) and H[:2]==(13*(10*k+1)-30,13*(6*k-2))
    src_first = next(n for n in range(len(A[2])) if at(A,n)!=at(B,n))
    first = next(n for n in range(len(G[2])) if at(G,n)!=at(H,n))
    assert src_first==8*k-2 and first==130*k-33 and (at(G,first),at(H,first))==(4,5)
    for P,S in [(A,G),(B,H)]:
        q,p,_ = P
        N,d,w = S
        assert at(P,q-1)!=at(P,q-1+p)
        assert max(w)==6 and all((x==0)==(n%13 in (0,1,7)) for n,x in enumerate(w))
        assert (N-1)%13==8 and at(S,N-1)==6
        assert all(at(S,N-1+j*d)==4 for j in (1,2,3,11,1000))
    for r in (a+2*c-2,a+2*c-1):
        assert at(B,r-a-b)==0 and r-a-b>=c
        assert all(at(H,13*r+s)==at(H,13*r+s+H[1]) for s in range(13))
    return dict(k=k,add=52*k-4,maximum=52*k+9,source8=A[:2],source9=B[:2],
                game8=G[:2],game9=H[:2],first_source=src_first,first_encoded=first,
                sampled=[len(r[2]) for r in (A,B,G,H)])


def test_window(T):
    m,M = min(T),max(T)
    src = detect(T,False)
    q,p,_ = src
    N,d,w = detect(lift(T),True)
    def blue(i):
        return i>=m and at(src,i-m)
    def mark(i):
        return not blue(i) and any(v<=i and not blue(i-v) for v in T)
    L = max([0] + [13*i+13 for i in range(m+q) if blue(i)!=blue(i+p)]
            + [13*i+9 for i in range(m+q+M) if mark(i)!=mark(i+p)])
    assert (L,13*p)==(N,d)
    tags = ['tested']
    if 2*m not in T:
        tags.append('no_double')
    if q:
        tags.append('positive')
        assert 13*(m+q)<=N<=13*(m+q+M)-4
        tags.append('lower' if N==13*(m+q) else 'upper' if N==13*(m+q+M)-4 else 'inside')
        if all((M-t)%p==0 for t in T) and m<M:
            assert N==13*(m+q+M)-4
            tags.append('aligned')
    else:
        tags.append('pure_source')
    return tags


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    records = checkgames()
    assert records==json.loads((here/'baseline.json').read_text(encoding='utf-8-sig'))
    print('PASS original checkgames and archived baseline',len(records),flush=True)
    pairs=[test_pair(k) for k in list(range(4,65))+[65,79,99,128]]
    for r,row in zip(pairs,records):
        assert r['k']==row['k'] and list(reversed(r['game8']))==row['before']
        assert list(reversed(r['game9']))==row['after']
    print('PASS independent pairs',len(pairs),pairs[0],pairs[-1],flush=True)
    stats=Counter()
    for mask in range(1,2**11):
        stats.update(test_window({i+1 for i in range(11) if mask>>i & 1}))
    print('PASS general window',dict(stats),flush=True)
    print(json.dumps(dict(order='[start, period]',pairs=pairs,window=stats),indent=2))
