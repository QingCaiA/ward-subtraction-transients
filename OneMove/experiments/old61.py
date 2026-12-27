def checkgames():
    rows=[]
    for k in range(4,65):
        pair=[]
        for plus in [False,True]:
            a=2*k-1;b=4*k-1;c=4*k+1
            moves=sorted({2,3,5,8,10}|{13*i-4 for i in ([a,b,c]+([4*k] if plus else []))})
            M=moves[-1]
            period=(6*k-2)*13 if plus else 26
            q=c if plus else 6*k*k-8*k+3
            upper=13*(a+q+c)
            g=bytearray()
            for n in range(upper+M+period):
                mask=0
                for t in moves:
                    if t>n:break
                    mask|=1<<g[n-t]
                v=((mask+1)&~mask).bit_length()-1
                assert 0<=v<=6 and ((v==0)==(n%13 in (0,1,7)))
                g.append(v)
            # 比较足够长的相同状态。确定性递推保证此后重复。
            assert g[upper:upper+M]==g[upper+period:upper+period+M]
            assert all(g[upper:upper+period]!=g[upper+i:upper+i+period] for i in range(1,period) if period%i==0)
            onset=next((i+1 for i in range(upper-1,-1,-1) if g[i]!=g[i+period]),0)
            assert onset==(13*(10*k+1)-30 if plus else 13*(6*k*k-2*k+3)-4)
            pair.append([period,onset])
        rows.append(dict(k=k,added=52*k-4,before=pair[0],after=pair[1]))
    return rows
