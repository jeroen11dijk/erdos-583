# Independent check: does K_m (k = C(m,2) edges) have a Walecki labelling? Brute force over label sets.
import itertools, sys
def cls(a,b,k):
    if a<0: return b%k
    if b<0: return a%k
    return ((a+b)%(2*k))//2
for m in range(2,8):
    k=m*(m-1)//2
    labs=[-1]+list(range(2*k))
    found=None; count=0
    # translation symmetry: shifting finite labels by 1 shifts classes, so assume 0 or -1 (inf) is used
    for S in itertools.combinations(labs,m):
        if S[0] not in (-1,0): break
        if -1 in S and 0 not in S: pass
        cs={cls(a,b,k) for a,b in itertools.combinations(S,2)}
        if len(cs)==k:
            count+=1
            if found is None: found=S
    print(f"K{m} k={k}: labellings(with 0 or inf used)={count} example={found}", flush=True)
