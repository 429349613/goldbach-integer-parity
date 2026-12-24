"""Independent NTT with a second modulus, normal frequency order, and different blocking."""
import numpy as np,math
from hashlib import sha256
P=469762049;B=8192;L=10_000_000; H=12_000_000
N=B*2
assert pow(3,(P-1)//2,P)==P-1 and (P-1)%N==0 and P>H
def powers(root):
    arr=[1]
    for i in range(1,B):arr.append(arr[-1]*root%P)
    return np.array(arr,dtype=np.int64)
w=pow(3,(P-1)//N,P)
fwd=powers(w);rev=powers(pow(w,-1,P))
perm=np.array([int(format(i,'014b')[::-1],2) for i in range(N)])
def ntt(a,back=False):
    a=a[perm]
    for m in (1<<i for i in range(14)):
        z=a.reshape((-1,2*m));x=z[:,:m].copy()
        v=z[:,m:]*(rev if back else fwd)[::B//m]%P
        z[:,:m]=(x+v)%P;z[:,m:]=(x-v)%P
    if back:a=a*pow(N,-1,P)%P
    return a
def run():
    # Odd-only sieve, number at t = 2t+1, all odd composities indexed by odd divisors.
    bits=np.ones(H//2,dtype=np.bool_); bits[0]=False
    for d in range(3,math.isqrt(H)+1,2):
        bits[d*d//2::d]=False
    table={i:ntt(np.pad(bits[B*i:B*(i+1)].astype(np.int64),(0,B))) for i in range(L//6//B,H//3//B+1)}
    assert np.array_equal(ntt(table[min(table)],True)[:B], bits[min(table)*B:(min(table)+1)*B])
    counts=np.zeros(H//2+N,dtype=np.int64)
    for u in range(L//2//B-2,H//2//B+1):
        y=np.zeros(N,dtype=np.int64)
        for i in range((u+2)//3,(u//2)+1):
            j=u-i
            if i not in table or j not in table or (2*j+2)*B-1>=2*(2*i*B+1):continue
            y+=(1+(i!=j))*(table[i]*table[j]%P)
        counts[u*B+1:u*B+1+N]+=ntt(y%P,True)
    counts=counts[L//2:H//2+1]
    print(len(counts),'lower',counts.min(), 'hash',sha256(counts.astype('<u4').tobytes()).hexdigest())
    best=H;where=[];done=0
    for i in np.argsort(counts):
        if counts[i]>best: break
        n=L+2*int(i)
        k=(n//3+1)//2
        while 3*(2*k+1)<=n:k+=1
        z=bits[k:n//2-k]
        exact=int(np.count_nonzero(z&z[::-1]));done+=1
        assert exact>=counts[i]
        if exact<best:best=exact;where=[n]
        elif exact==best:where.append(n)
    print('checked',done,'min',best,'where',where)
    assert best==18166 and where==[10004804]
if __name__=='__main__':run()
