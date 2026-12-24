from math import log

def integ(f, a, b, n=10000):
    h=(b-a)/n
    return h*(f(a)+f(b)+sum((4 if j%2 else 2)*f(a+j*h) for j in range(1,n)))/3

for theta in [.25,.26,.28,.30]:
    T=integ(lambda a:log((1-2*a)/a)/(a*(1-a)),theta,1/3)
    Q=integ(lambda a:log((1-2*a)/(a*(2-3*a)))/(a*(1-a)),theta,1/3)
    C=(1+T)**2
    A=(1+T)*(T+Q)
    K=(T+Q)**2
    Qj=(1+T)*Q
    base=C-2*A+.75*K
    strong=base+max(0,2*Qj-K/2)
    print(f'theta={theta:.2f} T={T:.12f} Q3={Q:.12f} C={C:.12f} A={A:.12f} K={K:.12f} Q={Qj:.12f} L0={base:.12f} Lopt={strong:.12f}')
