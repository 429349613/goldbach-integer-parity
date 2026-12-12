"""Directed rational bounds for the least-prime-factor square and tail deficits."""
from fractions import Fraction as Q

from central_sixth_certificate import SCALE, buchstab_grid, ceil_div, log_bounds
from prime_row_chen_certificate import linear_sieve_grids


def removable_cap(j,mesh,H_lo,G_hi):
    s_right=ceil_div(mesh*(mesh-j),2*j)
    u_left=mesh*(mesh-j-1)//(j+1)
    return max(0,ceil_div(mesh*(2*int(G_hi[s_right])-int(H_lo[u_left])),mesh-j-1))


def certify(mesh=200000):
    assert mesh % 1000 == 0
    H_lo,H_hi=buchstab_grid(mesh,10*mesh)
    g_lo,_,_,G_hi=linear_sieve_grids(mesh,6*mesh)
    # Lower bound for the deficit at alpha=1/10 using total level 11/20.
    anchor=1+Q(20*int(g_lo[11*mesh//2]),11*SCALE)-Q(int(H_hi[10*mesh]),SCALE)
    loss=small_energy=dual=0
    certs={}
    ell=Q(18,25)
    start=mesh//8
    for j in range(mesh//10,3*mesh//20):
        # t in [j/m,(j+1)/m]. cap(t)=(2G((1-t)/(2t))-H((1-t)/t))/(1-t).
        cap=removable_cap(j,mesh,H_lo,G_hi)
        loss+=ceil_div(cap,j)
        if j>=start:
            small_energy+=ceil_div(cap*cap,SCALE*j)
            margin=max(0,int(ell*SCALE)-cap)
            dual+=margin*margin//(SCALE*(j+1))
        if j+1 in (start,13*mesh//100,14*mesh//100,3*mesh//20):
            h=Q(j+1,mesh)
            lower=anchor-Q(loss,SCALE)
            _,log_hi=log_bounds(1/(2*h))
            certs[h]=(lower,lower**2/log_hi,Q(small_energy,SCALE))
    c0=certs[Q(1,8)][0]
    lower_E=2*ell*c0-ell**2*log_bounds(Q(4))[1]+Q(dual,SCALE)
    for h,v in certs.items():
        print(f't={h}: signed tail >= {float(v[0]):.9f}; E+ tail >= {float(v[1]):.9f}; E+ starting at 1/8 <= {float(v[2]):.9f}')
    print(f'dual square >= {float(lower_E):.9f}')
    assert c0 > Q(9679,10000)
    assert certs[Q(14,100)][0]>Q(9168,10000)
    assert certs[Q(14,100)][1]>Q(66,100)
    assert certs[Q(14,100)][2]<Q(243,10000)
    assert certs[Q(3,20)][0]>Q(8613,10000)
    assert certs[Q(3,20)][2]<Q(695,10000)
    assert lower_E>Q(6845,10000)
    # If the balanced semiprime band has at most the doubled model mass, then
    # the remaining signed deficit is forced strictly below the cubic threshold.
    ln2=log_bounds(Q(2))[1]
    middle=certs[Q(14,100)][0]-ln2
    assert middle>Q(2236,10000)
    assert middle**2/log_bounds(Q(50,21))[1]>Q(575,10000)
    balanced_cap=(Q(343915,100000)-1)*log_bounds(Q(51,49))[1]
    interior=certs[Q(7,50)][0]-balanced_cap
    assert interior>Q(8192,10000)
    assert interior**2/log_bounds(Q(7,2))[1]>Q(5357,10000)
    assert certs[Q(7,50)][0] > Q(72,100)*log_bounds(Q(25,7))[1]
    assert interior > Q(65,100)*log_bounds(Q(7,2))[1]
    print(f't in (.14,.49]: signed >= {float(interior):.9f}, E+ >= {float(interior**2/log_bounds(Q(7,2))[1]):.9f}')
    return certs,lower_E


if __name__=='__main__':
    certify()
