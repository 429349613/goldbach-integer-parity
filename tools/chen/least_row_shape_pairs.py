"""Positive-factor-count layers and the separated-pair sufficient condition."""
from array import array
from fractions import Fraction as Q

from central_sixth_certificate import SCALE, buchstab_grid, ceil_div, log_bounds
from least_row_concentration import removable_cap
from prime_row_chen_certificate import linear_sieve_grids


def layers(mesh, cutoffs):
    end=ceil_div(mesh, min(cutoffs))
    end=int(end)
    lo=array('Q',[0])*mesh + array('Q',[SCALE])*(end-mesh+1)
    hi=array('Q',lo)
    result={a:[] for a in cutoffs}
    for k in range(1,8):
        for a in cutoffs:
            index=mesh/a
            result[a].append((Q(lo[int(index)],SCALE),Q(hi[ceil_div(index,1)],SCALE)))
        if k==7:
            break
        first=(k+1)*mesh
        old_lo,old_hi=lo,hi
        lo=array('Q',[0])*min(first+1,end+1)
        hi=array('Q',lo)
        for j in range(first,end):
            i=j-mesh
            lo.append(lo[-1]+old_lo[i]//(i+1))
            hi.append(hi[-1]+ceil_div(old_hi[i+1],i))
    return result


def run(mesh=200000):
    a=Q(177,1000); b=Q(33,100); gamma=Q(49,100); old=Q(14,100)
    cube,fifth=Q(1,3),Q(1,5)
    V=layers(mesh,[a,b,gamma,old,cube,fifth]); hl,hh=buchstab_grid(mesh,10*mesh)
    gl,_,_,Gu=linear_sieve_grids(mesh,6*mesh)
    anchor=1+Q(20*gl[11*mesh//2],11*SCALE)-Q(hh[10*mesh],SCALE)
    loss=sum(ceil_div(removable_cap(j,mesh,hl,Gu),j) for j in range(mesh//10,int(a*mesh)))
    C=anchor-Q(loss,SCALE)
    balanced=(Q(343915,100000)-1)*log_bounds(Q(51,49))[1]
    # D measures the signed excess after deducting all off-core shape caps.
    high4=sum(x[1] for x in V[a][3:]); high3=V[b][2][1]
    D=C-balanced-3*(high4+high3)
    V2=V[a][1][1]-V[gamma][1][0]; V3=V[a][2][1]-V[b][2][0]
    allv=V2+V3
    assert 3*sum(x[1] for x in V[old][4:])<Q(306,10000)
    assert Q(8192,10000)-3*sum(x[1] for x in V[old][4:])>Q(7887,10000)
    semicap=3*(V[old][1][1]-V[cube][1][0])+(Q(343915,100000)-1)*(V[cube][1][1]-V[gamma][1][0])
    multicap=3*sum(x[1] for x in V[old][2:])-(4-Q(343915,100000))*sum(x[0] for x in V[fifth][2:])
    assert semicap<Q(496,100) and multicap<Q(336,100)
    assert D>Q(3957,10000) and D/allv>Q(19,100)
    assert (1+D/allv)**2>Q(1416,1000)
    assert (1+D/V2)**2>Q(1598,1000) and (1+D/V3)**2>Q(2805,1000)
    # 1.183216^2>1.40, so using 1.183216 rounds the square root upward.
    root=Q(1183216,1000000)
    assert root**2>Q(7,5) and D-(root-1)*allv>Q(14,1000)
    print(f'net excess >= {float(D):.9f}; V2 <= {float(V2):.9f}; V3 <= {float(V3):.9f}')
    print(f'original .14--.49 separate net caps: <= {float(semicap):.9f}, <= {float(multicap):.9f}')
    print(f'ratio >= {float(1+D/allv):.9f}; same-shape pair threshold >= {float((1+D/allv)**2):.9f}')
    print(f'one pair statistic <=1 requires the other >= {float((1+D/V2)**2):.9f} or {float((1+D/V3)**2):.9f}')
    print(f'both pair statistics <=1.40 implies G/W >= {float(D-(root-1)*allv):.9f}')


if __name__=='__main__':
    run()
