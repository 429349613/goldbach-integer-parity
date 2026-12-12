"""主素数可轮换时，给直接二块上筛与二次扣减取优的严格有理下和。"""

from fractions import Fraction as Q


def gain(grid=1000,scale=10**9):
    base = Q(1404395,10**7)
    theta = Q(7,32)
    total = 0
    for i in range(grid//5, grid//3):
        for j in range(i+1, (grid-i-1)//2):
            a0,a1 = Q(i,grid),Q(i+1,grid)
            b0,b1 = Q(j,grid),Q(j+1,grid)
            c0,c1 = 1-a1-b1,1-a0-b0
            if c0 < b1:
                continue
            levels = [min(1-y,(2-theta+3*x)/5)
                      for x,y in [(a0,a1),(b0,b1),(c0,c1)] if y<Q(1,2)]
            d = max(levels, default=Q(1,2))
            extra = max(0,1-base-Q(1,2)/d)
            term = scale*extra/(a1*b1*c1)
            total += term.numerator//term.denominator
    return Q(total,scale*grid**2)


if __name__=='__main__':
    val = gain()
    assert val > Q(11,10000)
    print(f'四倍包络在积分上的追加净省至少 {float(val):.10f}')
