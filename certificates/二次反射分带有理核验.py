"""区间运算核验延迟方程的 f、F 和两类正扣减；无需第三方包。"""

from fractions import Fraction as Q
from marked_sieve_bounds import log_bounds


class SieveTable:
    def __init__(self, mesh=2048, scale=10**11):
        self.mesh = mesh
        self.scale = scale
        self.big = [(0, 0)] * (5*mesh + 1)
        self.small = [(0, 0)] * (6*mesh + 1)

        def scaled(lo, hi):
            lo, hi = lo*scale, hi*scale
            return lo.numerator // lo.denominator, -(-hi.numerator // hi.denominator)

        for j in range(mesh, 3*mesh+1):
            s = Q(j, mesh)
            self.big[j] = scaled(2/s, 2/s)
        for j in range(2*mesh, 4*mesh+1):
            s = Q(j, mesh)
            lo, hi = log_bounds(s-1, terms=24)
            self.small[j] = scaled(2*lo/s, 2*hi/s)
        # (s F(s))' = f(s-1), f 增；两侧保留整数网格上的外包。
        low, high = 2*scale*mesh, 2*scale*mesh
        for j in range(3*mesh+1, 5*mesh+1):
            low += self.small[j-mesh-1][0]
            high += self.small[j-mesh][1]
            self.big[j] = low//j, -(-high//j)
        # (s f(s))' = F(s-1), F 减。
        lo4, hi4 = self.small[4*mesh]
        low, high = 4*mesh*lo4, 4*mesh*hi4
        for j in range(4*mesh+1, 6*mesh+1):
            low += self.big[j-mesh][0]
            high += self.big[j-mesh-1][1]
            self.small[j] = low//j, -(-high//j)

    def bracket(self, s, lower_function):
        j = int(s*self.mesh)
        k = j if s*self.mesh == j else j+1
        if lower_function:
            if s <= 2:
                return Q(0), Q(0)
            assert 2*self.mesh <= j <= k <= 6*self.mesh
            a,b = self.small[j][0], self.small[k][1]
        else:
            assert self.mesh <= j <= k <= 5*self.mesh
            a,b = self.big[k][0], self.big[j][1]
        return Q(a,self.scale),Q(b,self.scale)


def d(t):
    return min((1-t)/2,(2-Q(7,32)-5*t)/2)


def first_extra(tab, n=1024):
    lo, hi = Q(1,13), Q(1,9)
    width = (hi-lo)/n
    total = 0
    for i in range(n):
        a = lo + i*width
        b = a + width
        f1,_ = tab.bracket(d(b)/b,True)
        _,f0 = tab.bracket((Q(1,2)-a)/a,True)
        val = tab.scale * max(0,f1-f0) / (4*b*b)
        total += val.numerator // val.denominator
    return width * total / tab.scale


def second_extra(tab, n=96):
    # 这块矩形上的 t>=u。t 略小于旧基线的下限 1/9，须与上项合用。
    t0,t1,u0,u1 = Q(1,10),Q(23,200),Q(17,200),Q(1,10)
    tw,uw = (t1-t0)/n,(u1-u0)/n
    total = 0
    for i in range(n):
        ta,tb = t0+i*tw,t0+(i+1)*tw
        for j in range(n):
            ua,ub = u0+j*uw,u0+(j+1)*uw
            low,_ = tab.bracket((d(ta)-ua)/ua,False)
            _,high = tab.bracket(d(tb+ub)/ub,False)
            val = tab.scale * max(0,low-high) / (4*tb*ub*ub)
            total += val.numerator // val.denominator
    return tw*uw*total/tab.scale


if __name__ == '__main__':
    tab = SieveTable()
    gain1, gain2 = first_extra(tab), second_extra(tab)
    assert gain1 > Q(56,10000)
    assert gain2 > Q(59,100000)
    print(f'将初筛降至 1/13 的额外下界 {float(gain1):.10f}')
    print(f'两层标记独立矩形的额外下界 {float(gain2):.10f}')
