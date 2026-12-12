from fractions import Fraction as F
from math import comb, factorial


def beta_piece(i, j, eta):
    """Uniform Dirichlet(1,...,1), restricted to every exponent >= eta."""
    width = 1 - 6*eta
    c = 1 - 2*i*eta
    if i in (0, 6):
        return F(i == 0)
    b = min(F(1), max(F(0), c/(2*width)))
    norm = F(factorial(5), factorial(i-1)*factorial(5-i))
    return norm*sum(comb(j,r)*c**(j-r)*(-2*width)**r*comb(5-i,l)*(-1)**l
                    * b**(i+r+l)/(i+r+l)
                    for r in range(j+1) for l in range(6-i))


def volume_floor(eta):
    def moment(j):
        return sum((-1)**i*comb(6,i)*beta_piece(i,j,eta) for i in range(7))
    f = 3*moment(1) - F(875,384)*(5*moment(5)-2*moment(3)-3*moment(1))
    return F(6**6, factorial(6)*factorial(5))*(1-6*eta)**5*f


if __name__ == '__main__':
    for eta in (F(1,30), F(1,20), F(3,50), F(3,40), F(9,100), F(1,10), F(1,8)):
        floor = volume_floor(eta)
        print(str(eta), str(floor), float(floor))
    assert volume_floor(F(1,20)) > F(1,12)
