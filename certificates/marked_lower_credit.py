from fractions import Fraction as F

def lower_log(x, count=24):
    y=(x-1)/(x+1)
    assert 0<=y<1
    return 2*sum(y**(2*i+1)/(2*i+1) for i in range(count))

D=F(5708,10000)
start=F(144,1000)
finish=F(1,5)
theta=F(7,32)
margin=F(1,1000000)
gap=F(1,10000000)
tiny=F(1,10**10)
credit=F()
for j in range(512):
    u=start+(finish-start)*F(j,512)
    v=start+(finish-start)*F(j+1,512)
    level=min((1-v)/2,(2-theta-5*v)/2)-margin
    assert D-u < level
    assert 1 < level/u < 3
    assert v+2*level+2*gap < 1-8*tiny
    assert theta+5*v+2*level+gap < 2-15*tiny
    assert 2*theta*(level+gap-v)+5*v+2*level+gap < 2-15*tiny
    credit+=F(4,3)*(1/(D-u)-1/level)*lower_log(v/u,3)
base=4/(3*D)*lower_log(D/finish-1)
assert credit>F(38,1000)
assert base+credit>F(148,100)
print("base",float(base),"certified extra",float(credit),"denominator",float(base+credit),"max T3/M",float(F(9379,10000)/(base+credit)))