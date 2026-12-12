"""Standalone checks for the manuscript. Run with Python 3, no dependencies."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, exp, fsum, log, log2, prod, sqrt


def convolution(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i+j] += x*y
    return out


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def compositions(total, width):
    if width == 1:
        yield (total,)
    else:
        for k in range(total+1):
            for tail in compositions(total-k, width-1):
                yield (k,) + tail


def check_opening_examples():
    """Reconstruct Figure 1 and Example 1 without using the plotted values."""
    def bits(weights):
        total = sum(weights)
        return -fsum(x / total * log2(x / total) for x in weights if x)

    uniform = [1] * 4
    ends = [1, 0, 0, 1]
    u = convolution(convolution(uniform, uniform), uniform)
    e = convolution(convolution(ends, ends), ends)
    assert u == [1, 3, 6, 10, 12, 12, 10, 6, 3, 1]
    assert e == [1, 0, 0, 3, 0, 0, 3, 0, 0, 1]
    a3 = 2**bits([1, 3, 3, 1])
    a2 = 2**bits([1, 2, 1])
    f = [a3 / 2, a2, a2, a3 / 2]
    q = convolution(convolution(ends, ends), f)
    assert abs(bits(q) - log2(a3 + 2*a2)) < 1e-12
    assert [round(bits(p), 3) for p in (u, e, q)] == [2.984, 1.811, 3.196]
    assert [round(x/sum(f), 4) for x in f] == [0.1914, 0.3086, 0.3086, 0.1914]

    p = convolution(convolution([1, 0, 1], [1, 0, 1]), [0, 2, 1, 2])
    rows = [p[j::3] for j in range(3)]
    assert rows == [[0, 6, 1], [2, 2, 2], [1, 6]]
    assert F(sum((k-1)**2*x for k, x in enumerate(rows[1])), sum(rows[1])) == F(2, 3)
    print("Figure 1 (bits):", *(f"{bits(x):.6f}" for x in (u, e, q)))
    print("Example 1 row entropies (bits):", *(f"{bits(x):.6f}" for x in rows))


def check_rounding_obstructions():
    """Check the signed perturbations of Sections 2.5 and 8.3."""
    for r in range(2, 32):
        # At grid indices 0, r-1, r, move amounts -1, r, -(r-1).
        # The rounded law is unchanged, independently of the initial masses.
        move = [(0, -1), (r-1, r), (r, 1-r)]
        assert sum(a for _, a in move) == sum(k*a for k, a in move) == 0
        assert sum((r-k)*a for k, a in move) == 0
    # The additional order-four perturbation preserves even the third moment.
    direction = [1, -4, 6, -4, 1]
    b = [1, 4, 6, 4, 1]
    assert all(sum(a*k**j for k, a in enumerate(direction)) == 0 for j in range(4))
    # The entropy derivative is log of the following ratio.
    assert prod(F(x)**(-a) for x, a in zip(b, direction)) == F(32, 27)**2 > 1
    print("The three-site move preserves rounding. The five-site move preserves moments 0 through 3.")


def check_three_user_bounds():
    """Numerical values in Proposition 8.1 and the six-symbol cutoff in F.2."""
    def gap(r, lam):
        z = 8/3**0.75 + (r-1)*sqrt(8)
        normalizer = r + 1 + 2 * fsum(exp(-lam*j/r) for j in range(1, r+1))
        return log(z), log(normalizer) + lam/4

    lower, upper = gap(6, 1)
    assert 4.14173 < lower/log(2) < upper/log(2) < 4.16503
    low5, high5 = gap(5, 1)
    assert 2*(high5-low5) < 0.029
    lam = log(9/4)
    excess = log((1 + 2*(1-exp(-lam))/lam)/sqrt(8)) + lam/4
    assert excess < 0.0375*log(2) < lam*0.18**2
    print(f"Three users, seven symbols (bits): {lower/log(2):.9f} to {upper/log(2):.9f}.")
    print(f"Six-symbol cutoff before rounding up: {2*(high5-low5):.12f}.")


def check_chord_endpoints():
    """All finite rational comparisons of (B7) and Section 17.2 of the Chinese notes."""
    tested = 0
    for n in range(3, 32):
        for k in range(n - 1):
            for t in (F(1, 5), F(5)):
                x = 1 + F(k + 1, n - k - 1) * t
                y = 1 + F(k, n - k) * t
                assert (x/(y*(1+F(1, 9*n))))**(5*n) >= max(1, (F(2, 3)*x)**7)
                tested += 1
    assert tested == 928
    print(f"{tested} exact chord comparisons in B.3.")


def check_nested_counts():
    """Exercise the entry probabilities and adjacent ratios used in Appendix B."""
    def poly(odds):
        p = [1]
        for v in odds:
            p = convolution(p, [1, v])
        return p

    tests = 0
    for n in range(2, 9):
        for odds in combinations_with_replacement((F(1, 3), F(1), F(3)), n):
            e = poly(odds)
            remaining = [poly(odds[:i] + odds[i+1:]) for i in range(n)]
            prev = [F(0)]*n
            ratios = []
            for k in range(n+1):
                probs = [odds[i]*remaining[i][k-1]/e[k] for i in range(n)] if k else prev
                assert sum(probs) == k
                entries = [x-y for x, y in zip(probs, prev)]
                assert all(0 <= x <= F(9, n) for x in entries)
                ratios.append(dot(odds, [1-x for x in probs]))
                if k:
                    assert ratios[k-1] == k*e[k]/e[k-1]
                    assert ratios[k-1]-ratios[k] == dot(odds, entries)
                prev = probs
            tests += 1
    print(f"{tests} exact biased-coin count laws for the nested chain in Appendix B.")


def check_examples():
    p = convolution(convolution([1,0,0,1], [1,0,0,1]), [3,5,5,3])
    v = convolution(convolution([1,0,0,-1], [1,0,0,-1]), [3,5,5,3])
    one = F(dot(p, p), 64**2)
    two = sum((F(x*y, 64**2) - F(u*w, 4*64**2))**2
              for x,u in zip(p,v) for y,w in zip(p,v))
    assert one == F(15,128) and two == F(14263,1048576)
    assert one**2 - two == F(137,1048576)
    # Optimize the one-parameter family from R.2, then evaluate the joint law directly.
    eps = F(17, 42)
    best = sum((F(x*y, 64**2) - eps**2*F(u*w, 64**2))**2
               for x, u in zip(p, v) for y, w in zip(p, v))
    assert best == F(6266879, 462422016) < two
    # Construct the joint outputs directly from the two perturbed senders.
    first = {(0,0):3,(3,3):3,(0,3):1,(3,0):1}
    second = {(0,0):1,(3,3):1,(0,3):3,(3,0):3}
    joint = {}
    for (x,y), a in first.items():
        for (z,t), b in second.items():
            for i,c in enumerate([3,5,5,3]):
                for j,d in enumerate([3,5,5,3]):
                    key = x+z+i, y+t+j
                    joint[key] = joint.get(key, 0) + a*b*c*d
    assert sum(joint.values()) == 8**2*16**2
    assert F(sum(x*x for x in joint.values()), sum(joint.values())**2) == two
    original = [4*x for x in convolution([1,8,11,0], [0,11,8,1])]
    reflected = convolution([1,19,19,1], [1,19,19,1])
    assert sum(original) == sum(reflected) == 1600
    assert dot(original, original) == 852320 > dot(reflected, reflected) == 845468
    assert prod(x**x for x in original) < prod(x**x for x in reflected)
    entropy_difference = (sum(x*log(x) for x in reflected if x)
                          -sum(x*log(x) for x in original if x))/1600
    print(f"One use {one}. Two uses {two}. Strict improvement {one**2-two}.")
    print(f"Simultaneous symmetrization Shannon loss {entropy_difference:.12f} nats.")


def finite_collision_grid():
    # All triples up to sender permutation, four symbols, denominator four.
    laws = list(compositions(4,4))
    tested = 0
    minimum = None
    for a,b,c in combinations_with_replacement(laws,3):
        p = convolution(convolution(a,b),c)
        score = F(dot(p,p), 4**6)
        assert score >= F(15,128)
        minimum = score if minimum is None else min(minimum, score)
        tested += 1
    print(f"{tested} unrestricted rational tuples on the denominator-4 grid, minimum {minimum}.")


def check_outward():
    # Integer orders give rational values even when the order exceeds two.
    tests = 0
    for n in range(2,17):
        for order in [2,3,4,7,12]:
            def weights(size):
                row = [comb(size,i) for i in range(size+1)]
                mass = sum(x**order for x in row)
                return [F((2**size)*x**(order-1),mass) for x in row]
            u,v = weights(n),weights(n-1)
            for m in range(n):
                z = [comb(m,i) for i in range(m+1)]
                for ell in range((n-m)//2+1):
                    left = sum(w*u[i+ell] for i,w in enumerate(z))
                    right = sum(w*v[i+ell-1] for i,w in enumerate(z) if i+ell >= 1)
                    assert left >= right, (n,m,ell,order)
                    tests += 1
    print(f"{tests} binomial boundary comparisons in exact rational arithmetic.")


def check_symmetric_orbits():
    # Direct convolution of every symmetric two-point orbit in these rectangles.
    # Different orders exercise both directions of the supporting inequality.
    tests = 0
    for n,r in [(3,7),(4,6),(5,7),(6,8)]:
        orders = [.25,.75,1,1.5,2,3,4.5,9,25]
        curves = []
        for order in orders:
            groups = []
            for m in [n,n-1]:
                b = [comb(m,k)/2**m for k in range(m+1)]
                if order == 1:
                    h = -fsum(x*log(x) for x in b)
                    groups.append([log(x)+h for x in b])
                else:
                    mass = fsum(x**order for x in b)
                    groups.append([x**(order-1)/mass-1 for x in b])
            curves.append([groups[int(k%r != 0)][k//r] for k in range(n*r+1)])
        for radii in combinations_with_replacement(range(r//2+1),n):
            p = [1]
            for k in radii:
                law = [0]*(r+1)
                law[k] += 1
                law[r-k] += 1
                p = convolution(p,law)
            for order,curve in zip(orders,curves):
                score = fsum(x*y for x,y in zip(p,curve))/2**n
                assert (score <= 1e-10 if order < 1 else score >= -1e-10), (n,r,order,radii,score)
                tests += 1
    print(f"{tests} direct supporting-inequality tests, including Shannon and fractional orders.")


def check_variance_equality():
    """Test the variance slack and its equality witness on exact sign orbits."""
    total = sharp = 0
    for r in (3,4,5,8):
        for m in range(1,7):
            for points in combinations_with_replacement(range(1,r//2+1),m):
                weights = [1]
                for point in points:
                    coin = [0]*(r+1)
                    coin[point] += 1
                    coin[r-point] += 1
                    weights = convolution(weights,coin)
                slack = grid = correlation = F(0)
                for s,count in enumerate(weights):
                    if not count:
                        continue
                    k,j = divmod(s,r)
                    d = m-int(j!=0)
                    v = k-F(d,2)
                    mass = F(count,2**m)
                    slack += mass*(F(d,4)-v*v)
                    if j:
                        correlation += mass*v*(F(j,r)-F(1,2))
                    else:
                        grid += mass
                assert slack >= grid/2
                if slack == 0:
                    assert max(points) > sum(points)-max(points)
                    assert correlation == -F(sum(points)-max(points),2*r)
                    sharp += 1
                total += 1
    print(f"{total} exact variance-orbit comparisons, {sharp} equality cases.")


if __name__ == "__main__":
    check_opening_examples()
    check_rounding_obstructions()
    check_three_user_bounds()
    check_chord_endpoints()
    check_nested_counts()
    check_examples()
    finite_collision_grid()
    check_outward()
    check_symmetric_orbits()
    check_variance_equality()
