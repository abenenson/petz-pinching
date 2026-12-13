"""Enclose min H on the positive axis using only integers.

All real endpoints are represented in units of 1/S. All square roots and
products are rounded out. Population grids and coupling cells are dyadic.
See the computer-assisted proposition in the paper for the analytic tails.
"""
from bisect import bisect_left, bisect_right
from functools import cache
from math import isqrt

S = 1 << 64
ANGLES = 1 << 15
LOW, HIGH, DEN = 7260, 7262, 10000


def require(condition):
    if not condition:
        raise SystemExit(1)


def up(a, b):
    return -(-a // b)


def sqrt_up(x):
    y = isqrt(x)
    return y + (y*y < x)


def sine_table(n):
    """Bounds for S sin(j π/(2n)), by halving and reflecting angles."""
    lo = [0, S]
    hi = [0, S]
    require(n >= 1 and n & (n-1) == 0)
    while len(lo) <= n:
        # cos(theta_j) is sin(theta_{last-j}) on the old grid.
        left = [isqrt((S-x)*S//2) for x in reversed(hi)]
        right = [isqrt((S+x)*S//2) for x in lo[1:]]
        left_hi = [sqrt_up((S-x)*S//2) for x in reversed(lo)]
        right_hi = [sqrt_up((S+x)*S//2) for x in hi[1:]]
        lo, hi = left + right, left_hi + right_hi
    require(len(lo) == n+1 and all(a <= b for a, b in zip(lo, hi)))
    require(lo == sorted(lo) and hi == sorted(hi))
    return lo, hi


def power(x, j, n):
    """Bounds for S (x/S)^(j/n), by reading the bits of j from the right."""
    require(0 <= j <= n and n > 0 and n & (n-1) == 0)
    if j == n:
        return x, x
    lo = hi = S
    while n > 1:
        factor = x if j & 1 else S
        lo, hi = isqrt(lo*factor), sqrt_up(hi*factor)
        j //= 2
        n //= 2
    return lo, hi


@cache
def grid(n):
    """On each population cell, bound p²+q², A=p^p q^q and 2q√(pq)."""
    require(S % (n*n) == 0 and n >= 2 and n & (n-1) == 0)
    step = S // n
    nodes = []
    for j in range(n+1):
        p, q = j*step, (n-j)*step
        x, y = power(p, j, n)
        z, w = power(q, n-j, n)
        nodes.append(((p*p+q*q)//S, x*z//S, up(y*w, S), isqrt(p*q), sqrt_up(p*q)))
    rows = []
    for j, (a, b) in enumerate(zip(nodes, nodes[1:])):
        # All three symmetric factors are monotone on each half. Bound q separately.
        rows.append((min(a[0], b[0]), max(a[0], b[0]),
                     min(a[1], b[1]), max(a[2], b[2]),
                     2*(n-j-1)*min(a[3], b[3])//n,
                     up(2*(n-j)*max(a[4], b[4]), n)))
    return rows


@cache
def angles():
    return sine_table(ANGLES)


def bound(s, t, n, upper=False):
    """Return an integer in units 1/(2*n*ANGLES) bounding H on s/S ≤ σ ≤ t/S.

    For the upper sum require a singleton. For the lower sum N is
    evaluated at the left coupling, the denominator at the right.
    """
    require(0 < s <= t and (not upper or s == t))
    require(s*s % S == 0 and n >= 2 and n & (n-1) == 0)
    rho = s*s // S
    flo, fhi = power(S+rho, 1, n)
    sin_lo, sin_hi = angles()
    total = n*ANGLES
    f = S
    for j, (dl, dh, al, ah, bl, bh) in enumerate(grid(n)):
        if upper:
            # f bounds (1+rho)^(j/n) from below.
            num = dh + up(rho*(j+1), n) - al*f//S
            den = s*bl//S
            require(num >= 0)
            total += ANGLES if den == 0 else min(ANGLES, bisect_left(sin_lo, up(num*S, den)))
            f = f*flo//S
        else:
            # f bounds (1+rho)^((j+1)/n) from above.
            f = up(f*fhi, S)
            num = max(0, dl + rho*j//n - up(ah*f, S))
            den = up(t*bh, S)
            require(den > 0)
            total += bisect_right(sin_hi, num*S//den)-1
    return total


def certify():
    # On [1/16,5/16] and its reflection N >= pq(2p-1)^2 >= 135/16384.
    # Thus for σ ≤ 1/256 the clipped integrand saturates on length 1/2.
    # For σ ≥ 4 the class theorem and large-coupling lemma give H ≥ 3/4.
    require(135*256 >= 16384 and 4*LOW <= 3*DEN)
    require(0 < LOW < HIGH < DEN and (HIGH-LOW)*1000 <= DEN)
    n = 1 << 16
    s = 107*S//256
    upper = bound(s, s, n, upper=True)
    require(upper*DEN <= HIGH*2*n*ANGLES)
    # Split only on failure of the lower sum. Each accepted cell pays
    # for its full length, including both endpoints.
    stack = [(S//256, 4*S)]
    cells = covered = 0
    while stack:
        a, b = stack.pop()
        n = 256
        while n*(b-a) < 16*a and n < 65536:
            n *= 2
        if bound(a, b, n)*DEN >= LOW*2*n*ANGLES:
            covered += b-a
            cells += 1
        else:
            mid = (a+b)//2
            require(a < mid < b and mid*mid % S == 0)
            stack.extend([(a, mid), (mid, b)])
    require(covered == 4*S-S//256)
    print(f"{cells} coupling cells plus both tails, upper witness σ = 107/256")
    print(f"{LOW}/{DEN} ≤ c* ≤ {HIGH}/{DEN}, width {(HIGH-LOW)}/{DEN}")


if __name__ == "__main__":
    certify()
