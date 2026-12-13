"""Reproduce the fixed-reference calculations in the note (Python 3.11+)."""

from decimal import Decimal, getcontext

getcontext().prec = 70
ONE = Decimal(1)


def atan(x):
    """Half the angle three times before summing the arctangent series."""
    for _ in range(3):
        x = x / (1 + (1 + x * x).sqrt())
    term = total = x
    k = 1
    while True:
        term *= -x * x
        k += 2
        updated = total + term / k
        if updated == total:
            return 8 * total
        total = updated


PI = 4 * atan(ONE)


class Reference:
    """Trace-one real qubit in the gauge B01 >= 0."""

    def __init__(self, b0, off):
        self.b0 = b0
        self.b1 = b1 = 1 - b0
        gap = ((b0 - b1) ** 2 + 4 * off**2).sqrt()
        low, high = (1 - gap) / 2, (1 + gap) / 2

        def entries(f):
            # f(B) = f(low) I + slope * (B - low I) for distinct eigenvalues.
            base = f(low)
            slope = (f(high) - base) / gap
            return base + slope * (b0 - low), base + slope * (b1 - low), slope * off

        self.root = entries(Decimal.sqrt)
        self.log = entries(Decimal.ln)

    def latitude(self, p):
        """Return G_p for the interior latitudes used by the quadrature."""
        q = 1 - p
        d0, d1 = p / self.b0, q / self.b1
        s0, s1, s01 = self.root
        k0, k1, k01 = self.log
        cross = 2 * (p * q).sqrt()
        r0 = d0 * s0**2 + d1 * s01**2
        r1 = d0 * s01**2 + d1 * s1**2
        overlap = p * r0 + q * r1
        overlap_slope = cross * s01 * (d0 * s0 + d1 * s1)
        cost = p * (k0 + d0.ln()) + q * (k1 + d1.ln())
        cost_slope = cross * k01

        def slack(z):
            return (overlap + z * overlap_slope).ln() - cost - z * cost_slope

        return slack


def good_arc(slack):
    if slack(-1) >= 0:
        return ONE
    lo, hi = -ONE, Decimal(0)
    for _ in range(64):
        mid = (lo + hi) / 2
        if slack(mid) < 0:
            lo = mid
        else:
            hi = mid
    t = (lo + hi) / 2
    # arccos(t) / pi, with t in [-1, 0].
    return 1 - 2 * atan(((1 + t) / (1 - t)).sqrt()) / PI


def good_fraction(ref, count):
    return sum(good_arc(ref.latitude(Decimal(2 * j + 1) / (2 * count)))
               for j in range(count)) / count


if __name__ == "__main__":
    # Changing the sign of B01 in Example 1 also changes the ket's phase.
    example = Reference(3 * ONE / 4, ONE / 4)
    print(f"Example 1 slack: {example.latitude(ONE / 2)(-1):.12f}")
    for count in (32768, 131072):
        print(f"Example 1 midpoint fraction (N={count}): {good_fraction(example, count):.10f}")
