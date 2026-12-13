"""Draw the fixed-coupling infimum. Requires Python 3.11+ and rsvg-convert."""
from math import asin, exp, fsum, log, log1p, pi, sqrt
import os
from pathlib import Path
import subprocess


def populations(count):
    for j in range(count):
        p = (j + 0.5) / count
        q = 1 - p
        yield p, p*p + q*q, p*log(p) + q*log(q), 2*q*sqrt(p*q)


def area(sigma, rows):
    """Midpoint quadrature in binary64. The curve is defined only for sigma > 0."""
    if sigma <= 0:
        raise ValueError("positive coupling required")
    rho = sigma**2
    scale = log1p(rho)
    arcs = (asin(min(1, max(0, (base + rho*p - exp(h + scale*p)) / (sigma*d))))
            for p, base, h, d in rows)
    return 0.5 + fsum(arcs) / (pi * len(rows))


def draw():
    rows = list(populations(32768))
    left, width, top, height = 90, 730, 51, 243

    def x(sigma):
        return left + width * sigma / (1 + sigma)

    def y(f):
        return top + height * (1 - f) / 0.30

    parts = ['<svg xmlns="http://www.w3.org/2000/svg" width="900" height="385" '
             'viewBox="0 0 900 385">',
             '<title>Infimum of the good fraction at fixed coupling</title>',
             '<desc>Midpoint samples for positive coupling. The two proved limits '
             'are one. The solid dot gives the physical value one at zero.</desc>',
             '<rect width="900" height="385" fill="white"/>',
             '<g font-family="DejaVu Sans, sans-serif" font-size="19" fill="#173047">']

    def label(u, v, text, align="middle", size=19, color="#173047"):
        parts.append(f'<text x="{u:.2f}" y="{v:.2f}" text-anchor="{align}" '
                     f'font-size="{size}" fill="{color}">{text}</text>')

    for tick in range(70, 101, 5):
        v = y(tick / 100)
        parts.append(f'<path d="M90 {v}h730" stroke="#d3dfe4" stroke-width="1.4"/>')
        label(76, v+7, f"{tick/100:.2f}", "end")
    for tick in (0, 0.1, 0.25, 0.5, 1, 2, 4, 10):
        u = x(tick)
        parts.append(f'<path d="M{u:.2f} 294v6" stroke="#173047"/>')
        label(u, 324, str(tick))
    label(820, 324, "∞", size=24)
    label(90, 28, "Infimum of the good fraction", "start", 21)
    label(455, 366, "Intrinsic coupling σ     (spacing by σ / (1 + σ))", size=20)
    parts.append('<path d="M90 51V294H820" fill="none" stroke="#173047" stroke-width="1.5"/>')
    # The two endpoints of the drawing are supplied by the proved one-sided limits.
    path = ["M90 51"]
    for j in range(1, 512):
        f = area(j / (512-j), rows)
        path.append(f"L{left + width*j/512:.2f} {y(f):.2f}")
    path.append("L820 51")
    parts.append(f'<path d="{" ".join(path)}" fill="none" stroke="#006e70" '
                 'stroke-linejoin="round" stroke-width="4"/>')
    parts.append('<circle cx="820" cy="51" r="5" fill="white" stroke="#006e70" stroke-width="3"/>')
    parts.append('<circle cx="90" cy="51" r="6" fill="#b3441b"/>')
    label(127, 81, "f = 1 at σ = 0", "start", 18, "#943011")
    label(816, 28, "Limit 1", "end", 18, "#006e70")
    label(515, 235, "H(σ²)", "start", 23, "#006e70")
    parts.append("</g></svg>")
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    folder = Path(__file__).resolve().parents[1] / "note" / "figures"
    svg = folder / "limit.svg"
    svg.write_text(draw(), encoding="utf-8")
    subprocess.run(["rsvg-convert", "--format=pdf1.5", "--output", folder / "limit.pdf", svg],
                   check=True, env={**os.environ, "SOURCE_DATE_EPOCH": "0"})
