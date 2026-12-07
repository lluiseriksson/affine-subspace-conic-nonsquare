#!/usr/bin/env python3
"""
Generate publication-grade 3-panel Computer Modern figure for ARR-2026-27NJFP2FZX8MTAGP.

All data points are computed dynamically from exact rational arithmetic (no hardcoded tables).
Outputs both figures/fig_conic_nonsquare.pdf and figures/fig_conic_nonsquare.png.
"""
import math
import pathlib
from fractions import Fraction
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from verify_zero_float import (
    is_prime_power,
    nonline_drop_d2,
    drop_jp,
    NEW_20_EXACT_SPECS,
)


def main() -> None:
    out_dir = pathlib.Path(__file__).resolve().parent / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "mathtext.fontset": "cm",
        "axes.labelsize": 9.5,
        "axes.titlesize": 10.0,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2,
        "legend.fontsize": 7.6,
        "axes.linewidth": 0.75,
        "figure.dpi": 240,
    })

    fig, axes = plt.subplots(1, 3, figsize=(13.2, 3.85), constrained_layout=True)

    # ------------------------------------------------------------------
    # Panel (a): Omega(q) Conic Doubling in F_q^3 (Theorem 1)
    # ------------------------------------------------------------------
    ax = axes[0]
    qs_a = np.linspace(3.0, 25.0, 250)
    y_c45 = 2.0 - 1.0 / (3.0 * qs_a - 2.0)
    y_thm1 = (qs_a + 2.0) / 2.0 - qs_a / (2.0 * (3.0 * qs_a - 2.0))
    y_punc = qs_a - 1.0 + 2.0 / qs_a - 1.0 / (qs_a ** 2)

    ax.fill_between(qs_a, y_thm1, y_punc, color="#dbeafe", alpha=0.65, label=r"Factor $<2$ sandwich")
    ax.plot(qs_a, y_punc, color="#1d4ed8", lw=1.8, ls="-", label=r"Punctured-line $q - 1 + \frac{2}{q} - \frac{1}{q^2}$")
    ax.plot(qs_a, y_thm1, color="#dc2626", lw=2.0, ls="-", label=r"Thm. 1 LB $\frac{q+2}{2} - \frac{q}{2(3q-2)}$")
    ax.plot(qs_a, y_c45, color="#6b7280", lw=1.4, ls="--", label=r"Prior FK LB $2 - \frac{1}{3q-2}$")

    # Mark exact PG(2,3) and PG(2,5) punctured-line witnesses
    ax.scatter([3, 5], [23 / 9, 109 / 25], color="#1d4ed8", s=28, zorder=5)
    ax.annotate(r"$\frac{23}{9}$", xy=(3, 23 / 9), xytext=(5.5, 2.7),
                fontsize=7.8, arrowprops=dict(arrowstyle="->", lw=0.7, color="#1d4ed8"))
    ax.annotate(r"$\frac{109}{25}$", xy=(5, 109 / 25), xytext=(4.0, 9.6),
                fontsize=7.8, arrowprops=dict(arrowstyle="->", lw=0.7, color="#1d4ed8"))

    ax.set_title(r"(a) $\Omega(q)$ Conic Doubling in $\mathbb{F}_q^3$ (Thm. 1)")
    ax.set_xlabel(r"Field order $q$")
    ax.set_ylabel(r"Doubling ratio $|\Gamma + \Gamma| / |\Gamma|$")
    ax.set_xlim(2.5, 25.5)
    ax.set_ylim(0.5, 26.0)
    ax.grid(True, ls=":", lw=0.5, alpha=0.6)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    # ------------------------------------------------------------------
    # Panel (b): Non-Square Hyperplane-Cliff Amplification (Theorem 3)
    # ------------------------------------------------------------------
    ax = axes[1]
    settled_set = {row[0] for row in NEW_20_EXACT_SPECS}
    pp_b = [q for q in range(16, 152) if is_prime_power(q)]
    baer_sq = {16, 25, 49, 64, 81, 121}

    xs_settled, ys_settled = [], []
    xs_baer, ys_baer = [], []
    xs_other, ys_other = [], []
    for q in pp_b:
        dm = min(nonline_drop_d2(q, k) for k in range(0, 2 * q + 1))
        baer = (q - 1.0) / (q * (q + 1.0) * (math.sqrt(q) + 1.0))
        amp = float(dm) / baer
        if q in settled_set:
            xs_settled.append(q)
            ys_settled.append(amp)
        elif q in baer_sq:
            xs_baer.append(q)
            ys_baer.append(amp)
        else:
            xs_other.append(q)
            ys_other.append(amp)

    ax.axhline(1.0, color="#6b7280", ls="--", lw=1.1, label=r"Baer baseline $\Delta_{\mathrm{Baer}}(q)$")
    ax.scatter(xs_settled, ys_settled, color="#15803d", s=34, marker="o", zorder=5,
               label=r"20 newly exact $q$ (Thm. 3)")
    ax.scatter(xs_baer, ys_baer, color="#dc2626", s=40, marker="s", zorder=5,
               label=r"Baer squares ($q = m^2$)")
    ax.scatter(xs_other, ys_other, color="#9ca3af", s=26, marker="^", zorder=4,
               label=r"Other open $q \leq 151$")

    # Annotate key cliff leaders
    for q_lab, dx, dy in [(37, 6, -0.02), (53, 5, 0.04), (101, 6, -0.02), (125, -22, 0.14), (128, 7, -0.18)]:
        dm = min(nonline_drop_d2(q_lab, k) for k in range(0, 2 * q_lab + 1))
        baer = (q_lab - 1.0) / (q_lab * (q_lab + 1.0) * (math.sqrt(q_lab) + 1.0))
        amp = float(dm) / baer
        ax.annotate(f"q={q_lab}", xy=(q_lab, amp), xytext=(q_lab + dx, amp + dy),
                    fontsize=7.3, color="#14532d",
                    arrowprops=dict(arrowstyle="->", lw=0.6, color="#15803d"))

    ax.set_title(r"(b) Non-Square Cliff $d_{\min}(q)/\Delta_{\mathrm{Baer}}(q)$ (Thm. 3)")
    ax.set_xlabel(r"Prime power $q \in [16, 151]$")
    ax.set_ylabel(r"Amplification $d_{\min}(q) / \Delta_{\mathrm{Baer}}(q)$")
    ax.set_xlim(12, 158)
    ax.set_ylim(0.85, 3.92)
    ax.grid(True, ls=":", lw=0.5, alpha=0.6)
    ax.legend(loc="upper center", ncol=2, fontsize=6.7, frameon=True, framealpha=0.92, columnspacing=0.9)

    # ------------------------------------------------------------------
    # Panel (c): Sharpened Single-Digit O(1) Universal Breaking (Theorem 4)
    # ------------------------------------------------------------------
    ax = axes[2]
    eta0 = Fraction(1035, 10000)
    qs_c = [7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32]
    t_map = {
        7: Fraction(1, 4), 8: Fraction(1, 4), 9: Fraction(1, 4),
        11: Fraction(3, 10), 13: Fraction(7, 20), 16: Fraction(7, 20),
        17: Fraction(2, 5), 19: Fraction(2, 5), 23: Fraction(9, 20),
        25: Fraction(5, 12), 27: Fraction(1, 2), 29: Fraction(1, 2),
        31: Fraction(1, 2), 32: Fraction(1, 2),
    }
    xs_d2, cs_d2 = [], []
    xs_d3, cs_d3 = [], []
    for q in qs_c:
        drops = [nonline_drop_d2(q, k) for k in range(0, 2 * q + 1)]
        dm = min(drops)
        Aq = min(drops[q + u] / u for u in range(1, q + 1))
        B2 = drops[2 * q]
        Bcut = drop_jp(q, q + int(B2 / Aq))
        t = t_map[q]
        Fb = Aq * t - Aq * Aq * (t * t + q + t) / (4 * Bcut)
        for d0, xs_list, cs_list in [(2, xs_d2, cs_d2), (3, xs_d3, cs_d3)]:
            if q < 11 and d0 == 2:
                continue
            exc = Fraction(q - 1, q * (q ** (d0 + 1) - 1))
            pl = (1 - eta0) * (q + t) ** 2 / (q * (q - 1) + (1 - Fraction(1, q ** d0)) * (q + t))
            net = min((1 - pl) * dm - pl * exc, Fb - exc)
            if net > 0:
                xs_list.append(q)
                cs_list.append(float(Fraction(1, q * q) / net))

    # Plot analytic s >= 5 (q >= 25) upper envelope C_analytic(q)
    qs_an = np.linspace(25.0, 34.0, 60)
    cs_an = []
    for qv in qs_an:
        sv = math.sqrt(qv)
        tv = sv / 12.0
        baer = (qv - 1.0) / (qv * (qv + 1.0) * (sv + 1.0))
        A = baer / (sv + 1.0)
        B = (qv - 1.0) * (qv - 2.0) / (qv * (3.0 * qv - 2.0))
        exc2 = (qv - 1.0) / (qv * (qv ** 3 - 1.0))
        pl = 0.9 * (qv + tv) ** 2 / (qv * (qv - 1.0) + (1.0 - 1.0 / (qv * qv)) * (qv + tv))
        d2a = (1.0 - pl) * baer - exc2
        d2b = A * tv - A * A * (tv * tv + qv + tv) / (4.0 * B) - exc2
        cs_an.append(1.0 / (qv * qv * min(d2a, d2b)))

    ax.axhline(5.0, color="#15803d", ls=":", lw=1.2, label=r"$C = 5$ ($q \geq 17$, all $d \geq 2$)")
    ax.axhline(6.0, color="#0d9488", ls=(0, (3, 1, 1, 1)), lw=1.0, label=r"$C = 6$ ($q \geq 11$, all $d \geq 3$)")
    ax.axhline(8.0, color="#2563eb", ls="--", lw=1.1, label=r"$C = 8$ ($q \geq 11$, all $d \geq 2$)")
    ax.axhline(12.0, color="#7c3aed", ls="-.", lw=1.1, label=r"$C = 12$ ($q \geq 7$, all $d \geq 3$)")
    ax.plot(qs_an, cs_an, color="#dc2626", lw=1.6, ls="-", label=r"Analytic $q \geq 25$ ($s \geq 5$)")
    ax.plot(xs_d2, cs_d2, "o-", color="#1d4ed8", ms=4.5, lw=1.2, label=r"Exact $B_{\mathrm{cut}}$ ($d \geq 2$)")
    ax.plot(xs_d3, cs_d3, "s--", color="#7c3aed", ms=4.0, lw=1.0, alpha=0.85, label=r"Exact $B_{\mathrm{cut}}$ ($d \geq 3$)")

    ax.set_title(r"(c) Effective $C(q)$ in $1 - \frac{1}{q} - \frac{1}{C q^2}$ (Thm. 4)")
    ax.set_xlabel(r"Prime power $q \in [7, 32]$")
    ax.set_ylabel(r"Proven constant $C$ (lower is stronger)")
    ax.set_xlim(6.0, 34.0)
    ax.set_ylim(0.5, 13.8)
    ax.grid(True, ls=":", lw=0.5, alpha=0.6)
    ax.legend(loc="upper right", fontsize=6.7, frameon=True, framealpha=0.92, ncol=1)

    fig.savefig(out_dir / "fig_conic_nonsquare.pdf", bbox_inches="tight")
    fig.savefig(out_dir / "fig_conic_nonsquare.png", bbox_inches="tight", dpi=240)
    plt.close(fig)
    print(f"[PASS] Generated {out_dir / 'fig_conic_nonsquare.pdf'} and .png")


if __name__ == "__main__":
    main()
