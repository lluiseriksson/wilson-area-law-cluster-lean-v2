#!/usr/bin/env python3
"""Generate publication-quality vector PDF figures for ARR-2026-2ZQ6F57N2H8MG91V (v2).

Reads exact rational certificates computed by src/exact_verify.py and renders:
  - figures/fig1_window_gain.pdf: Sharp vs. Legacy v1 certified coupling windows beta_0(d)
    and polymer-growth bases M_d across dimensions d = 2..6.
  - figures/fig2_string_tension_slope.pdf: Decoupled linear-in-rho vs. symmetric sqrt(rho)
    certified string tension lower bounds tau(beta) for 4D SU(3) planar rectangles.

Note: Matplotlib rendering uses floating-point plotting coordinates derived solely from
the exact verified Fraction certificates; this script is outside the zero-float kernel.

Record: ARR-2026-2ZQ6F57N2H8MG91V (v2)
License: MIT
"""
from __future__ import annotations

import math
import pathlib
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from exact_verify import legacy_incidence, sharp_incidence


def make_fig1(out_path: pathlib.Path) -> None:
    dims = [2, 3, 4, 5, 6]
    alpha = 4

    beta_sharp = []
    beta_legacy = []
    m_sharp = []
    m_legacy = []

    for d in dims:
        bs, ds, ms = sharp_incidence(d)
        bl, dl, ml = legacy_incidence(d)
        m_sharp.append(ms)
        m_legacy.append(ml)

        rs = Fraction(1) + Fraction(1, 4 * bs * alpha)
        sigs = Fraction(1, 4 * ms * bs * alpha)
        rhos = (sigs * sigs) / (rs ** ds)
        beta_sharp.append(float(rhos / 2))

        rl = Fraction(1) + Fraction(1, 4 * bl * alpha)
        sigl = Fraction(1, 4 * ml * bl * alpha)
        rhol = (sigl * sigl) / (rl ** dl)
        beta_legacy.append(float(rhol / 2))

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.7))

    ax1.semilogy(dims, m_legacy, "o--", color="#b03a2e", lw=1.8, ms=5.5,
                 label=r"Legacy v1: $M_{\mathrm{v1}}=(16d+1)^2$")
    ax1.semilogy(dims, m_sharp, "s-", color="#1b4f72", lw=2.0, ms=5.5,
                 label=r"Sharp v2: $M_d=32d-48$")
    ax1.set_xticks(dims)
    ax1.set_xlabel(r"Spacetime dimension $d$")
    ax1.set_ylabel(r"Rooted polymer-growth base $M$")
    ax1.set_title(r"(a) Polymer-Growth Constant Reduction")
    ax1.grid(True, which="both", ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax1.annotate(r"$52.8\times$ smaller at $d=4$", xy=(4, 80), xytext=(2.6, 220),
                 arrowprops=dict(arrowstyle="->", color="#1b4f72", lw=1.1),
                 fontsize=8.5, color="#1b4f72", fontweight="bold")

    ax2.semilogy(dims, beta_sharp, "s-", color="#1b4f72", lw=2.0, ms=5.5,
                 label=r"Sharp v2 joint window $\beta_0^{\mathrm{sharp}}(d)$")
    ax2.semilogy(dims, beta_legacy, "o--", color="#b03a2e", lw=1.8, ms=5.5,
                 label=r"Legacy v1 joint window $\beta_0^{\mathrm{v1}}(d)$")
    ax2.fill_between(dims, beta_legacy, beta_sharp, color="#aed6f1", alpha=0.35,
                     label="Newly certified strong-coupling region")
    ax2.set_xticks(dims)
    ax2.set_xlabel(r"Spacetime dimension $d$")
    ax2.set_ylabel(r"Certified coupling ceiling $\beta_0 = \rho_0/2$ ($\alpha=4$)")
    ax2.set_title(r"(b) Certified Joint Non-Vacuity Window")
    ax2.grid(True, which="both", ls=":", alpha=0.45)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92)
    ax2.annotate(r"$2.05\times 10^{4}\times$ wider at $d=4$", xy=(4, beta_sharp[2]),
                 xytext=(2.3, beta_sharp[2] * 35),
                 arrowprops=dict(arrowstyle="->", color="#1b4f72", lw=1.1),
                 fontsize=8.5, color="#1b4f72", fontweight="bold")

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig2(out_path: pathlib.Path) -> None:
    b_4, del_4, m_4 = sharp_incidence(4)  # 6, 21, 80

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
    })

    fig, ax = plt.subplots(figsize=(6.8, 3.8))
    divisors = [10 ** (i / 10.0) for i in range(0, 41)]  # 1 to 10^4

    styles = [
        (4, "#1b4f72", r"$\alpha=4$ (all $L\times T \geq 1$)"),
        (2, "#117a65", r"$\alpha=2$ ($L, T \geq 2$)"),
    ]

    for alpha, col, label_prefix in styles:
        k_ba = b_4 * alpha
        r_w = float(Fraction(1) + Fraction(1, 4 * k_ba))
        u_w = float(Fraction(1, 4 * m_4 * k_ba))
        rho_0 = (u_w * u_w) / (r_w ** del_4)
        s_u = u_w / (1.0 - m_4 * u_w)
        pref_base = (r_w * (1.0 + s_u)) ** k_ba

        inv_ratios = []
        tau_dec = []
        tau_sym = []
        for div in divisors:
            rho = rho_0 / div
            inv_ratios.append(div)
            sig_dec = (rho * (r_w ** del_4)) / u_w
            gamma_dec = sig_dec * pref_base
            tau_dec.append(-math.log(gamma_dec))

            sig_sym = math.sqrt(rho * (r_w ** del_4))
            s_sym = sig_sym / (1.0 - m_4 * sig_sym)
            gamma_sym = sig_sym * ((r_w * (1.0 + s_sym)) ** k_ba)
            tau_sym.append(-math.log(gamma_sym))

        ax.semilogx(inv_ratios, tau_dec, "-", color=col, lw=2.1,
                    label=f"Decoupled (Theorem 3.4), {label_prefix}")
        ax.semilogx(inv_ratios, tau_sym, "--", color=col, lw=1.5, alpha=0.8,
                    label=f"Symmetric $u=\\sigma$, {label_prefix}")

    ax.set_xlabel(r"Inverse coupling ratio $\rho_0 / \rho = \beta_0 / \beta$ (deeper strong coupling $\rightarrow$)")
    ax.set_ylabel(r"Certified string tension lower bound $\tau(\beta)$")
    ax.set_title(r"4D $\mathrm{SU}(N_c)$ Volume-Uniform String Tension: Decoupled $\log(1/\beta)$ vs. Symmetric $\frac{1}{2}\log(1/\beta)$")
    ax.grid(True, which="both", ls=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True, framealpha=0.93)

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    fig_dir = root / "figures"
    make_fig1(fig_dir / "fig1_window_gain.pdf")
    make_fig2(fig_dir / "fig2_string_tension_slope.pdf")
    print(f"Generated figures in {fig_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
