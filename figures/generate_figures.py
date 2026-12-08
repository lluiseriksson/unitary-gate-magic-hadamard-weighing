#!/usr/bin/env python3
"""Generate 3 publication-grade 300-DPI STIX figures for Cycle #21."""
from __future__ import annotations

import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap

plt.rcParams.update({
    "mathtext.fontset": "stix",
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif"],
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.2,
    "ytick.labelsize": 9.2,
    "axes.linewidth": 0.9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "savefig.bbox": "tight",
})

OUT = Path(__file__).resolve().parent


def make_fig1():
    """Fig 1: Left: SO(3) quaternionic landscape on boundary simplex a=0;
    Right: Universal O(N) l4-gap hierarchy (Mirsky lower bounds vs combinatorial designs)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.4, 4.8), gridspec_kw={"width_ratios": [1.08, 1.0], "wspace": 0.40})

    # --- Panel A: Ternary simplex a = 0 (b + c + d = 1) ---
    # Vertices in 2D equilateral triangle: (b=1)->(0,0), (c=1)->(1,0), (d=1)->(0.5, sqrt(3)/2)
    h = math.sqrt(3.0) / 2.0
    n_grid = 260
    xs = np.linspace(0.0, 1.0, n_grid)
    ys = np.linspace(0.0, h, n_grid)
    XX, YY = np.meshgrid(xs, ys)
    # Barycentric coordinates: d = y / h, c = x - 0.5*d, b = 1 - c - d
    dd = YY / h
    cc = XX - 0.5 * dd
    bb = 1.0 - cc - dd
    mask = (bb >= -1e-6) & (cc >= -1e-6) & (dd >= -1e-6)
    bb_c = np.clip(bb, 0.0, 1.0)
    cc_c = np.clip(cc, 0.0, 1.0)
    dd_c = np.clip(dd, 0.0, 1.0)
    e2 = bb_c * cc_c + cc_c * dd_c + dd_c * bb_c
    e3 = bb_c * cc_c * dd_c
    F = 3.0 - 16.0 * e2 + 64.0 * (e2 ** 2) - 96.0 * e3
    F_masked = np.ma.array(F, mask=~mask)

    levels = np.linspace(11.0 / 9.0, 3.0, 22)
    cf = ax1.contourf(XX, YY, F_masked, levels=levels, cmap="viridis_r", extend="max")
    ax1.contour(XX, YY, F_masked, levels=[11/9 + 0.01, 1.35, 1.6, 2.0, 2.5], colors="white", linewidths=0.7, alpha=0.7)
    # Triangle border
    ax1.plot([0, 1, 0.5, 0], [0, 0, h, 0], "k-", lw=1.4)

    def bary_to_xy(b, c, d):
        return (c + 0.5 * d, d * h)

    # Mark Orbit 1 center (1/3, 1/3, 1/3)
    cx, cy = bary_to_xy(1/3, 1/3, 1/3)
    ax1.scatter([cx], [cy], s=95, marker="*", color="#ffdd33", edgecolor="black", lw=0.8, zorder=6,
                label=r"Orbit 1: $(0,\frac{1}{3},\frac{1}{3},\frac{1}{3})$ ($11/9$)")
    # Mark Orbit 2 (3 permutations of (1/6, 1/6, 2/3))
    o2_pts = [bary_to_xy(1/6, 1/6, 2/3), bary_to_xy(1/6, 2/3, 1/6), bary_to_xy(2/3, 1/6, 1/6)]
    ax1.scatter([p[0] for p in o2_pts], [p[1] for p in o2_pts], s=55, marker="D", color="#ff5733",
                edgecolor="black", lw=0.8, zorder=6, label=r"Orbit 2: $(0,\frac{1}{6},\frac{1}{6},\frac{2}{3})$ ($11/9$)")
    # Mark T-gate midpoint on edge: (0.5, 0.5, 0) has e2=1/4 -> F = 3 - 4 + 4 = 3 (Clifford!)
    # Wait: T-gate has (cos^2(pi/8), sin^2(pi/8), 0) = ((2+sqrt(2))/4, (2-sqrt(2))/4, 0) -> e2 = 1/8 -> F = 2!
    t1 = (2 + math.sqrt(2)) / 4.0
    t2 = (2 - math.sqrt(2)) / 4.0
    tx, ty = bary_to_xy(t1, t2, 0.0)
    ax1.scatter([tx], [ty], s=60, marker="s", color="#38bdf8", edgecolor="black", lw=0.8, zorder=6,
                label=r"$T$-gate edge point ($2$)")

    ax1.text(-0.04, -0.055, r"$x^2=1$", ha="center", fontsize=9.5)
    ax1.text(1.04, -0.055, r"$y^2=1$", ha="center", fontsize=9.5)
    ax1.text(0.5, h + 0.035, r"$z^2=1$", ha="center", fontsize=9.5)
    cbar = fig.colorbar(cf, ax=ax1, fraction=0.044, pad=0.02)
    cbar.set_label(r"$\|O(q)\|_4^4$", fontsize=9.8, labelpad=4)
    ax1.set_xlim(-0.09, 1.09)
    ax1.set_ylim(-0.09, h + 0.11)
    ax1.set_aspect("equal")
    ax1.axis("off")
    ax1.set_title(r"(a) $\mathrm{SO}(3)$ Quaternionic Landscape on $w=0$ Slice", pad=10)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8.0)

    # --- Panel B: Universal O(N) l4-gap ||O||_4^4 - 1 vs N ---
    Ns_odd = np.array([3, 5, 7, 9, 11, 13, 15], dtype=float)
    Ns_2m4 = np.array([6, 10, 14], dtype=float)
    Ns_cont = np.linspace(3.0, 15.5, 200)
    lb_odd = ((np.sqrt(1.0 + np.sqrt(1.0 - 1.0 / Ns_cont)) - 1.0) ** 2) / Ns_cont
    lb_2m4 = ((np.sqrt(1.0 + np.sqrt(2.0 * (1.0 - 2.0 / Ns_cont))) - 1.0) ** 2) / Ns_cont

    # Exact design upper bounds
    h2d_N = np.array([3, 7, 11, 15], dtype=float)
    h2d_s = np.sqrt((h2d_N + 1.0) / 4.0)
    h2d_gap = 2.0 * (2.0 * h2d_s**2 - 1.0) / (h2d_s**2 * (2.0 * h2d_s + 1.0) ** 2)

    conf_N = np.array([6, 10, 14], dtype=float)
    conf_gap = 1.0 / (conf_N - 1.0)

    # Riemannian empirical minima from Phase B (exact or tight upper bounds)
    riem_N = np.array([3, 5, 6, 7, 9, 10, 11, 13, 14, 15], dtype=float)
    riem_gap = np.array([
        2/9, 4/25, 1/5, (76 - 12*math.sqrt(2))/49 - 1.0,
        0.1734148364, 1/9, 0.1495260819, (317 - 80*math.sqrt(3))/169 - 1.0,
        1/13, 0.1100677939,
    ])

    ax2.plot(Ns_cont, lb_odd, color="#1d4ed8", lw=2.0, linestyle="-",
             label=r"Mirsky parity LB (odd $N$)")
    ax2.plot(Ns_cont, lb_2m4, color="#0d9488", lw=1.8, linestyle="--",
             label=r"Mirsky–Mantel LB ($N \equiv 2\;\mathrm{mod}\;4$)")
    ax2.plot(h2d_N, h2d_gap, "o-", color="#dc2626", lw=1.6, ms=6.5,
             label=r"Hadamard 2-designs $(4s^2{-}1, 2s^2{-}1, s^2{-}1)$")
    ax2.plot(conf_N, conf_gap, "s-", color="#d97706", lw=1.6, ms=6.0,
             label=r"Conference matrices $C_N$: $1/(N{-}1)$")
    ax2.scatter([5, 13], [4/25, (317 - 80*math.sqrt(3))/169 - 1.0], s=75, marker="^",
                color="#7c3aed", edgecolor="black", lw=0.7, zorder=6,
                label=r"Householder $N=5$ & $\mathrm{PG}(2,3)$ $N=13$")
    ax2.scatter(riem_N, riem_gap, s=36, marker="x", color="black", lw=1.3, zorder=7,
                label=r"Riemannian $O(N)$ search")

    # Shade Hadamard zero-gap dimensions N = 4, 8, 12
    for nh in (4, 8, 12):
        ax2.axvline(nh, color="#94a3b8", ls=":", lw=0.9, alpha=0.8)
        ax2.text(nh, 0.004, f"$H_{{{nh}}}$", ha="center", va="bottom", fontsize=8.0, color="#475569",
                 bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.85))

    ax2.set_xlabel(r"Orthogonal matrix order $N$")
    ax2.set_ylabel(r"$\ell^4$-flatness gap $\min_{O \in O(N)} \|O\|_4^4 - 1$")
    ax2.set_xlim(2.5, 15.6)
    ax2.set_ylim(0.0, 0.275)
    ax2.grid(True, alpha=0.25)
    ax2.set_title(r"(b) Hadamard-Parity Gap Hierarchy in $O(N)$ ($N \equiv 1, 2, 3\;\mathrm{mod}\;4$)", pad=10)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=7.6)

    fig.savefig(OUT / "fig1_so3_landscape_and_ort_hierarchy.png")
    plt.close(fig)


def make_fig2():
    """Fig 2: Left: Exact 15x15 weighing matrix W_{15,9} = 3 R_{U_{15,9}};
    Right: Exact multi-qubit unitary gate-magic hierarchy & superadditive surplus."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 5.0), gridspec_kw={"width_ratios": [1.05, 1.15], "wspace": 0.30})

    # --- Panel A: Exact W_{15,9} matrix ---
    W = np.array([
        [ 1,  1,  1,  0,  0,  1, -1,  0,  0,  1, -1,  0,  0,  1, -1],
        [ 1,  1,  1,  0, -1,  0,  1,  0, -1,  0,  1,  0, -1,  0,  1],
        [ 1,  1,  1,  0,  1, -1,  0,  0,  1, -1,  0,  0,  1, -1,  0],
        [ 0,  0,  0,  1,  1,  1,  1,  1,  0,  0,  0,  1, -1, -1, -1],
        [ 0,  1, -1,  1,  1,  0,  0,  0, -1,  1,  1, -1,  1,  0,  0],
        [-1,  0,  1,  1,  0,  1,  0,  0,  1, -1,  1, -1,  0,  1,  0],
        [ 1, -1,  0,  1,  0,  0,  1,  0,  1,  1, -1, -1,  0,  0,  1],
        [ 0,  0,  0,  1, -1, -1, -1,  1,  1,  1,  1,  1,  0,  0,  0],
        [ 0,  1, -1, -1,  1,  0,  0,  1,  1,  0,  0,  0, -1,  1,  1],
        [-1,  0,  1, -1,  0,  1,  0,  1,  0,  1,  0,  0,  1, -1,  1],
        [ 1, -1,  0, -1,  0,  0,  1,  1,  0,  0,  1,  0,  1,  1, -1],
        [ 0,  0,  0,  1,  0,  0,  0,  1, -1, -1, -1,  1,  1,  1,  1],
        [ 0,  1, -1,  0, -1,  1,  1, -1,  1,  0,  0,  1,  1,  0,  0],
        [-1,  0,  1,  0,  1, -1,  1, -1,  0,  1,  0,  1,  0,  1,  0],
        [ 1, -1,  0,  0,  1,  1, -1, -1,  0,  0,  1,  1,  0,  0,  1],
    ])
    labels = ["IX", "IY", "IZ", "XI", "XX", "XY", "XZ", "YI", "YX", "YY", "YZ", "ZI", "ZX", "ZY", "ZZ"]
    cmap = ListedColormap(["#1e3a8a", "#f8fafc", "#dc2626"])
    im = ax1.imshow(W, cmap=cmap, vmin=-1, vmax=1, interpolation="nearest")
    ax1.set_xticks(range(15))
    ax1.set_yticks(range(15))
    ax1.set_xticklabels(labels, rotation=90, fontsize=8.0)
    ax1.set_yticklabels(labels, fontsize=8.0)
    # Subtle gridlines and block dividers at 2.5, 6.5, 10.5
    ax1.set_xticks(np.arange(-0.5, 15, 1), minor=True)
    ax1.set_yticks(np.arange(-0.5, 15, 1), minor=True)
    ax1.grid(which="minor", color="#cbd5e1", lw=0.5)
    for b in (2.5, 6.5, 10.5):
        ax1.axhline(b, color="#0f172a", lw=1.3)
        ax1.axvline(b, color="#0f172a", lw=1.3)
    cbar = fig.colorbar(im, ax=ax1, ticks=[-1, 0, 1], fraction=0.046, pad=0.04)
    cbar.ax.set_yticklabels([r"$-1$", r"$0$", r"$+1$"])
    cbar.set_label(r"Entry of $W_{15,9} = 3 R_{U_{15,9}}$", fontsize=9.5)
    ax1.set_title(r"(a) Exact Weighing Matrix $W_{15,9} \in \mathrm{Ad}(\mathrm{SU}(4))$", pad=10)

    # --- Panel B: Multi-qubit Gate Magic M_2(U) = -log_2 Xi_{4^n}(U) hierarchy ---
    groups = ["1 Qubit ($n=1$)", "2 Qubits ($n=2$)", "3 Qubits ($n=3$)"]
    # Entries per group: (name, M2_bits, color, marker)
    data = [
        [
            ("Diagonal ($T$)", -math.log2(3/4), "#64748b", "s"),
            ("Haar avg ($7/10$)", -math.log2(7/10), "#0ea5e9", "o"),
            (r"Exact max $U_\star$ ($5/9$)", -math.log2(5/9), "#dc2626", "*"),
            ("CS ceiling ($2n{-}1$)", 1.0, "#0f172a", "_"),
        ],
        [
            ("Diagonal ($\\mathrm{CS}$)", -math.log2(7/16), "#64748b", "s"),
            (r"Best product $U_\star^{\otimes 2}$", -math.log2(25/81), "#d97706", "^"),
            ("Haar avg ($59/224$)", -math.log2(59/224), "#0ea5e9", "o"),
            (r"Weighing $U_{15,9}$ ($\log_2 6$)", math.log2(6.0), "#dc2626", "*"),
            (r"$\mathrm{PG}(3,2)$ $O(15)$ relax.", -math.log2(107/800), "#7c3aed", "D"),
            ("CS ceiling ($2n{-}1$)", 3.0, "#0f172a", "_"),
        ],
        [
            ("Diagonal (CCZ)", -math.log2(11/32), "#64748b", "s"),
            (r"Best product $U_\star^{\otimes 3}$", -math.log2(125/729), "#d97706", "^"),
            (r"Chain $U_{\mathrm{chain}}^{(3)}$ ($2/27$)", math.log2(27/2), "#dc2626", "*"),
            ("Haar avg ($1763/28160$)", -math.log2(1763/28160), "#0ea5e9", "o"),
            (r"$\mathrm{PG}(5,2)$ $O(63)$ relax.", -math.log2(1327/41472), "#7c3aed", "D"),
            ("CS ceiling ($2n{-}1$)", 5.0, "#0f172a", "_"),
        ],
    ]
    x_pos = np.array([0.0, 1.0, 2.0])
    # Plot crisp horizontal ticks / markers and highlight superadditive surplus arrows
    legend_seen = set()
    for gi, items in enumerate(data):
        for lbl, val, col, mk in items:
            key = (col, mk)
            show_lbl = None
            if mk == "s" and key not in legend_seen:
                show_lbl = "Diagonal benchmark ($T$, CS, CCZ)"
                legend_seen.add(key)
            elif mk == "^" and key not in legend_seen:
                show_lbl = r"Exact product ceiling $U_\star^{\otimes n}$"
                legend_seen.add(key)
            elif mk == "o" and key not in legend_seen:
                show_lbl = r"Haar average $-\log_2 \mathbb{E}[\Xi]$"
                legend_seen.add(key)
            elif mk == "*" and key not in legend_seen:
                show_lbl = r"Exact extremal gates ($U_\star, U_{15,9}, U_{\mathrm{chain}}^{(3)}$)"
                legend_seen.add(key)
            elif mk == "D" and key not in legend_seen:
                show_lbl = r"Hadamard 2-design $O(4^n{-}1)$ relaxation"
                legend_seen.add(key)
            elif mk == "_" and key not in legend_seen:
                show_lbl = r"Naive Cauchy–Schwarz ceiling $2n-1$"
                legend_seen.add(key)
            ms = 115 if mk == "*" else (140 if mk == "_" else 65)
            lw = 2.4 if mk == "_" else 0.8
            if mk == "_":
                ax2.scatter([x_pos[gi]], [val], s=ms, marker=mk, color=col, lw=lw, zorder=6, label=show_lbl)
            else:
                ax2.scatter([x_pos[gi]], [val], s=ms, marker=mk, color=col, edgecolor="black", lw=lw, zorder=6, label=show_lbl)

    # Annotate exact superadditive entangling surpluses at n=2 and n=3!
    m2_prod2 = -math.log2(25/81)
    m2_u159 = math.log2(6.0)
    ax2.annotate("", xy=(1.14, m2_u159), xytext=(1.14, m2_prod2),
                 arrowprops=dict(arrowstyle="<->", color="#dc2626", lw=1.6))
    ax2.text(1.18, 0.5 * (m2_prod2 + m2_u159), r"$+\log_2\frac{50}{27}$" + "\n(+0.889 bits)",
             color="#991b1b", fontsize=8.4, va="center")

    m2_prod3 = -math.log2(125/729)
    m2_ch3 = math.log2(27/2)
    ax2.annotate("", xy=(2.14, m2_ch3), xytext=(2.14, m2_prod3),
                 arrowprops=dict(arrowstyle="<->", color="#dc2626", lw=1.6))
    ax2.text(2.18, 0.5 * (m2_prod3 + m2_ch3), r"$+\log_2\frac{125}{54}$" + "\n(+1.211 bits)",
             color="#991b1b", fontsize=8.4, va="center")

    ax2.set_xticks(x_pos)
    ax2.set_xticklabels(groups, fontsize=10.0)
    ax2.set_ylabel(r"2-Stabilizer Rényi gate magic $M_2(U)$ (bits)")
    ax2.set_xlim(-0.35, 2.75)
    ax2.set_ylim(0.0, 5.45)
    ax2.grid(True, axis="y", alpha=0.25)
    ax2.set_title(r"(b) Multi-Qubit Gate-Magic Hierarchy & Entangling Surplus", pad=10)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.6)

    fig.savefig(OUT / "fig2_weighing_W159_and_gate_hierarchy.png")
    plt.close(fig)


def make_fig3():
    """Fig 3: Left: Exact Weingarten Haar laws, diagonal barrier 2(d-1), depth-2 cubic-QFT & unitary minima;
    Right: Exact O(d^{-4}) Weingarten finite-size excess (exact O(d^{-2}) cancellation!)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.7), gridspec_kw={"wspace": 0.28})

    # --- Panel A: ||R_U||_4^4 across Hilbert-space dimension d ---
    d_cont = np.linspace(2.0, 16.0, 300)
    diag_lb = 2.0 * (d_cont - 1.0)
    d_p_cont = np.linspace(4.0, 16.0, 200)
    wg_pauli = 3.0 + 24.0 / (d_p_cont**2 * (d_p_cont**2 - 9.0))
    d_w_cont = np.linspace(3.0, 16.0, 200)
    wg_wh = 2.0 + 6.0 / (d_w_cont**2 * (d_w_cont**2 - 4.0))
    p_cub = np.array([5, 7, 11, 13], dtype=float)
    cub_l4 = 3.0 - 4.0 / p_cub + 1.0 / (p_cub ** 2)

    ax1.plot(d_cont, diag_lb, color="#475569", lw=1.8, ls="--", label=r"Diagonal barrier $2(d-1)$")
    ax1.scatter([2, 3, 4, 5, 7], [2, 4, 6, 8, 12], s=50, marker="s", color="#475569", edgecolor="black", lw=0.7, zorder=6,
                label=r"Level-3 saturators ($T, T_3, \mathrm{CS}, U_3$)")
    ax1.plot(d_p_cont, wg_pauli, color="#1d4ed8", lw=2.0, label=r"Pauli Haar $3 + \frac{24}{d^2(d^2-9)}$")
    ax1.scatter([2, 4, 8, 16], [9/5, 45/14, 1323/440, 23715/7904], s=42, color="#1d4ed8", zorder=6)
    ax1.plot(d_w_cont, wg_wh, color="#0d9488", lw=2.0, label=r"WH Haar $2 + \frac{6}{d^2(d^2-4)}$")
    ax1.scatter([3, 5, 7, 11], [32/15, 352/175, 1472/735, 9440/4719], s=42, color="#0d9488", zorder=6)
    ax1.plot(p_cub, cub_l4, "D-", color="#d97706", lw=1.6, ms=5.8,
             label=r"Depth-2 cubic-QFT $3 - \frac{4}{p} + \frac{1}{p^2}$")
    # Extremal unitary gates
    ax1.scatter([2, 4], [11/9, 5/3], s=95, marker="*", color="#dc2626", edgecolor="black", lw=0.7, zorder=7,
                label=r"Exact Pauli gates $U_\star$ ($11/9$), $U_{15,9}$ ($5/3$)")
    ax1.scatter([3, 4, 5, 6], [1.22664, 1.38027, 1.42678, 1.49320], s=48, marker="v", color="#9333ea",
                edgecolor="black", lw=0.6, zorder=6, label=r"Riemannian WH $\min_{U\in U(d)}\|R_U\|_4^4$")
    ax1.axhline(1.0, color="black", ls=":", lw=1.1, label=r"Naive flat floor $\|R\|_4^4 = 1$")

    ax1.set_xlabel(r"Hilbert-space dimension $d$")
    ax1.set_ylabel(r"Transfer-matrix $\ell^4$-norm $\|R_U\|_4^4$")
    ax1.set_xlim(1.5, 16.5)
    ax1.set_ylim(0.5, 12.8)
    ax1.grid(True, alpha=0.25)
    ax1.set_title(r"(a) Diagonal Barrier, Depth-2 Cubic-QFT & Weingarten Laws", pad=10)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.5)

    # --- Panel B: Log-log O(d^{-4}) Weingarten finite-size excess vs O(1/N) Hadamard-parity gap ---
    ds_p = np.array([4, 8, 16, 32, 64], dtype=float)
    exc_p = 24.0 / (ds_p**2 * (ds_p**2 - 9.0))
    ds_w = np.array([3, 5, 7, 11, 17, 31, 61], dtype=float)
    exc_w = 6.0 / (ds_w**2 * (ds_w**2 - 4.0))
    d_ref = np.logspace(np.log10(3.0), np.log10(64.0), 100)

    # Hadamard-design gap at N = d^2 - 1 for comparison (scales as O(1/N) = O(d^{-2}))
    ds_hd = np.array([2, 4, 8, 16, 32, 64], dtype=float)
    s_hd = ds_hd / 2.0
    gap_hd = 2.0 * (2.0 * s_hd**2 - 1.0) / (s_hd**2 * (2.0 * s_hd + 1.0) ** 2)

    ax2.loglog(ds_p, exc_p, "o-", color="#1d4ed8", lw=2.0, ms=6.2,
               label=r"Pauli Haar excess $\frac{24}{d^2(d^2-9)} \sim 24 d^{-4}$")
    ax2.loglog(ds_w, exc_w, "s-", color="#0d9488", lw=2.0, ms=5.8,
               label=r"WH Haar excess $\frac{6}{d^2(d^2-4)} \sim 6 d^{-4}$")
    ax2.loglog(ds_hd, gap_hd, "^--", color="#dc2626", lw=1.7, ms=6.0,
               label=r"$\mathrm{PG}(2n{-}1,2)$ $O(d^2{-}1)$ gap $\sim 4 d^{-2}$")
    ax2.loglog(d_ref, 24.0 * d_ref**(-4), color="#93c5fd", ls=":", lw=1.3, label=r"Reference slope $24 d^{-4}$")
    ax2.loglog(d_ref, 4.0 * d_ref**(-2), color="#fca5a5", ls=":", lw=1.3, label=r"Reference slope $4 d^{-2}$")

    from matplotlib.ticker import FixedLocator, FixedFormatter
    ax2.set_xticks([2, 3, 4, 6, 8, 10, 16, 32, 64])
    ax2.get_xaxis().set_major_formatter(FixedFormatter(["2", "3", "4", "6", "8", "10", "16", "32", "64"]))
    ax2.get_xaxis().set_minor_locator(FixedLocator([]))
    ax2.set_xlabel(r"Hilbert-space dimension $d$")
    ax2.set_ylabel(r"Finite-size excess above asymptotic limit")
    ax2.grid(True, which="both", alpha=0.22)
    ax2.set_title(r"(b) Exact $O(d^{-2})$ Cancellation in Weingarten Excess ($O(d^{-4})$)", pad=10)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.94, fontsize=7.6)

    fig.savefig(OUT / "fig3_weingarten_diagonal_and_cubic_qft.png")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated all 3 STIX figures successfully.")
