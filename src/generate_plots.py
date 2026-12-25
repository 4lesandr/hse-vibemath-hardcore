#!/usr/bin/env python3
"""Generate publication-grade figures for the Hard-Square Entropy Constant preprint."""

from __future__ import annotations

import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"

plt.rcParams.update({
    "font.family": "DejaVu Serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
    "figure.dpi": 220,
})


def load_convergence():
    per_ub_w, per_ub_err, per_ub_orb = [], [], []
    per_lb_w, per_lb_err, per_lb_orb = [], [], []
    op_lb_w, op_lb_err, op_lb_orb = [], [], []
    per_states, per_orbs = [], []
    op_states, op_orbs, op_w = [], [], []

    prev_per_orb = None
    prev_op_orb = None
    with open(DATA_DIR / "convergence_bounds.csv") as f:
        for row in csv.DictReader(f):
            w = int(row["width"])
            st = int(row["states"])
            orb = int(row["orbits"])
            if row["family"] == "periodic_even":
                per_states.append(st)
                per_orbs.append(orb)
                per_ub_w.append(w)
                per_ub_err.append(abs(float(row["ub_err"])))
                per_ub_orb.append(orb)
                if row["lb_err"]:
                    per_lb_w.append(w)
                    per_lb_err.append(abs(float(row["lb_err"])))
                    per_lb_orb.append(orb + prev_per_orb)
                prev_per_orb = orb
            else:
                op_w.append(w)
                op_states.append(st)
                op_orbs.append(orb)
                if row["lb_err"]:
                    op_lb_w.append(w)
                    op_lb_err.append(abs(float(row["lb_err"])))
                    op_lb_orb.append(orb + prev_op_orb)
                prev_op_orb = orb
    return {
        "per_ub_w": per_ub_w, "per_ub_err": per_ub_err, "per_ub_orb": per_ub_orb,
        "per_lb_w": per_lb_w, "per_lb_err": per_lb_err, "per_lb_orb": per_lb_orb,
        "op_lb_w": op_lb_w, "op_lb_err": op_lb_err, "op_lb_orb": op_lb_orb,
        "per_states": per_states, "per_orbs": per_orbs,
        "op_w": op_w, "op_states": op_states, "op_orbs": op_orbs,
    }


def make_fig1(d):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))

    # Left panel: error vs strip width
    ax1.semilogy(d["per_ub_w"], d["per_ub_err"], "o-", color="#1f5aa6", lw=2, ms=5.5,
                 label=r"Periodic UB $\Lambda_{2p}^{\mathrm{per}\,1/(2p)}$ ($D_{2p}$)")
    ax1.semilogy(d["per_lb_w"], d["per_lb_err"], "s--", color="#c94a38", lw=1.8, ms=5,
                 label=r"Periodic LB $(\Lambda_{2p}^{\mathrm{per}}/\Lambda_{2p-2}^{\mathrm{per}})^{1/2}$ (LLM Route 1)")
    ax1.semilogy(d["op_lb_w"], d["op_lb_err"], "^-", color="#1b7f4b", lw=2.1, ms=6,
                 label=r"Open LB $(\Lambda_{m}^{\mathrm{open}}/\Lambda_{m-2}^{\mathrm{open}})^{1/2}$ (Hybrid)")
    ax1.axhline(4.67e-4, color="#666666", ls=":", lw=1.2, label="Calkin–Wilf (1998) UB error")
    ax1.axhline(3.00e-7, color="#888888", ls="-.", lw=1.2, label="Calkin–Wilf (1998) LB error")
    ax1.set_xlabel("Strip width $m$ (or $2p$)")
    ax1.set_ylabel(r"Absolute error $|\mathrm{bound} - \kappa|$")
    ax1.set_title("(a) Exponential Convergence vs. Strip Width")
    ax1.set_ylim(2e-15, 3.0)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.6)

    # Right panel: error vs total orbit budget (Pareto frontier)
    ax2.loglog(d["per_ub_orb"], d["per_ub_err"], "o-", color="#1f5aa6", lw=2, ms=5.5,
               label=r"Periodic UB ($D_{2p}$ orbits)")
    ax2.loglog(d["per_lb_orb"], d["per_lb_err"], "s--", color="#c94a38", lw=1.8, ms=5,
               label=r"Periodic LB ($D_{2p-2}+D_{2p}$ orbits)")
    ax2.loglog(d["op_lb_orb"], d["op_lb_err"], "^-", color="#1b7f4b", lw=2.1, ms=6,
               label=r"Open LB ($\mathbb{Z}_2$ orbits, pair $(m-2,m)$)")
    ax2.annotate("Hybrid Open (11,13)\n449 orbits, err = 1.56e-12",
                 xy=(449, 1.56e-12), xytext=(5.5, 8e-14),
                 arrowprops=dict(arrowstyle="->", color="#1b7f4b", lw=1.3),
                 fontsize=8.2, color="#145a32", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#eef9f1", ec="#1b7f4b", alpha=0.92))
    ax2.annotate("Periodic (18,20): 664 orbits\nerr = 8.76e-8 (56,000x worse)",
                 xy=(664, 8.76e-8), xytext=(3.8, 3e-10),
                 arrowprops=dict(arrowstyle="->", color="#c94a38", lw=1.3, connectionstyle="arc3,rad=-0.12"),
                 fontsize=8.0, color="#922b21",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#fdf2f1", ec="#c94a38", alpha=0.92))
    ax2.set_xlabel("Certificate size (total symmetry orbits)")
    ax2.set_ylabel(r"Absolute error $|\mathrm{bound} - \kappa|$")
    ax2.set_title("(b) Accuracy vs. Certificate Complexity")
    ax2.set_ylim(2e-15, 2e-2)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=8.0)

    fig.tight_layout()
    fig.savefig(DATA_DIR / "fig1_convergence.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2(d):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 3.9))

    # Left: State space vs Symmetry-reduced orbits
    ax1.semilogy(d["per_ub_w"], d["per_states"], "o--", color="#8da9d4", lw=1.6, label=r"Full cyclic $|S|=L_{2p}$")
    ax1.semilogy(d["per_ub_w"], d["per_orbs"], "o-", color="#1f5aa6", lw=2.1, label=r"$D_{2p}$-orbits (up to $38.8\times$ smaller)")
    ax1.semilogy(d["op_w"], d["op_states"], "^--", color="#8fd1a9", lw=1.6, label=r"Full open $|S|=F_{m+2}$")
    ax1.semilogy(d["op_w"], d["op_orbs"], "^-", color="#1b7f4b", lw=2.1, label=r"$\mathbb{Z}_2$-orbits ($\approx 2\times$ smaller)")
    ax1.set_xlabel("Strip width $m$ (or $2p$)")
    ax1.set_ylabel("Number of states / orbits")
    ax1.set_title("(a) State-Space Compression via Symmetry")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Right: Spectral projection of T_10^open explaining open-strip superiority
    states = [x for x in range(1 << 10) if (x & (x >> 1)) == 0]
    n = len(states)
    T = np.zeros((n, n), dtype=float)
    for i, s1 in enumerate(states):
        for j, s2 in enumerate(states):
            if (s1 & s2) == 0:
                T[i, j] = 1.0
    evals, evecs = np.linalg.eigh(T)
    order = np.argsort(-np.abs(evals))[:12]
    lam1 = evals[order[0]]
    ratios = np.abs(evals[order]) / lam1
    ones = np.ones(n)
    projs = np.array([(evecs[:, idx] @ ones) ** 2 / n for idx in order])
    # Distinguish reflection-even vs reflection-odd modes
    colors = ["#1f5aa6" if p > 1e-12 else "#c94a38" for p in projs]
    xs = np.arange(len(order))
    bars = ax2.bar(xs, ratios, color=colors, alpha=0.85, edgecolor="#222222", lw=0.6)
    for i, (r, p) in enumerate(zip(ratios, projs)):
        if p < 1e-12:
            ax2.text(i, r + 0.025, r"$\perp \mathbf{1}$", ha="center", va="bottom", fontsize=7.5, color="#922b21", fontweight="bold")
    ax2.set_xticks(xs)
    ax2.set_xticklabels([f"$\\lambda_{{{i+1}}}$" for i in xs])
    ax2.set_ylabel(r"Normalized modulus $|\lambda_k| / \lambda_1$")
    ax2.set_ylim(0, 1.15)
    ax2.set_title(r"(b) Spectrum of $T_{10}^{\mathrm{open}}$: Symmetry-Protected Cancellation")
    from matplotlib.patches import Patch
    ax2.legend(handles=[
        Patch(facecolor="#1f5aa6", edgecolor="#222", label=r"Symmetric mode ($\langle v_k,\mathbf{1}\rangle \neq 0$)"),
        Patch(facecolor="#c94a38", edgecolor="#222", label=r"Antisymmetric mode ($\langle v_k,\mathbf{1}\rangle = 0$; contributes to $\mathrm{Tr}$ only)"),
    ], loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(DATA_DIR / "fig2_compression_spectrum.png", bbox_inches="tight")
    plt.close(fig)


def main():
    d = load_convergence()
    make_fig1(d)
    make_fig2(d)
    print("Generated fig1_convergence.png and fig2_compression_spectrum.png")


if __name__ == "__main__":
    main()
