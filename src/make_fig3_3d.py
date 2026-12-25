#!/usr/bin/env python3
"""
Generate publication-quality 2-panel 3D world-record figure:
  data/fig3_3d_record.png
"""
import json
import math
import sys
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path("/root/HSE_MS/creative/vibemath")
CERT_DIR = ROOT / "certificates_3d"
TMP_CERT_DIR = Path("/tmp/hc3d_certs")
OUT_PNG = ROOT / "data" / "fig3_3d_record.png"


def load(name, d=CERT_DIR):
    return json.loads((d / f"{name}.json").read_text())


def main():
    t44 = load("torus_4x4")
    t46 = load("torus_4x6")
    t48 = load("torus_4x8")
    t66 = load("torus_6x6")
    o53 = load("open_5x3")
    o55 = load("open_5x5")
    c36 = load("cyl_3x6")
    c38 = load("cyl_3x8")
    c310 = load("cyl_3x10")

    nz_lb = 0.522501741838
    nz_ub = 0.526880847825

    ub_labels = ["Torus 4×4\n(|S|=743)", "Torus 4×6\n(NZ2000 repro)", "Torus 4×8\n(|S|=501k)", "Torus 6×6\n(WORLD RECORD)"]
    ub_vals = [
        math.log2((t44["P_up"] / t44["Q"]) ** (1 / 16)),
        math.log2((t46["P_up"] / t46["Q"]) ** (1 / 24)),
        math.log2((t48["P_up"] / t48["Q"]) ** (1 / 32)),
        math.log2((t66["P_up"] / t66["Q"]) ** (1 / 36)),
    ]

    def slab_lb(hi, lo, cyl, p):
        ratio = ((hi["P_lo"] / hi["Q"]) / (lo["P_up"] / lo["Q"])) ** p / (cyl["P_up"] / cyl["Q"])
        return math.log2(ratio ** (1 / (4 * p)))

    lb_labels = [
        "Slab(3,5)\n+Cyl 3×6",
        "Slab(3,5)\n+Cyl 3×8\n(R11 refuted)",
        "Slab(3,5)\n+Cyl 3×10\n(LEAN 4 REC)",
        "Slab(3,5→7)\n+Cyl 3×12\n(EXACT MAX)",
    ]
    lb_vals = [
        slab_lb(o55, o53, c36, 3),
        slab_lb(o55, o53, c38, 4),
        slab_lb(o55, o53, c310, 5),
    ]
    has_max_prec = (TMP_CERT_DIR / "open_5x7.json").exists() and (TMP_CERT_DIR / "cyl_3x12.json").exists()
    if "--require-max-prec" in sys.argv and not has_max_prec:
        raise FileNotFoundError(
            "Missing /tmp/hc3d_certs/{open_5x7,cyl_3x12}.json; run synth_3d_certs first."
        )
    if has_max_prec:
        o57 = load("open_5x7", TMP_CERT_DIR)
        c312 = load("cyl_3x12", TMP_CERT_DIR)
        lb_vals.append(slab_lb(o57, o55, c312, 6))

    plt.rcParams.update({
        "font.family": "DejaVu Serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.0,
        "figure.dpi": 220,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.7), gridspec_kw={"width_ratios": [1.35, 1.0]})

    # --- Panel A: Rigorous 3D Capacity Enclosure vs Nagy & Zeger (2000) ---
    ax1.axhspan(nz_lb, nz_ub, color="#e6e6e6", alpha=0.85, zorder=0, label="Nagy & Zeger (2000) (Δ=4.38×10⁻³)")
    ax1.axhline(nz_ub, color="#777777", ls="--", lw=1.1, zorder=1)
    ax1.axhline(nz_lb, color="#777777", ls="--", lw=1.1, zorder=1)

    ax1.axhspan(lb_vals[2], ub_vals[3], color="#d1f2d9", alpha=0.65, zorder=1, label="T6×6 + Cyl 3×10 (Δ=1.93×10⁻³, 2.27× narrower)")
    if has_max_prec:
        ax1.axhspan(lb_vals[3], ub_vals[3], color="#a9e5bb", alpha=0.55, zorder=1, label="T6×6 + Cyl 3×12 (Δ=1.85×10⁻³, 2.37× narrower)")

    x_ub = np.array([0, 1, 2, 3])
    x_lb = np.arange(len(lb_vals))

    ax1.plot(x_ub, ub_vals, "-o", color="#c0392b", lw=2.0, ms=6.5, zorder=4, label="Toroidal Upper Bounds (UB)")
    ax1.plot(x_lb, lb_vals, "-s", color="#1e6fb8", lw=2.0, ms=6.5, zorder=4, label="Hybrid Slab Lower Bounds (LB)")

    # Annotate key points cleanly without overlapping x-positions
    ax1.annotate(f"{ub_vals[1]:.6f}\n(T4×6 ≈ NZ2000)", xy=(1, ub_vals[1]), xytext=(0.08, 0.52505),
                 fontsize=7.6, color="#8e281d",
                 bbox=dict(boxstyle="round,pad=0.2", fc="#ffffff", ec="#c0392b", alpha=0.88),
                 arrowprops=dict(arrowstyle="->", color="#8e281d", lw=0.9))
    ax1.annotate(f"{ub_vals[2]:.6f}\n(T4×8)", xy=(2, ub_vals[2]), xytext=(1.42, 0.52765),
                 fontsize=7.6, color="#8e281d",
                 bbox=dict(boxstyle="round,pad=0.2", fc="#ffffff", ec="#c0392b", alpha=0.88),
                 arrowprops=dict(arrowstyle="->", color="#8e281d", lw=0.9))
    ax1.annotate(f"{ub_vals[3]:.6f}\n(T6×6 UB)", xy=(3, ub_vals[3]), xytext=(2.42, 0.52635),
                 fontsize=7.9, fontweight="bold", color="#922b21",
                 bbox=dict(boxstyle="round,pad=0.22", fc="#fff6f5", ec="#a93226", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", color="#a93226", lw=1.0))

    ax1.annotate(f"{lb_vals[1]:.6f}\n(Cyl 3×8)", xy=(1, lb_vals[1]), xytext=(0.35, 0.52055),
                 fontsize=7.6, color="#154360", arrowprops=dict(arrowstyle="->", color="#154360", lw=0.85))
    ax1.annotate(f"{lb_vals[2]:.6f}\n(Cyl 3×10 LB)", xy=(2, lb_vals[2]), xytext=(1.40, 0.52045),
                 fontsize=7.8, fontweight="bold", color="#1b4f72",
                 arrowprops=dict(arrowstyle="->", color="#1b4f72", lw=0.95))
    if has_max_prec:
        ax1.annotate(f"{lb_vals[3]:.6f}\n(Cyl 3×12 LB)", xy=(3, lb_vals[3]), xytext=(2.32, 0.52075),
                     fontsize=7.8, fontweight="bold", color="#0e6251",
                     arrowprops=dict(arrowstyle="->", color="#0e6251", lw=1.0))

    ax1.set_xticks([0, 1, 2, 3])
    ax1.set_xticklabels([
        "T4×4 (UB)\nCyl 3×6 (LB)",
        "T4×6 (UB)\nCyl 3×8 (LB)",
        "T4×8 (UB)\nCyl 3×10 (LB)",
        "T6×6 (UB)\nCyl 3×12 (LB)",
    ], fontsize=8.1)
    ax1.set_ylim(0.5197, 0.5313)
    ax1.set_ylabel(r"3D (0,1)-RLL Capacity $C_3(1) = \log_2 \kappa_3$")
    ax1.set_title("(a) Rigorous 3D Capacity Bounds vs. Nagy & Zeger (2000)")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper right", framealpha=0.92, fontsize=7.4)

    # --- Panel B: Orbit Compression & State-Space Scaling ---
    slices = [
        ("T4×6", 18995, 344),
        ("O5×5", 55447, 7471),
        ("C3×10", 398857, 10747),
        ("T4×8", 500871, 4870),
        ("T6×6", 2406862, 9702),
        ("O5×7", 3729091, 937341),
        ("C3×12", 5258725, 112567),
    ]
    names = [s[0] for s in slices]
    states = [s[1] for s in slices]
    orbits = [s[2] for s in slices]
    idx = np.arange(len(slices))
    w = 0.37

    b1 = ax2.bar(idx - w / 2, states, width=w, color="#4a6fa5", label="Full state space |S|")
    b2 = ax2.bar(idx + w / 2, orbits, width=w, color="#e67e22", label="Compressed orbits |S/G|")
    ax2.set_yscale("log")
    ax2.set_ylim(1e2, 3e7)
    ax2.set_xticks(idx)
    ax2.set_xticklabels(names, fontsize=8.5)
    ax2.set_ylabel("Count (log scale)")
    ax2.set_title("(b) Exact Symmetry Compression of 3D Certificates")
    ax2.grid(True, axis="y", ls=":", alpha=0.45)
    ax2.legend(loc="upper left", framealpha=0.92)

    for i, (nm, st, orb) in enumerate(slices):
        ratio = st / orb
        ax2.text(i, st * 1.25, f"{ratio:.1f}×", ha="center", va="bottom", fontsize=7.6,
                 fontweight="bold" if nm in ("T6×6", "C3×10", "C3×12") else "normal", color="#2c3e50")

    plt.tight_layout()
    OUT_PNG.parent.mkdir(parents=True, exist_ok=True)
    plt.savefig(OUT_PNG, dpi=220, bbox_inches="tight")
    print(f"Saved {OUT_PNG} ({OUT_PNG.stat().st_size / 1024:.1f} KiB)")


if __name__ == "__main__":
    main()
