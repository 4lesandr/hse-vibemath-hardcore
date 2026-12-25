#!/usr/bin/env python3
"""
One-command full reproduction & verification suite for П.1.3 Vibemathing:
  Phase 1: 2D Hard-Square Entropy Constant kappa_2 (Pure Lean 4 Kernel + Zero-Float Python int)
  Phase 2: 3D Hard-Core / 3D (0,1)-RLL World Record kappa_3 / C_3(1)
           (Two-Tier Lean 4 + Independent Zero-Float C11 u128 & Python int + NC12-NC16)

Usage:
  /root/HSE_MS/.venv/bin/python src/reproduce.py
  python3 src/reproduce.py --skip-synth
  python3 src/reproduce.py --no-lean
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
LEAN_ROOT = ROOT / "lean"
LEAN_BUILD_2D = LEAN_ROOT / "build"
LEAN_BUILD_3D = Path("/tmp/hc3d_lean_build")


def find_lean(explicit: str | None) -> str | None:
    if explicit and Path(explicit).is_file():
        return explicit
    for cand in [
        shutil.which("lean"),
        "/tmp/lean4/lean-4.20.0-linux/bin/lean",
        str(Path.home() / ".elan" / "bin" / "lean"),
    ]:
        if cand and Path(cand).is_file():
            return cand
    return None


def run_step(title: str, cmd: list[str], env: dict | None = None) -> subprocess.CompletedProcess:
    print(f"\n{'=' * 74}\n[STEP] {title}\n{'=' * 74}", flush=True)
    t0 = time.monotonic()
    res = subprocess.run(cmd, env=env, text=True)
    dt = time.monotonic() - t0
    if res.returncode != 0:
        print(f"[FAIL] {title} exited with code {res.returncode} ({dt:.2f}s)")
        sys.exit(res.returncode)
    print(f"[PASS] {title} ({dt:.2f}s)", flush=True)
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-lean", action="store_true", help="Skip Lean 4 verification")
    ap.add_argument("--lean", type=str, default=None, help="Path to lean 4.20+ binary")
    ap.add_argument("--skip-synth", action="store_true", help="Verify existing certificates without regenerating plots/certs")
    args = ap.parse_args()

    t_all = time.monotonic()
    py = sys.executable

    if not args.skip_synth:
        run_step("1a. [2D] Synthesize exact Collatz-Wielandt certificates", [py, str(SRC / "compute_certificates.py")])
        run_step("1b. [2D] Generate 2D publication figures", [py, str(SRC / "generate_plots.py")])
        synth_3d_bin = Path("/tmp/hc3d_synth")
        run_step(
            "1c. [3D] Compile 3D certificate synthesizer (synth_3d_certs.c)",
            ["gcc", "-O3", "-Wall", "-Wextra", str(SRC / "synth_3d_certs.c"), "-lm", "-o", str(synth_3d_bin)],
        )
        Path("/tmp/hc3d_certs").mkdir(parents=True, exist_ok=True)
        run_step("1d. [3D] Synthesize 3D certificates (12 permanent + 2 max-prec in /tmp)", [str(synth_3d_bin)])
        run_step("1e. [3D] Generate 3D figure (fig3_3d_record.png)", [py, str(SRC / "make_fig3_3d.py"), "--require-max-prec"])

    run_step("2a. [2D] Independent zero-float verifier + AST audit + NC1-NC11", [py, str(SRC / "verify_independent.py")])
    v3d_cmd = [py, str(SRC / "verify_3d_independent.py")]
    if not args.skip_synth:
        v3d_cmd.append("--require-max-prec")
    run_step("2b. [3D] Independent zero-float C11 u128 & Python verifier + NC12-NC16", v3d_cmd)

    if not args.no_lean:
        lean_bin = find_lean(args.lean)
        if not lean_bin:
            print(
                "\n[FAIL] `lean` binary not found on PATH, /tmp/lean4, or ~/.elan.\n"
                "       Install Lean 4.20+, pass --lean /path/to/lean, or pass --no-lean "
                "to run only the Python/C11 zero-float verification."
            )
            sys.exit(1)
        else:
            leanc_bin = str(Path(lean_bin).parent / "leanc")
            print(f"\nUsing Lean binary: {lean_bin}")
            subprocess.run([lean_bin, "--version"], check=True)

            # --- Phase 1: 2D Pure-Kernel Lean 4 ---
            (LEAN_BUILD_2D / "HardSquare").mkdir(parents=True, exist_ok=True)
            env2d = dict(os.environ)
            env2d["LEAN_PATH"] = str(LEAN_BUILD_2D)
            for mod in ["LinAlg", "Grid", "Bounds", "TreeCert", "CertOpen11", "CertOpen13", "CertPer16", "Main"]:
                src_file = LEAN_ROOT / "HardSquare" / f"{mod}.lean"
                if not src_file.exists():
                    continue
                out_olean = LEAN_BUILD_2D / "HardSquare" / f"{mod}.olean"
                run_step(
                    f"3a. [2D Pure Kernel] Lean 4 check: HardSquare.{mod}",
                    [lean_bin, "-o", str(out_olean), str(src_file)],
                    env=env2d,
                )

            # --- Phase 2: 3D Two-Tier Lean 4 (build artifacts in /tmp to preserve root disk) ---
            (LEAN_BUILD_3D / "HardCube3D").mkdir(parents=True, exist_ok=True)
            env3d = dict(os.environ)
            env3d["LEAN_PATH"] = f"{LEAN_BUILD_2D}:{LEAN_BUILD_3D}"

            # Tier 1: Pure-Kernel modules + C codegen for fast native_decide dynlib
            run_step(
                "3b. [3D Tier 1] Codegen HardSquare.LinAlg C for dynlib",
                [lean_bin, "-R", str(LEAN_ROOT), "-c", str(LEAN_BUILD_3D / "LinAlg.c"), str(LEAN_ROOT / "HardSquare" / "LinAlg.lean")],
                env=env3d,
            )
            for mod in ["Grid3D", "Bounds3D", "BitmaskDP", "Certs3D"]:
                src_file = LEAN_ROOT / "HardCube3D" / f"{mod}.lean"
                out_olean = LEAN_BUILD_3D / "HardCube3D" / f"{mod}.olean"
                out_c = LEAN_BUILD_3D / f"{mod}.c"
                run_step(
                    f"3c. [3D Tier 1 Pure Kernel] Lean 4 check: HardCube3D.{mod}",
                    [lean_bin, "-R", str(LEAN_ROOT), "-o", str(out_olean), "-c", str(out_c), str(src_file)],
                    env=env3d,
                )
            run_step(
                "3d. [3D Tier 1 Pure Kernel] Lean 4 check: HardCube3D.PureKernel3D (ZERO native_decide)",
                [lean_bin, "-R", str(LEAN_ROOT), "-o", str(LEAN_BUILD_3D / "HardCube3D" / "PureKernel3D.olean"),
                 str(LEAN_ROOT / "HardCube3D" / "PureKernel3D.lean")],
                env=env3d,
            )
            # Build exported native dynlib for fast Tier 2 native_decide evaluation
            dynlib = LEAN_BUILD_3D / "libhc3d.so"
            run_step(
                "3e. [3D Tier 2] Compile native dynlib for Lean 4 DP evaluator",
                [leanc_bin, "-shared", "-O3", "-fPIC", "-DLEAN_EXPORTING",
                 str(LEAN_BUILD_3D / "LinAlg.c"), str(LEAN_BUILD_3D / "Grid3D.c"),
                 str(LEAN_BUILD_3D / "Bounds3D.c"), str(LEAN_BUILD_3D / "BitmaskDP.c"),
                 str(LEAN_BUILD_3D / "Certs3D.c"), "-o", str(dynlib)],
                env=env3d,
            )
            run_step(
                "3f. [3D Tier 2 World Record] Lean 4 check: HardCube3D.Main3D",
                [lean_bin, "-R", str(LEAN_ROOT), f"--load-dynlib={dynlib}",
                 "-o", str(LEAN_BUILD_3D / "HardCube3D" / "Main3D.olean"),
                 str(LEAN_ROOT / "HardCube3D" / "Main3D.lean")],
                env=env3d,
            )

    status = (
        "PYTHON + C11 ZERO-FLOAT STEPS PASSED (Lean 4 skipped via --no-lean)"
        if args.no_lean
        else "ALL 2D + 3D REPRODUCTION & LEAN 4 STEPS PASSED"
    )
    print(f"\n{'=' * 74}\n{status} IN {time.monotonic() - t_all:.2f}s.\n{'=' * 74}")


if __name__ == "__main__":
    main()
