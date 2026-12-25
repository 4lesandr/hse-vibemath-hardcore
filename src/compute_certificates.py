#!/usr/bin/env python3
"""
Exact synthesis of Collatz-Wielandt certificates and convergence tables
for the 2D Hard-Square Entropy Constant kappa = lim_{N->inf} F(N,N)^(1/N^2).

Note on trust boundary:
  Floating-point eigensolvers (scipy.sparse.linalg.eigsh) are used ONLY as an
  untrusted oracle to propose candidate positive integer eigenvectors v_orb.
  Every exported certificate is strictly verified here (and re-verified by the
  zero-float independent checker verify_independent.py and the Lean 4 kernel)
  using ONLY exact arbitrary-precision Python integers.
"""

from __future__ import annotations

import csv
import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
DATA_DIR = ROOT / "data"
CERT_DIR.mkdir(parents=True, exist_ok=True)
DATA_DIR.mkdir(parents=True, exist_ok=True)

# Reference value from Baxter (1999) / Liang (2025), 35 digits (for error reporting ONLY, never used in proofs)
KAPPA_REF = 1.5030480824753322643220663294755537


def gen_open_states(m: int) -> List[int]:
    """All valid independent-set bitmasks on P_m (length m, no adjacent 1s)."""
    if m == 0:
        return [0]
    arr = [0, 1]
    for _ in range(m - 1):
        nxt = []
        for x in arr:
            nxt.append(x << 1)
            if (x & 1) == 0:
                nxt.append((x << 1) | 1)
        arr = nxt
    return arr


def gen_cyclic_states(m: int) -> List[int]:
    """All valid independent-set bitmasks on C_m (m >= 2, no adjacent 1s mod m)."""
    if m < 2:
        raise ValueError("m must be >= 2 for C_m")
    if m == 2:
        return [0, 1, 2]
    res = gen_open_states(m - 1)  # MSB = 0
    for x in gen_open_states(m - 3):  # MSB = 1 => bit m-2 = 0 and bit 0 = 0
        res.append((1 << (m - 1)) | (x << 1))
    return res


def reverse_bits(x: int, m: int) -> int:
    y = 0
    for i in range(m):
        if (x >> i) & 1:
            y |= 1 << (m - 1 - i)
    return y


def dihedral_orbits(m: int, states: List[int]) -> Tuple[List[List[int]], Dict[int, int]]:
    """Partition cyclic states of C_m into D_m orbits (rotations + reflections)."""
    mask_all = (1 << m) - 1
    rev_cache = {s: reverse_bits(s, m) for s in states}
    s2o: Dict[int, int] = {}
    orbits: List[List[int]] = []
    for s in states:
        if s in s2o:
            continue
        orb = set()
        x = s
        for _ in range(m):
            orb.add(x)
            orb.add(rev_cache[x])
            x = ((x << 1) | (x >> (m - 1))) & mask_all
        oid = len(orbits)
        ol = sorted(orb)
        orbits.append(ol)
        for y in ol:
            s2o[y] = oid
    return orbits, s2o


def reflection_orbits(m: int, states: List[int]) -> Tuple[List[List[int]], Dict[int, int]]:
    """Partition open states of P_m into Z_2 reflection orbits."""
    s2o: Dict[int, int] = {}
    orbits: List[List[int]] = []
    for s in states:
        if s in s2o:
            continue
        r = reverse_bits(s, m)
        ol = sorted({s, r})
        oid = len(orbits)
        orbits.append(ol)
        for y in ol:
            s2o[y] = oid
    return orbits, s2o


def build_quotient_matrix(
    states: List[int], orbits: List[List[int]], s2o: Dict[int, int]
) -> List[List[Tuple[int, int]]]:
    """
    Build exact integer sparse quotient matrix Q_adj[i] = [(j, mult), ...]
    where mult = #{y in O_j : (rep_i & y) == 0}.
    """
    st_arr = np.array(states, dtype=np.int32)
    o_arr = np.array([s2o[s] for s in states], dtype=np.int32)
    adj: List[List[Tuple[int, int]]] = []
    for orb in orbits:
        rep = orb[0]
        compat = (st_arr & rep) == 0
        js = o_arr[compat]
        uniq, cnts = np.unique(js, return_counts=True)
        adj.append([(int(j), int(c)) for j, c in zip(uniq, cnts)])
    return adj


def perron_eigenvector_quotient(
    orbits: List[List[int]], adj: List[List[Tuple[int, int]]]
) -> Tuple[float, np.ndarray]:
    """
    Compute principal eigenvalue & positive right eigenvector of Q_adj
    using symmetrized matrix S_{ij} = sqrt(|O_i|/|O_j|) * Q_{ij}.
    If S u = lam u, then v_i = u_i / sqrt(|O_i|) satisfies Q v = lam v!
    """
    k = len(orbits)
    sizes = np.array([len(o) for o in orbits], dtype=np.float64)
    rows, cols, vals = [], [], []
    for i, row in enumerate(adj):
        si = math.sqrt(sizes[i])
        for j, c in row:
            rows.append(i)
            cols.append(j)
            vals.append(c * si / math.sqrt(sizes[j]))
    S = csr_matrix((vals, (rows, cols)), shape=(k, k))
    evals, evecs = eigsh(S, k=1, which="LA", tol=1e-15, maxiter=5000)
    lam = float(evals[0])
    u = evecs[:, 0]
    if u[0] < 0:
        u = -u
    v = u / np.sqrt(sizes)
    assert np.all(v > 0), "Perron eigenvector must be strictly positive"
    return lam, v


def synthesize_cw_certificate(
    orbits: List[List[int]],
    adj: List[List[Tuple[int, int]]],
    v_float: np.ndarray,
    scale: int = 10**12,
) -> Dict:
    """
    Convert floating-point Perron vector into an exact positive integer vector v_int,
    and compute EXACT Collatz-Wielandt rational enclosure:
      min_i (Q v_int)_i / v_int_i  <=  Lambda  <=  max_i (Q v_int)_i / v_int_i.
    """
    vmax = float(np.max(v_float))
    v_int = [max(1, int(round(float(x) / vmax * scale))) for x in v_float]
    assert all(x > 0 for x in v_int)

    # Exact integer matrix-vector product Q * v_int
    Qv = [sum(c * v_int[j] for j, c in row) for row in adj]

    # Exact min and max rational ratios Qv[i] / v_int[i]
    # Find i_min, i_max by exact cross-multiplication
    p_lo, q_lo = Qv[0], v_int[0]
    p_up, q_up = Qv[0], v_int[0]
    for num, den in zip(Qv, v_int):
        if num * q_lo < p_lo * den:
            p_lo, q_lo = num, den
        if num * q_up > p_up * den:
            p_up, q_up = num, den

    # Reduce fractions
    g_lo = math.gcd(p_lo, q_lo)
    p_lo, q_lo = p_lo // g_lo, q_lo // g_lo
    g_up = math.gcd(p_up, q_up)
    p_up, q_up = p_up // g_up, q_up // g_up

    # Exact verification in Python int (sanity check)
    for num, den in zip(Qv, v_int):
        assert q_lo * num >= p_lo * den
        assert q_up * num <= p_up * den

    sizes = [len(o) for o in orbits]
    v_min = min(v_int)
    v_max = max(v_int)
    S_v = sum(sz * vi for sz, vi in zip(sizes, v_int))

    return {
        "n_orbits": len(orbits),
        "n_states": sum(sizes),
        "v_orb": v_int,
        "orbit_reps": [o[0] for o in orbits],
        "orbit_sizes": sizes,
        "v_min": v_min,
        "v_max": v_max,
        "S_v": S_v,
        "P_lo": p_lo,
        "Q_lo": q_lo,
        "P_up": p_up,
        "Q_up": q_up,
        "cw_rel_gap": float(Fraction(p_up, q_up) - Fraction(p_lo, q_lo)) / float(Fraction(p_lo, q_lo)),
    }


def rational_root_upper(P: int, Q: int, power: int, denom: int) -> Tuple[int, int]:
    """
    Find smallest integer A such that (A / denom)^power >= P / Q,
    i.e., Q * A^power >= P * denom^power (exact integer arithmetic).
    """
    # Initial guess via float, then exact adjustment
    est = int(math.floor(((P / Q) ** (1.0 / power)) * denom))
    A = max(1, est - 2)
    rhs = P * (denom**power)
    while Q * (A**power) < rhs:
        A += 1
    assert Q * (A**power) >= rhs
    assert Q * ((A - 1) ** power) < rhs
    return A, denom


def rational_root_lower(P: int, Q: int, power: int, denom: int) -> Tuple[int, int]:
    """
    Find largest integer A such that (A / denom)^power <= P / Q,
    i.e., Q * A^power <= P * denom^power (exact integer arithmetic).
    """
    est = int(math.ceil(((P / Q) ** (1.0 / power)) * denom))
    A = est + 2
    rhs = P * (denom**power)
    while Q * (A**power) > rhs:
        A -= 1
    assert Q * (A**power) <= rhs
    assert Q * ((A + 1) ** power) > rhs
    return A, denom


def exact_grid_counts(max_n: int = 12) -> List[Dict]:
    """Compute exact F(n, n) (OEIS A006506) and Z^cyl(n, n), Z^per(n, n) in pure Python int."""
    rows = []
    for n in range(1, max_n + 1):
        states = gen_open_states(n)
        # Use single-site DP for fast exact column transfer T_n^open * vec!
        # Actually for n <= 12 (|S| <= 377), direct integer matmul via reflection orbits is instantaneous!
        orbits, s2o = reflection_orbits(n, states)
        adj = build_quotient_matrix(states, orbits, s2o)
        sizes = [len(o) for o in orbits]
        # v_0 = 1 on every state => 1 on every orbit
        v = [1] * len(orbits)
        for _ in range(n - 1):
            v = [sum(c * v[j] for j, c in row) for row in adj]
        F_nn = sum(sz * val for sz, val in zip(sizes, v))

        # Z^cyl(n, n) = 1^T (T_n^per)^{n-1} 1 for n >= 2
        Z_cyl = None
        Z_per = None
        if n >= 2:
            cstates = gen_cyclic_states(n)
            corbs, cs2o = dihedral_orbits(n, cstates)
            cadj = build_quotient_matrix(cstates, corbs, cs2o)
            csizes = [len(o) for o in corbs]
            cv = [1] * len(corbs)
            for _ in range(n - 1):
                cv = [sum(c * cv[j] for j, c in row) for row in cadj]
            Z_cyl = sum(sz * val for sz, val in zip(csizes, cv))
            # Z^per(n, n) = Tr((T_n^per)^n) for n <= 10
            if n <= 10:
                k = len(corbs)
                # Compute trace of (T_n^per)^n using orbit-weighted powers of cadj:
                # Wait: (T^n)_{x,x} is constant on each orbit O_i, and (Q^n)_{i,i} sums over all y in O_i, NOT just x!
                # So compute exact trace directly on full cstates (for n<=10, |cstates| <= 123)!
                d = len(cstates)
                # Exact matrix power in Python int
                compat = [[j for j, y in enumerate(cstates) if (x & y) == 0] for x in cstates]
                # M = T^n by repeated vector application to each basis vector (or squaring)
                # Squaring is O(d^3 log n): for d=123, ~123^3 * 4 ~ 7M ops (too slow in pure Python);
                # Better: sum_{i in rep_indices} |O_i| * (T^n e_{rep_i})_{rep_i}! Only k <= 14 reps!
                st_to_idx = {s: idx for idx, s in enumerate(cstates)}
                Z_per = 0
                for orb in corbs:
                    idx0 = st_to_idx[orb[0]]
                    vec = [0] * d
                    vec[idx0] = 1
                    for _ in range(n):
                        vec = [sum(vec[j] for j in compat[i]) for i in range(d)]
                    Z_per += len(orb) * vec[idx0]

        rows.append(
            {
                "n": n,
                "F_nn": F_nn,
                "F_nn_root": F_nn ** (1.0 / (n * n)),
                "Z_cyl_nn": Z_cyl,
                "Z_per_nn": Z_per,
            }
        )
    return rows


def main():
    t0 = time.time()
    print("=== 1. Exact grid counts F(n,n) [OEIS A006506], Z^cyl(n,n), Z^per(n,n) ===")
    grid_rows = exact_grid_counts(12)
    # Verified OEIS A006506 prefix (n=1..7) from oeis.org/A006506:
    oeis_a006506_prefix = [2, 7, 63, 1234, 55447, 5598861, 1280128950]
    with open(DATA_DIR / "exact_grid_counts.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["n", "F_nn", "F_nn_root", "Z_cyl_nn", "Z_per_nn"])
        w.writeheader()
        for r in grid_rows:
            w.writerow(r)
            n = r["n"]
            if n <= len(oeis_a006506_prefix):
                assert r["F_nn"] == oeis_a006506_prefix[n - 1], f"OEIS mismatch at n={n}!"
            print(f"  n={n:2d}: F(n,n)={r['F_nn']}  F^(1/n^2)={r['F_nn_root']:.10f}  Z_cyl={r['Z_cyl_nn']}  Z_per={r['Z_per_nn']}")

    print("\n=== 2. Periodic even-width D_{2p} certificates (2p = 4..22) ===")
    per_certs = {}
    conv_rows = []
    for m in [4, 6, 8, 10, 12, 14, 16, 18, 20, 22]:
        ts = time.time()
        states = gen_cyclic_states(m)
        orbits, s2o = dihedral_orbits(m, states)
        adj = build_quotient_matrix(states, orbits, s2o)
        lam, v_float = perron_eigenvector_quotient(orbits, adj)
        cert = synthesize_cw_certificate(orbits, adj, v_float, scale=10**12)
        cert["kind"] = "periodic_D2p"
        cert["width"] = m
        cert["lambda_float"] = lam
        # Certified rational upper bound on kappa: (A_up / 10^12)^m >= P_up / Q_up
        A_up, B_up = rational_root_upper(cert["P_up"], cert["Q_up"], m, 10**12)
        cert["kappa_ub_num"] = A_up
        cert["kappa_ub_den"] = B_up
        per_certs[m] = cert

        ub_val = A_up / B_up
        ub_err = ub_val - KAPPA_REF
        print(
            f"  2p={m:2d}: |S|={len(states):5d}, orbits={len(orbits):4d}, "
            f"UB={A_up}/{B_up} ({ub_val:.12f}, err={ub_err:+.3e}), "
            f"cw_gap={cert['cw_rel_gap']:.2e} [{time.time()-ts:.2f}s]"
        )

        # Save detailed JSON certificates for key widths
        if m in (14, 16, 18, 20, 22):
            with open(CERT_DIR / f"periodic_ub_{m}.json", "w") as f:
                json.dump(cert, f, indent=2)

        # Periodic lower bound from (m-2, m)
        per_lb_val = None
        per_lb_err = None
        if m - 2 in per_certs:
            c_prev = per_certs[m - 2]
            # kappa^2 >= (P_lo(m)/Q_lo(m)) / (P_up(m-2)/Q_up(m-2))
            num_r = cert["P_lo"] * c_prev["Q_up"]
            den_r = cert["Q_lo"] * c_prev["P_up"]
            A_lo, B_lo = rational_root_lower(num_r, den_r, 2, 10**12)
            per_lb_val = A_lo / B_lo
            per_lb_err = per_lb_val - KAPPA_REF
            if m == 20:
                with open(CERT_DIR / "periodic_lb_18_20.json", "w") as f:
                    json.dump(
                        {
                            "kind": "periodic_lb_pair",
                            "m_low": 18,
                            "m_high": 20,
                            "kappa_lb_num": A_lo,
                            "kappa_lb_den": B_lo,
                            "cert_18_P_up": c_prev["P_up"],
                            "cert_18_Q_up": c_prev["Q_up"],
                            "cert_20_P_lo": cert["P_lo"],
                            "cert_20_Q_lo": cert["Q_lo"],
                        },
                        f,
                        indent=2,
                    )

        conv_rows.append(
            {
                "family": "periodic_even",
                "width": m,
                "states": len(states),
                "orbits": len(orbits),
                "ub": f"{ub_val:.15f}",
                "ub_err": f"{ub_err:.6e}",
                "lb": f"{per_lb_val:.15f}" if per_lb_val else "",
                "lb_err": f"{per_lb_err:.6e}" if per_lb_err else "",
            }
        )

    print("\n=== 3. Open odd-width Z_2 certificates (m = 1, 3, ..., 15) ===")
    open_certs = {}
    for m in [1, 3, 5, 7, 9, 11, 13, 15]:
        ts = time.time()
        states = gen_open_states(m)
        orbits, s2o = reflection_orbits(m, states)
        adj = build_quotient_matrix(states, orbits, s2o)
        if len(orbits) == 1:
            lam, v_float = float(adj[0][0][1]), np.array([1.0])
        elif len(orbits) == 2:
            M = np.zeros((2, 2))
            for i, row in enumerate(adj):
                for j, c in row:
                    M[i, j] = c
            w, vr = np.linalg.eig(M)
            idx = int(np.argmax(np.real(w)))
            lam = float(np.real(w[idx]))
            v_float = np.abs(np.real(vr[:, idx]))
        else:
            lam, v_float = perron_eigenvector_quotient(orbits, adj)
        cert = synthesize_cw_certificate(orbits, adj, v_float, scale=10**14)
        cert["kind"] = "open_Z2"
        cert["width"] = m
        cert["lambda_float"] = lam
        open_certs[m] = cert

        if m in (9, 11, 13, 15):
            with open(CERT_DIR / f"open_strip_{m}.json", "w") as f:
                json.dump(cert, f, indent=2)

        lb_val = None
        lb_err = None
        if m - 2 in open_certs:
            c_prev = open_certs[m - 2]
            num_r = cert["P_lo"] * c_prev["Q_up"]
            den_r = cert["Q_lo"] * c_prev["P_up"]
            A_lo, B_lo = rational_root_lower(num_r, den_r, 2, 10**14)
            lb_val = A_lo / B_lo
            lb_err = lb_val - KAPPA_REF
            print(
                f"  open ({m-2:2d},{m:2d}): |S|=({c_prev['n_states']},{len(states)}), "
                f"orbits=({c_prev['n_orbits']},{len(orbits)}), "
                f"LB={A_lo}/{B_lo} ({lb_val:.14f}, err={lb_err:+.3e}) [{time.time()-ts:.2f}s]"
            )
            if m in (11, 13, 15):
                with open(CERT_DIR / f"open_lb_{m-2}_{m}.json", "w") as f:
                    json.dump(
                        {
                            "kind": "open_lb_pair",
                            "m_low": m - 2,
                            "m_high": m,
                            "kappa_lb_num": A_lo,
                            "kappa_lb_den": B_lo,
                            "low_P_up": c_prev["P_up"],
                            "low_Q_up": c_prev["Q_up"],
                            "high_P_lo": cert["P_lo"],
                            "high_Q_lo": cert["Q_lo"],
                        },
                        f,
                        indent=2,
                    )
        else:
            print(f"  open m={m:2d}: |S|={len(states)}, orbits={len(orbits)}, lam={lam:.12f}")

        conv_rows.append(
            {
                "family": "open_odd",
                "width": m,
                "states": len(states),
                "orbits": len(orbits),
                "ub": "",
                "ub_err": "",
                "lb": f"{lb_val:.15f}" if lb_val else "",
                "lb_err": f"{lb_err:.6e}" if lb_err else "",
            }
        )

    with open(DATA_DIR / "convergence_bounds.csv", "w", newline="") as f:
        w = csv.DictWriter(
            f, fieldnames=["family", "width", "states", "orbits", "ub", "ub_err", "lb", "lb_err"]
        )
        w.writeheader()
        w.writerows(conv_rows)

    print(f"\n=== Done in {time.time()-t0:.2f}s. Best certified hybrid enclosure: ===")
    best_lb = json.loads((CERT_DIR / "open_lb_13_15.json").read_text())
    best_ub = json.loads((CERT_DIR / "periodic_ub_22.json").read_text())
    lb_f = best_lb["kappa_lb_num"] / best_lb["kappa_lb_den"]
    ub_f = best_ub["kappa_ub_num"] / best_ub["kappa_ub_den"]
    print(f"  Hybrid (Open 13/15 + Periodic 22): [{lb_f:.14f}, {ub_f:.12f}], width = {ub_f - lb_f:.3e}")
    lean_lb = json.loads((CERT_DIR / "open_lb_11_13.json").read_text())
    lean_ub = json.loads((CERT_DIR / "periodic_ub_20.json").read_text())
    print(
        f"  Compact (Open 11/13 + Periodic 20): "
        f"[{lean_lb['kappa_lb_num']/lean_lb['kappa_lb_den']:.14f}, "
        f"{lean_ub['kappa_ub_num']/lean_ub['kappa_ub_den']:.12f}], "
        f"width = {lean_ub['kappa_ub_num']/lean_ub['kappa_ub_den'] - lean_lb['kappa_lb_num']/lean_lb['kappa_lb_den']:.3e}"
    )


if __name__ == "__main__":
    main()
