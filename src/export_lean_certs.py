#!/usr/bin/env python3
"""
Export verified JSON Collatz-Wielandt certificates into modular, pure-kernel
Lean 4 files (Init-only, ZERO native_decide, ZERO sorry).

Splitting both the binary trie `BT` and the orbit-representative `BitSet` at
depth `split_depth` keeps each individual `rfl` proof tiny and well within
default recursion/heartbeat budgets while preserving a 100% definitional
(`Bool.and_true`) bridge to `open_cert_up_sound`, `open_cert_lo_sound`, and
`cyclic_cert_up_sound`.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
LEAN_DIR = ROOT / "lean" / "HardSquare"

sys.path.insert(0, str(ROOT / "src"))
import verify_independent as vi


def build_bt_str(m: int, states: List[int], v_full: Dict[int, int], depth: int = 0) -> str:
    if depth == m:
        return f"(BT.leaf {v_full[states[0]]})"
    bit = 1 << depth
    s0 = [s for s in states if (s & bit) == 0]
    s1 = [s for s in states if (s & bit) != 0]
    l = build_bt_str(m, s0, v_full, depth + 1)
    if not s1:
        return f"(BT.only0 {l})"
    r = build_bt_str(m, s1, v_full, depth + 1)
    return f"(BT.both {l} {r})"


def build_bitset_str(m: int, reps: List[int], depth: int = 0) -> str:
    if not reps:
        return "BitSet.empty"
    if depth == m:
        return "BitSet.leaf"
    bit = 1 << depth
    r0 = [r for r in reps if (r & bit) == 0]
    r1 = [r for r in reps if (r & bit) != 0]
    l = build_bitset_str(m, r0, depth + 1)
    r = build_bitset_str(m, r1, depth + 1)
    return f"(BitSet.node {l} {r})"


def split_bt_defs(
    prefix_name: str, m: int, states: List[int], v_full: Dict[int, int], split_depth: int
) -> Tuple[List[Tuple[str, List[bool], str]], str]:
    """
    Return (leaf_subtrees, top_expr) where each entry in `leaf_subtrees` is
    (def_name, path_bits_from_root, bt_expr) at depth `split_depth`.
    """
    subtrees: List[Tuple[str, List[bool], str]] = []

    def rec(sts: List[int], depth: int, path: List[bool]) -> str:
        if depth == split_depth:
            tag = "".join("1" if b else "0" for b in path)
            dname = f"{prefix_name}_sub_{tag}"
            expr = build_bt_str(m, sts, v_full, depth)
            subtrees.append((dname, list(path), expr))
            return dname
        bit = 1 << depth
        s0 = [s for s in sts if (s & bit) == 0]
        s1 = [s for s in sts if (s & bit) != 0]
        l = rec(s0, depth + 1, path + [False])
        if not s1:
            return f"(BT.only0 {l})"
        r = rec(s1, depth + 1, path + [True])
        return f"(BT.both {l} {r})"

    top = rec(states, 0, [])
    return subtrees, top


def split_bitset_defs(
    prefix_name: str, m: int, reps: List[int], split_depth: int
) -> Tuple[List[Tuple[str, List[bool], str]], str]:
    subtrees: List[Tuple[str, List[bool], str]] = []

    def rec(rs: List[int], depth: int, path: List[bool]) -> str:
        if not rs:
            return "BitSet.empty"
        if depth == split_depth:
            tag = "".join("1" if b else "0" for b in path)
            dname = f"{prefix_name}_rep_{tag}"
            expr = build_bitset_str(m, rs, depth)
            subtrees.append((dname, list(path), expr))
            return dname
        bit = 1 << depth
        r0 = [r for r in rs if (r & bit) == 0]
        r1 = [r for r in rs if (r & bit) != 0]
        l = rec(r0, depth + 1, path + [False])
        r = rec(r1, depth + 1, path + [True])
        return f"(BitSet.node {l} {r})"

    top = rec(reps, 0, [])
    return subtrees, top


def lean_rev_path(path: List[bool]) -> str:
    rev = list(reversed(path))
    return "[" + ", ".join("true" if b else "false" for b in rev) + "]"


def export_open_cert(cert_file: Path, mod_name: str, direction: str, split_depth: int = 3) -> None:
    """
    direction = 'up' (upper CW bound on T_m^open) or 'lo' (lower CW bound on T_m^open).
    """
    cert = json.loads(cert_file.read_text())
    m = int(cert["width"])
    reps = [int(x) for x in cert["orbit_reps"]]
    v_orb = [int(x) for x in cert["v_orb"]]
    v_min, v_max, S_v = int(cert["v_min"]), int(cert["v_max"]), int(cert["S_v"])
    P = int(cert["P_up"] if direction == "up" else cert["P_lo"])
    Q = int(cert["Q_up"] if direction == "up" else cert["Q_lo"])

    states = vi.all_open_states(m)
    rep2o = {r: i for i, r in enumerate(reps)}
    v_full = {s: v_orb[rep2o[vi.canonical_reflection(s, m)]] for s in states}

    bt_subs, bt_top = split_bt_defs(f"open{m}", m, states, v_full, split_depth)
    rs_subs, rs_top = split_bitset_defs(f"open{m}", m, reps, split_depth)

    lines = [
        f"/- Auto-generated Pure Lean 4 kernel certificate for Open strip width m = {m} ({direction}).",
        f"   States: {len(states)}, Z2-orbits: {len(reps)}, ZERO native_decide, ZERO sorry. -/",
        "import HardSquare.TreeCert",
        "",
        "namespace HardSquare",
        f"namespace {mod_name}",
        "",
        f"def m : Nat := {m}",
        f"def P : Nat := {P}",
        f"def Q : Nat := {Q}",
        f"def boundVal : Nat := {v_min if direction == 'up' else v_max}",
        f"def S_val : Nat := {S_v}",
        "",
    ]

    for dname, _, expr in bt_subs:
        lines.append(f"def {dname} : BT := {expr}")
    lines.append(f"def tree : BT := {bt_top}")
    lines.append("")

    for dname, _, expr in rs_subs:
        lines.append(f"def {dname} : BitSet := {expr}")
    lines.append(f"def repSet : BitSet := {rs_top}")
    lines.append("")

    # 1. Shape & sumLeaves
    lines.append("theorem hshape : tree.checkOpenShape false m = true := rfl")
    lines.append("theorem hsum : tree.sumLeaves = S_val := rfl")
    lines.append("")

    # 2. Leaf predicate (split by bt_subs)
    if direction == "up":
        pred_code = "(fun y v => Nat.ble boundVal v && (tree.eval y.reverse == v) && (repSet.mem y || repSet.mem y.reverse))"
    else:
        pred_code = "(fun y v => Nat.ble v boundVal && (tree.eval y.reverse == v) && (repSet.mem y || repSet.mem y.reverse))"
    lines.append(f"def leafPred : List Bool → Nat → Bool := {pred_code}")
    leaf_thms = []
    for dname, path, _ in bt_subs:
        tname = f"hleaf_{dname}"
        leaf_thms.append(tname)
        lines.append("set_option maxHeartbeats 2000000 in")
        lines.append(f"theorem {tname} : {dname}.allLeaves leafPred {lean_rev_path(path)} = true := rfl")
    lines.append("theorem hleaves : tree.allLeaves leafPred [] = true := by")
    lines.append(f"  simp only [tree, BT.allLeaves, {', '.join(leaf_thms)}, Bool.and_self, Bool.true_and, Bool.and_true]")
    lines.append("")

    # 3. RepSet CW check (split by rs_subs)
    chk_fn = "checkRepSetUp" if direction == "up" else "checkRepSetLo"
    rep_thms = []
    for dname, path, _ in rs_subs:
        tname = f"hrep_{dname}"
        rep_thms.append(tname)
        lines.append("set_option maxHeartbeats 4000000 in")
        lines.append(f"theorem {tname} : {chk_fn} Q P tree {lean_rev_path(path)} {dname} = true := rfl")
    lines.append(f"theorem hreps : {chk_fn} Q P tree [] repSet = true := by")
    lines.append(f"  simp only [repSet, {chk_fn}, {', '.join(rep_thms)}, Bool.and_self, Bool.true_and, Bool.and_true]")
    lines.append("")

    # 4. Final soundness theorem
    if direction == "up":
        lines.extend([
            "theorem certified :",
            "    (∀ x ∈ openStates m, boundVal ≤ tree.eval x) ∧",
            "    (sumList tree.eval (openStates m) ≤ S_val) ∧",
            "    (∀ x ∈ openStates m, Q * matVecL (openStates m) T_compat tree.eval x ≤ P * tree.eval x) :=",
            "  open_cert_up_sound m Q P boundVal S_val tree repSet hshape (Nat.le_of_eq hsum) hleaves hreps",
        ])
    else:
        lines.extend([
            "theorem certified :",
            "    (∀ x ∈ openStates m, tree.eval x ≤ boundVal) ∧",
            "    (S_val ≤ sumList tree.eval (openStates m)) ∧",
            "    (∀ x ∈ openStates m, P * tree.eval x ≤ Q * matVecL (openStates m) T_compat tree.eval x) :=",
            "  open_cert_lo_sound m Q P boundVal S_val tree repSet hshape (Nat.le_of_eq hsum.symm) hleaves hreps",
        ])

    lines.extend(["", f"end {mod_name}", "end HardSquare", ""])
    out = LEAN_DIR / f"{mod_name}.lean"
    out.write_text("\n".join(lines))
    print(f"Wrote {out} ({len(bt_subs)} tree chunks, {len(rs_subs)} rep chunks)")


def find_dihedral_code(m: int, s: int, rep_set: set) -> int:
    """
    Find minimal witness code = 2*k + doRev such that
    rotN k (if doRev then rev(s) else s) is in rep_set.
    Note: bit 0 is head of List Bool!
    In List Bool, `rot1 (b :: rest) = rest ++ [b]`, which shifts bit i+1 -> bit i, bit 0 -> bit m-1!
    i.e., right cyclic shift on bitmasks: `(x >> 1) | ((x & 1) << (m - 1))`.
    """
    def rot1_mask(x: int) -> int:
        return (x >> 1) | ((x & 1) << (m - 1))

    # Try unreversed first (prefer minimal k!)
    best_code = None
    cur = s
    for k in range(m):
        if cur in rep_set:
            c = 2 * k
            if best_code is None or c < best_code:
                best_code = c
            break
        cur = rot1_mask(cur)
    cur = vi.reverse_bits(s, m)
    for k in range(m):
        if cur in rep_set:
            c = 2 * k + 1
            if best_code is None or c < best_code:
                best_code = c
            break
        cur = rot1_mask(cur)
    assert best_code is not None, f"No dihedral witness for state {s}!"
    return best_code


def export_cyclic_cert(cert_file: Path, mod_name: str, split_depth: int = 4) -> None:
    cert = json.loads(cert_file.read_text())
    m = int(cert["width"])
    reps = [int(x) for x in cert["orbit_reps"]]
    v_orb = [int(x) for x in cert["v_orb"]]
    v_min, S_v = int(cert["v_min"]), int(cert["S_v"])
    P, Q = int(cert["P_up"]), int(cert["Q_up"])

    states = vi.all_cyclic_states(m)
    rep2o = {r: i for i, r in enumerate(reps)}
    rep_set = set(reps)
    v_full = {s: v_orb[rep2o[vi.canonical_dihedral(s, m)]] for s in states}
    w_full = {s: find_dihedral_code(m, s, rep_set) for s in states}

    bt_subs, bt_top = split_bt_defs(f"per{m}", m, states, v_full, split_depth)
    wt_subs, wt_top = split_bt_defs(f"wit{m}", m, states, w_full, split_depth)
    rs_subs, rs_top = split_bitset_defs(f"per{m}", m, reps, split_depth)

    lines = [
        f"/- Auto-generated Pure Lean 4 kernel certificate for Cyclic strip width 2p = {m} (upper bound).",
        f"   States: {len(states)}, D_{m}-orbits: {len(reps)}, ZERO native_decide, ZERO sorry. -/",
        "import HardSquare.TreeCert",
        "",
        "namespace HardSquare",
        f"namespace {mod_name}",
        "",
        f"def p : Nat := {m // 2}",
        f"def m : Nat := {m}",
        f"def P : Nat := {P}",
        f"def Q : Nat := {Q}",
        f"def vMin : Nat := {v_min}",
        f"def S_v : Nat := {S_v}",
        "",
    ]

    for dname, _, expr in bt_subs:
        lines.append(f"def {dname} : BT := {expr}")
    lines.append(f"def tree : BT := {bt_top}")
    lines.append("")

    for dname, _, expr in wt_subs:
        lines.append(f"def {dname} : BT := {expr}")
    lines.append(f"def witTree : BT := {wt_top}")
    lines.append("")

    for dname, _, expr in rs_subs:
        lines.append(f"def {dname} : BitSet := {expr}")
    lines.append(f"def repSet : BitSet := {rs_top}")
    lines.append("")

    lines.append("set_option maxHeartbeats 2000000 in")
    lines.append("theorem hshape : tree.checkCyclicShape m = true := rfl")
    lines.append("set_option maxHeartbeats 2000000 in")
    lines.append("theorem hsum : tree.sumLeaves = S_v := rfl")
    lines.append("")

    lines.append(
        "def leafPred : List Bool → Nat → Nat → Bool :="
        " (fun y v w => Nat.ble vMin v && (tree.eval (rot1 y) == v) && (tree.eval y.reverse == v) && checkDihedralCode repSet w y)"
    )
    leaf_thms = []
    for (dname, path, _), (wname, _, _) in zip(bt_subs, wt_subs):
        tname = f"hleaf_{dname}"
        leaf_thms.append(tname)
        lines.append("set_option maxHeartbeats 4000000 in")
        lines.append(f"theorem {tname} : BT.allLeavesWit leafPred {lean_rev_path(path)} {dname} {wname} = true := rfl")
    lines.append("theorem hleaves : BT.allLeavesWit leafPred [] tree witTree = true := by")
    lines.append(f"  simp only [tree, witTree, BT.allLeavesWit, {', '.join(leaf_thms)}, Bool.and_self, Bool.true_and, Bool.and_true]")
    lines.append("")

    rep_thms = []
    for dname, path, _ in rs_subs:
        tname = f"hrep_{dname}"
        rep_thms.append(tname)
        lines.append("set_option maxHeartbeats 12000000 in")
        lines.append(f"theorem {tname} : checkRepSetUp Q P tree {lean_rev_path(path)} {dname} = true := rfl")
    lines.append("theorem hreps : checkRepSetUp Q P tree [] repSet = true := by")
    lines.append(f"  simp only [repSet, checkRepSetUp, {', '.join(rep_thms)}, Bool.and_self, Bool.true_and, Bool.and_true]")
    lines.append("")

    lines.extend([
        "theorem certified :",
        "    (∀ x ∈ cyclicStates (2 * p), vMin ≤ tree.eval x) ∧",
        "    (sumList tree.eval (cyclicStates (2 * p)) ≤ S_v) ∧",
        "    (∀ x ∈ cyclicStates (2 * p), Q * matVecL (cyclicStates (2 * p)) T_compat tree.eval x ≤ P * tree.eval x) :=",
        "  cyclic_cert_up_wit_sound (2 * p) Q P vMin S_v (by decide) tree witTree repSet hshape (Nat.le_of_eq hsum) hleaves hreps",
        "",
        f"end {mod_name}",
        "end HardSquare",
        "",
    ])
    out = LEAN_DIR / f"{mod_name}.lean"
    out.write_text("\n".join(lines))
    print(f"Wrote {out} ({len(bt_subs)} tree chunks, {len(rs_subs)} rep chunks)")


def main() -> None:
    export_open_cert(CERT_DIR / "open_strip_11.json", "CertOpen11", "up", split_depth=3)
    export_open_cert(CERT_DIR / "open_strip_13.json", "CertOpen13", "lo", split_depth=3)
    export_cyclic_cert(CERT_DIR / "periodic_ub_16.json", "CertPer16", split_depth=4)


if __name__ == "__main__":
    main()
