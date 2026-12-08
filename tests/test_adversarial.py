"""Adversarial test suite for unitary-gate-magic-hadamard-weighing (Cycle #21)."""
from __future__ import annotations

import ast
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import verify_unitary_gate_magic as vmod


def test_c01_through_c16_all_pass():
    checks = [
        vmod.check_c01_ast_purity(),
        vmod.check_c02_so3_quaternionic_identity(),
        vmod.check_c03_sos_certificate_and_three_orbits(),
        vmod.check_c04_one_qubit_magic_reflection(),
        vmod.check_c05_hadamard_2designs_nqubit(),
        vmod.check_c06_conference_matrices_and_householder(),
        vmod.check_c07_projective_planes_fano_and_pg23(),
        vmod.check_c08_two_qubit_U159_unitarity_and_W159(),
        vmod.check_c09_makhlin_clifford_orbit_dichotomy(),
        vmod.check_c10_three_qubit_chain_gate(),
        vmod.check_c11_diagonal_barrier_and_level3_saturators(),
        vmod.check_c12_depth2_cubic_qft_exact(),
        vmod.check_c13_weingarten_haar_exact(),
        vmod.check_c14_mirsky_parity_lower_bound_table(),
        vmod.check_c15_pauli_diagonal_parseval_identity(),
        vmod.check_c16_cross_check_lean_and_summary(),
    ]
    assert len(checks) == 16
    for c in checks:
        assert c["passed"], f"Check failed: {c}"


def test_ast_zero_float_and_div():
    src = (ROOT / "verify_unitary_gate_magic.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)))
        assert not (isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div))


@pytest.mark.parametrize("seed", [1, 2, 3, 4, 5])
def test_adversarial_random_so3_never_below_11_over_9(seed: int):
    rng = np.random.default_rng(seed)
    for _ in range(500):
        q = rng.normal(size=4)
        q /= np.linalg.norm(q)
        w, x, y, z = q
        O = np.array([
            [w*w + x*x - y*y - z*z, 2*(x*y - w*z), 2*(x*z + w*y)],
            [2*(x*y + w*z), w*w - x*x + y*y - z*z, 2*(y*z - w*x)],
            [2*(x*z - w*y), 2*(y*z + w*x), w*w - x*x - y*y + z*z],
        ])
        assert np.allclose(O @ O.T, np.eye(3), atol=1e-12)
        l4 = float(np.sum(O**4))
        assert l4 >= 11.0 / 9.0 - 1e-12


@pytest.mark.parametrize("q_vec", [
    (0.0, 1.0, 1.0, 1.0),
    (0.0, 1.0, 1.0, 2.0),
    (3.0, 1.0, 1.0, 1.0),
])
def test_three_extremal_so3_orbits_hit_exact_11_over_9(q_vec):
    q = np.array(q_vec, dtype=float)
    q /= np.linalg.norm(q)
    w, x, y, z = q
    O = np.array([
        [w*w + x*x - y*y - z*z, 2*(x*y - w*z), 2*(x*z + w*y)],
        [2*(x*y + w*z), w*w - x*x + y*y - z*z, 2*(y*z - w*x)],
        [2*(x*z - w*y), 2*(y*z + w*x), w*w - x*x - y*y + z*z],
    ])
    assert abs(float(np.sum(O**4)) - 11.0 / 9.0) < 1e-13
    assert sorted(np.round(np.abs(O).ravel(), 8)) == [round(1/3, 8)]*3 + [round(2/3, 8)]*6


@pytest.mark.parametrize("N", [3, 5, 6, 7, 9, 10, 11, 13, 14, 15])
def test_adversarial_mirsky_parity_bound_random_orthogonal(N: int):
    rng = np.random.default_rng(100 + N)
    C_N = (1.0 - 1.0 / N) if (N % 2 == 1) else 2.0 * (1.0 - 2.0 / N)
    lb = 1.0 + ((math.sqrt(1.0 + math.sqrt(C_N)) - 1.0) ** 2) / N
    for _ in range(100):
        A = rng.normal(size=(N, N))
        O, _ = np.linalg.qr(A)
        assert float(np.sum(O**4)) >= lb - 1e-12


@pytest.mark.parametrize("N,expected", [
    (3, 11.0 / 9.0),
    (5, 29.0 / 25.0),
    (6, 6.0 / 5.0),
    (7, (76.0 - 12.0 * math.sqrt(2.0)) / 49.0),
    (10, 10.0 / 9.0),
    (11, (493.0 - 40.0 * math.sqrt(3.0)) / 363.0),
    (13, (317.0 - 80.0 * math.sqrt(3.0)) / 169.0),
    (14, 14.0 / 13.0),
    (15, 57.0 / 50.0),
])
def test_mirsky_lower_bound_strictly_below_design_upper_bounds(N: int, expected: float):
    C_N = (1.0 - 1.0 / N) if (N % 2 == 1) else 2.0 * (1.0 - 2.0 / N)
    lb = 1.0 + ((math.sqrt(1.0 + math.sqrt(C_N)) - 1.0) ** 2) / N
    assert 1.0 < lb < expected


def test_adversarial_diagonal_gate_barrier_random_phases():
    rng = np.random.default_rng(42)
    for d in (2, 3, 4, 5, 7):
        om = np.exp(2j * np.pi / d)
        X = np.roll(np.eye(d, dtype=complex), 1, axis=0)
        Z = np.diag([om**k for k in range(d)])
        ops = np.array([np.linalg.matrix_power(X, a) @ np.linalg.matrix_power(Z, b)
                        for a in range(d) for b in range(d) if not (a == 0 and b == 0)])
        ops_dag = np.conj(np.swapaxes(ops, 1, 2))
        for _ in range(25):
            U = np.diag(np.exp(1j * rng.uniform(-np.pi, np.pi, size=d)))
            UP = np.einsum("ij,pjk->pik", U, ops)
            UPUd = np.einsum("pik,lk->pil", UP, np.conj(U))
            R = np.einsum("pil,qli->pq", UPUd, ops_dag) / d
            l4 = float(np.sum((R.real**2 + R.imag**2) ** 2))
            assert l4 >= 2.0 * (d - 1) - 1e-10


def test_adversarial_depth2_cubic_qft_exact_primes():
    for p in (5, 7, 11, 13):
        om = np.exp(2j * np.pi / p)
        U3 = np.diag([om ** ((x**3) % p) for x in range(p)])
        F = np.array([[om ** ((j * k) % p) for k in range(p)] for j in range(p)], dtype=complex) / math.sqrt(p)
        G2 = U3 @ F @ U3
        X = np.roll(np.eye(p, dtype=complex), 1, axis=0)
        Z = np.diag([om**k for k in range(p)])
        ops = np.array([np.linalg.matrix_power(X, a) @ np.linalg.matrix_power(Z, b)
                        for a in range(p) for b in range(p) if not (a == 0 and b == 0)])
        ops_dag = np.conj(np.swapaxes(ops, 1, 2))
        UP = np.einsum("ij,pjk->pik", G2, ops)
        UPUd = np.einsum("pik,lk->pil", UP, np.conj(G2))
        R = np.einsum("pil,qli->pq", UPUd, ops_dag) / p
        l4 = float(np.sum((R.real**2 + R.imag**2) ** 2))
        expected = 3.0 - 4.0 / p + 1.0 / (p * p)
        assert abs(l4 - expected) < 1e-10


def test_adversarial_U159_exponential_factorization_matches_closed_form():
    I2 = np.eye(2, dtype=complex)
    SX = np.array([[0, 1], [1, 0]], dtype=complex)
    SY = np.array([[0, -1j], [1j, 0]], dtype=complex)
    SZ = np.array([[1, 0], [0, -1]], dtype=complex)
    S = SX + SY + SZ
    U_star = S / math.sqrt(3.0)
    U_closed = (3 * np.kron(I2, I2) + np.kron(I2, S) + 1j * np.kron(S, I2 - S)) / (2 * math.sqrt(6.0))
    from scipy.linalg import expm
    # Compare up to global phase with exp(i pi/6 (I x U_*) + i pi/4 (U_* x I) ... )
    # Exact spectral check: on I x P_+ (U_* = +1): (3+sqrt3)/(2sqrt6) I + i (sqrt3 - 3)/(2sqrt6) U_* = exp(-i pi/12 U_*)
    # Wait: on I x P_- (U_* = -1): (3-sqrt3)/(2sqrt6) I + i (sqrt3 + 3)/(2sqrt6) U_* = exp(+i 5pi/12 U_*)
    # Notice: -pi/12 = pi/6 - pi/4, +5pi/12 = pi/6 + pi/4 -> exp(i pi/6 (U_* x I) - i pi/4 (U_* x U_*))!
    U_exp = expm(1j * (math.pi / 6.0) * np.kron(U_star, I2) - 1j * (math.pi / 4.0) * np.kron(U_star, U_star))
    # Check they coincide up to global phase (or exact equality!)
    overlap = abs(np.trace(U_closed.conj().T @ U_exp)) / 4.0
    assert abs(overlap - 1.0) < 1e-12


def test_adversarial_weingarten_monte_carlo_sanity():
    rng = np.random.default_rng(2026)
    # Check d=2 Pauli Haar mean 9/5 = 1.8 and d=3 WH Haar mean 32/15 = 2.1333
    I2 = np.eye(2, dtype=complex)
    P1 = np.array([
        [[0, 1], [1, 0]],
        [[0, -1j], [1j, 0]],
        [[1, 0], [0, -1]],
    ], dtype=complex)
    vals2 = []
    for _ in range(1500):
        A = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        Q, Rmat = np.linalg.qr(A)
        d_ph = np.diag(Rmat)
        Q = Q @ np.diag(d_ph / np.abs(d_ph))
        UP = np.einsum("ij,pjk,lk->pil", Q, P1, np.conj(Q))
        R = np.real(np.einsum("pil,qli->pq", UP, P1) / 2.0)
        vals2.append(float(np.sum(R**4)))
    assert abs(np.mean(vals2) - 1.8) < 0.04


def test_lean_file_has_zero_sorry_and_all_32_axiom_audits():
    lean_text = (ROOT / "lean" / "UnitaryGateMagicHadamard.lean").read_text(encoding="utf-8")
    import re
    # Strip block comments /- ... -/ and line comments -- ...
    code_only = re.sub(r"/-.*?-/", "", lean_text, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    assert not re.search(r"\bsorry\b", code_only)
    assert lean_text.count("#print axioms UnitaryGateMagic.t") == 32


def test_manifest_json_valid_if_present():
    mpath = ROOT / "MANIFEST.json"
    if mpath.exists():
        data = json.loads(mpath.read_text(encoding="utf-8"))
        assert data["all_passed"] is True
        assert data["passed_count"] == 16
        assert len(data["cert_sha256"]) == 64


def test_v101_numerical_tables_and_four_class_makhlin_hierarchy():
    # Theorem 4.1 asymptotic constants
    odd_lim = (math.sqrt(2.0) - 1.0) ** 2
    two_mod4_lim = (math.sqrt(1.0 + math.sqrt(2.0)) - 1.0) ** 2
    assert f"{odd_lim:.5f}" == "0.17157"
    assert f"{two_mod4_lim:.5f}" == "0.30667"

    # Table 1 exact 6-decimal Mirsky LBs
    expected_table1 = {
        3: "1.040316",
        5: "1.028333",
        6: "1.036487",
        7: "1.021477",
        10: "1.025499",
        11: "1.014376",
        13: "1.012325",
        14: "1.019288",
        15: "1.010783",
        63: "1.002686",
        255: "1.000671",
    }
    for N, exp_str in expected_table1.items():
        CN = (1.0 - 1.0 / N) if (N % 2 == 1) else (2.0 * (1.0 - 2.0 / N))
        lb = 1.0 + ((math.sqrt(1.0 + math.sqrt(CN)) - 1.0) ** 2) / N
        assert f"{lb:.6f}" == exp_str, (N, f"{lb:.6f}", exp_str)

    # Table 2 n=3 values (exact Weingarten formula + PG(5,2))
    import verify_unitary_gate_magic as vmod
    from fractions import Fraction
    c13 = vmod.check_c13_weingarten_haar_exact()
    assert c13["passed"]
    # Exact PG(5,2) (N=63, s=4): ||O||_4^4 = 679/648 -> Xi_64 = (1 + 679/648)/64 = 1327/41472
    m2_pg52 = -math.log2(1327.0 / 41472.0)
    assert f"{m2_pg52:.6f}" == "4.965897"
    # Exact n=3 (d=8) Haar E[Xi_64] = (1 + 3*(63)*(56)/(64*55))/64
    n3_mean = Fraction(c13["pauli"][8])
    m2_haar_n3 = -math.log2(float((1 + n3_mean) / 64))
    assert f"{m2_haar_n3:.6f}" == "3.997543"

    # Exact 4-class Makhlin hierarchy + Cartan canonical verification
    c09 = vmod.check_c09_makhlin_clifford_orbit_dichotomy()
    assert c09["passed"]
    inv_map = {nm: (g1, g2) for nm, g1, g2 in c09["orbit_invariants"]}
    assert inv_map["I"] == ("0", "1")
    assert inv_map["IS*SWAP"] == ("0", "-1")
    assert inv_map["IS*CNOT"] == ("1/9", "1/3")
    assert inv_map["IS*CZ"] == ("1/9", "1/3")
    assert inv_map["iSWAP"] == ("-1/9", "-1/3")

    # Verify Cartan exp(i(c2(XX+YY) - (pi/4)ZZ)) with cos(2c2)=sqrt(2/3) has (G1,G2)=(-1/9,-1/3)
    from scipy.linalg import expm
    SX = np.array([[0, 1], [1, 0]], dtype=complex)
    SY = np.array([[0, -1j], [1j, 0]], dtype=complex)
    SZ = np.array([[1, 0], [0, -1]], dtype=complex)
    XX, YY, ZZ = np.kron(SX, SX), np.kron(SY, SY), np.kron(SZ, SZ)
    QB = np.array([[1, 0, 0, 1j], [0, 1j, 1, 0], [0, 1j, -1, 0], [1, 0, 0, -1j]], dtype=complex) / math.sqrt(2.0)

    def makhlin_np(U):
        UB = QB.conj().T @ U @ QB
        m = UB.T @ UB
        tr_m = np.trace(m)
        tr_m2 = np.trace(m @ m)
        return (tr_m**2) / 16.0, (tr_m**2 - tr_m2) / 4.0

    c1 = 0.5 * math.acos(1.0 / math.sqrt(3.0))
    U_c1 = expm(1j * c1 * (XX + YY))
    g1_1, g2_1 = makhlin_np(U_c1)
    assert abs(g1_1 - 1.0 / 9.0) < 1e-12 and abs(g2_1 - 1.0 / 3.0) < 1e-12

    c2 = 0.5 * math.acos(math.sqrt(2.0 / 3.0))
    U_c2 = expm(1j * (c2 * (XX + YY) - (math.pi / 4.0) * ZZ))
    g1_2, g2_2 = makhlin_np(U_c2)
    assert abs(g1_2 - (-1.0 / 9.0)) < 1e-12 and abs(g2_2 - (-1.0 / 3.0)) < 1e-12
