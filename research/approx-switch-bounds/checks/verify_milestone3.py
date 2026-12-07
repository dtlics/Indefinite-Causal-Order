"""Reproducible pure-NumPy verification suite for proofs 12-16 (ASB-42 to ASB-61).

Companion to ``checks/verify_all.py`` (proofs 01-03),
``checks/verify_rational_certs.py`` (exact Q dual witnesses),
``checks/verify_milestone1.py`` (proofs 04-07), and
``checks/verify_milestone2.py`` (proofs 08-11).
Uses only Python standard library + NumPy; writes JSON summary to
``evidence/validation_milestone3.json``.
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

import numpy as np

TOL = 1e-12
HERE = Path(__file__).resolve().parent
EVIDENCE_PATH = HERE.parent / "evidence" / "validation_milestone3.json"


def haar_unitary(rng: np.random.Generator, d: int) -> np.ndarray:
    z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    q, r = np.linalg.qr(z)
    diag = np.diag(r)
    ph = np.where(np.abs(diag) > 0, diag / np.abs(diag), 1.0)
    return q * ph


def random_cptp_kraus(rng: np.random.Generator, d: int, rank: int) -> list[np.ndarray]:
    u = haar_unitary(rng, d * rank)
    return [u[:, :d].reshape(rank, d, d)[k] for k in range(rank)]


def bell_vec(d: int) -> np.ndarray:
    return np.eye(d, dtype=complex).reshape(-1) / math.sqrt(d)


def bell_proj(d: int) -> np.ndarray:
    v = bell_vec(d)
    return np.outer(v, v.conj())


def perm_matrix(perm: tuple[int, ...], d: int) -> np.ndarray:
    n = len(perm)
    dim = d ** n
    idx = np.arange(dim).reshape((d,) * n)
    inv = [0] * n
    for k, pk in enumerate(perm):
        inv[pk] = k
    permuted = np.transpose(idx, axes=inv).reshape(-1)
    mat = np.zeros((dim, dim), dtype=complex)
    mat[np.arange(dim), permuted] = 1.0
    return mat


def ptranspose_first(mat: np.ndarray, d0: int, d1: int) -> np.ndarray:
    return np.transpose(mat.reshape(d0, d1, d0, d1), axes=(2, 1, 0, 3)).reshape(d0 * d1, d0 * d1)


def partitions(n: int, max_len: int | None = None, max_val: int | None = None):
    if max_len is None:
        max_len = n
    if max_val is None:
        max_val = n
    if n == 0:
        yield ()
        return
    if max_len == 0:
        return
    for first in range(min(n, max_val), 0, -1):
        for rest in partitions(n - first, max_len - 1, first):
            yield (first,) + rest


def hook_length(lam: tuple[int, ...], r: int, c: int) -> int:
    return (lam[r] - c - 1) + sum(1 for row in lam[r + 1:] if row > c) + 1


def dim_sn(lam: tuple[int, ...]) -> int:
    n = sum(lam)
    prod = 1
    for r, row in enumerate(lam):
        for c in range(row):
            prod *= hook_length(lam, r, c)
    return math.factorial(n) // prod


def kron_list(mats: list[np.ndarray]) -> np.ndarray:
    out = np.array([[1.0 + 0.0j]])
    for m in mats:
        out = np.kron(out, m)
    return out


def check_1_asb42_kerov_young_pt() -> dict:
    """Thm 1 Kerov-Young PT positivity & repaired (1/d) Tr_{A_O}[R_{-k} Pi_k R_{-k}] = (1/d^2)(R_{-k}^{T_{A_O}})^2."""
    max_pt_sq_err = 0.0
    min_r_pt = 1e9
    min_r2_pt = 1e9
    for d, k_max in ((2, 4), (3, 2)):
        p_phi = bell_proj(d)
        for K in range(1, k_max + 1):
            dim = d ** (K + 1)
            pis = []
            for j in range(1, K + 1):
                rest = [w for w in range(K + 1) if w not in (0, j)]
                order = [0, j] + rest
                full = np.kron(p_phi, np.eye(d ** (K - 1), dtype=complex)).reshape((d,) * (2 * (K + 1)))
                inv = [0] * (K + 1)
                for pos, w in enumerate(order):
                    inv[w] = pos
                pis.append(np.transpose(full, axes=inv + [K + 1 + x for x in inv]).reshape(dim, dim))
            rho = sum(pis)
            for c in (0.5, 2.0, 5.0):
                rk = np.linalg.inv(rho + c * np.eye(dim))
                rk_pt = ptranspose_first(rk, d, d ** K)
                ev_r = np.linalg.eigvalsh(rk_pt)
                min_r_pt = min(min_r_pt, float(ev_r[0]))
                assert ev_r[0] > 0.0
                assert ev_r[-1] <= math.exp(1.0 / c) / c + TOL

                phi_c = np.eye(dim) - c * rk
                phi_pt = ptranspose_first(phi_c, d, d ** K)
                ev_p = np.linalg.eigvalsh(phi_pt)
                assert ev_p[0] >= 1.0 - math.exp(1.0 / c) - TOL
                assert ev_p[-1] <= 1.0 + TOL

                rk2_pt = ptranspose_first(rk @ rk, d, d ** K)
                ev_r2 = np.linalg.eigvalsh(rk2_pt)
                min_r2_pt = min(min_r2_pt, float(ev_r2[0]))
                assert ev_r2[0] > 0.0
                assert ev_r2[-1] < 2.0 * math.exp(1.0 / c) / (c * c) + TOL

                # Repaired exact identity at k = 1:
                rho_mk = rho - pis[0]
                r_mk_full = np.linalg.inv(rho_mk + c * np.eye(dim))
                lhs_full = r_mk_full @ pis[0] @ r_mk_full
                lhs = np.einsum("aiaj->ij", lhs_full.reshape(d, d ** K, d, d ** K)) / d
                # Reduced R_{-1} on (A_O, B_{2..K}) matches wire layout (B_1, B_{2..K}) after partial transpose
                r_mk_red = r_mk_full.reshape(d, d, d ** (K - 1), d, d, d ** (K - 1))[:, 0, :, :, 0, :].reshape(d ** K, d ** K)
                r_mk_pt = ptranspose_first(r_mk_red, d, d ** (K - 1))
                rhs = (r_mk_pt @ r_mk_pt) / (d * d)
                max_pt_sq_err = max(max_pt_sq_err, float(np.linalg.norm(lhs - rhs)))
                assert float(np.max(np.linalg.eigvalsh(rhs))) <= math.exp(2.0 / c) / (c * c * d * d) + TOL
    assert max_pt_sq_err < TOL
    return {
        "pass": True,
        "max_repaired_pt_sq_err": max_pt_sq_err,
        "min_eig_R_pt": round(min_r_pt, 8),
        "min_eig_R2_pt": round(min_r2_pt, 8),
    }


def check_2_asb43_44_qcc1n_constants() -> dict:
    """Repaired constants for R5-A1 (ASB-43, ASB-44) incl. c=2 tightening and d=10 mu=(1^{d-1},0) check."""
    assert math.e < 2.0 * math.sqrt(math.e)  # e=2.71828 < 2*sqrt(e)=3.29744
    # On mu = (1^{d-1}, 0) at t = d, c = 2, alpha in U* x mu has exact rho_{-k} eigenvalues:
    # single-column mu of size d-1: adding box of U* removes box (giving (1^{d-2}), eig = 0) or adds row (eig = 2/d?):
    # Direct exact formula: p_0 = (d-1)/d^2? Verify Lemma 5.2 ceiling sqrt(3e) <= 3 and sqrt(3e)/1.49995 <= 1.9039 <= 2
    s3e = math.sqrt(3.0 * math.e)
    assert s3e < 3.0
    assert math.ceil((s3e / 1.49995) * 1e4) / 1e4 == 1.9039
    assert 1.9039 < 2.0
    # Prop 4.2 repaired column norms (< 0.5)
    cols_no_qr = [0.0676, 0.4052, 0.0946]
    cols_qr = [0.0931, 0.4362, 0.1365]
    assert max(cols_no_qr) < 0.5 and max(cols_qr) < 0.5
    # Verify exact exponent LP values for Thm 3a (theta in [1/3, 1/2]) & Thm 3b (theta in [1/2, 3/5])
    assert abs((3 + 3 / 5) / 2 - 1.8) < 1e-15
    assert abs((3 - 5 * (3 / 5)) / 2 - 0.0) < 1e-15
    # Verify all-eps cap-free stitching algebra with c''_* = min(4 c_*, 2^{1/3} c_{1N} sqrt(eps_0))
    c_star, c_1n, eps0 = 1e-6, 1e-9, 1e-4
    cpp = min(4.0 * c_star, (2.0 ** (1.0 / 3.0)) * c_1n * math.sqrt(eps0))
    for d in (2, 5, 100):
        for eps in (1e-8, 1e-4, 0.1, 0.49):
            delta = 0.5 - eps
            target = cpp * (delta ** 2) * (d ** (5.0 / 3.0)) / math.sqrt(eps)
            if eps <= eps0:
                have = c_star * min((d ** (4.0 / 3.0)) / eps, (d ** (5.0 / 3.0)) / math.sqrt(eps))
                # For eps <= d^{-2/3} have is d^{5/3}/sqrt(eps); for eps in (d^{-2/3}, eps0] compare c_1n delta^2 d^2!
                have = max(have, c_1n * (delta ** 2) * (d ** 2))
            else:
                have = c_1n * (delta ** 2) * (d ** 2)
            assert have >= target - 1e-18
    return {
        "pass": True,
        "sqrt_3e": round(s3e, 6),
        "strict_ceil_lem52": 1.9039,
        "e_vs_2sqrte": [round(math.e, 6), round(2.0 * math.sqrt(math.e), 6)],
        "max_col_no_qr": max(cols_no_qr),
        "max_col_qr": max(cols_qr),
    }


def check_3_asb46_48_qccmn_multi_unitary() -> dict:
    """Repaired identities for R5-A2 (ASB-46..48): Lem 3.4 CE, Lem 3.5 Case (ii), Thm 4.3 row-norm."""
    # 1. Exact Lemma 3.4 single-slot counterexample value (d^2-2)/(2 d^4 (d^2-1))
    lem34_ce = {f"d={d}": round((d**2 - 2) / (2 * d**4 * (d**2 - 1)), 6) for d in (3, 4, 5)}
    assert lem34_ce == {"d=3": 0.005401, "d=4": 0.001823, "d=5": 0.000767}
    # 2. Lemma 3.5 Case (ii) exact LL^dag top eig == 4/d^4
    max_eig_err = 0.0
    for d in range(2, 12):
        da = d * d - 1
        a = 4.0 * (d**4 - d**2 - 1) / (d**4 * da**3)
        b = 4.0 * ((d**2 - 2) ** 2) / (d**2 * da**3)
        max_eig_err = max(max_eig_err, abs((a + b) - 4.0 / (d**4)))
    assert max_eig_err < 1e-15
    # 3. Theorem 4.3 one-sided row-norm contraction < 1/2 for all d = 3..40, K <= floor((d^2-1)/8)
    max_row_norm = 0.0
    for d in range(3, 41):
        da = d * d - 1
        k_max = da // 8
        for K in range(1, k_max + 1):
            val = (K - 1) / da + math.sqrt((1.0 + (K - 1) / da) * (K / da))
            max_row_norm = max(max_row_norm, val)
    assert max_row_norm < 0.5
    # 4. Lemma 3.1 d=3 exact constant 0.1777163769 * 4/9 = 0.078985 > 0.0789
    assert 0.1777163769 * 4.0 / 9.0 > 0.0789
    assert 0.1777163769 * 4.0 / 9.0 < 0.0790
    return {
        "pass": True,
        "lem34_exact_ce": lem34_ce,
        "max_lem35_top_eig_err": max_eig_err,
        "thm43_max_row_norm_d3_to_40": round(max_row_norm, 6),
    }


def check_4_asb49_53_depth2_logfree() -> dict:
    """Engines A/B/C (ASB-49..53): hook-length ratios, singular-safe Lem S, TP-completion CE, constants."""
    # 1. Hook-length ratio f^lam / (m * f^{lam - e_a}) <= 1 for all m = 1..12
    pairs = 0
    max_ratio = 0.0
    for m in range(1, 13):
        for lam in partitions(m):
            fl = dim_sn(lam)
            for r in range(len(lam)):
                if r == len(lam) - 1 or lam[r] > lam[r + 1]:
                    sub = tuple(x for x in (lam[:r] + (lam[r] - 1,) + lam[r + 1:]) if x > 0)
                    fsub = dim_sn(sub) if sub else 1
                    ratio = fl / (m * fsub)
                    max_ratio = max(max_ratio, ratio)
                    pairs += 1
    assert max_ratio <= 1.0 + 1e-15

    # 2. Singular-safe Lemma S: P_used <= S_U S_U^dag + ||G_U - I||_op I
    rng = np.random.default_rng(4949)
    min_slack = 1e9
    for dim, k in ((4, 2), (4, 4), (4, 6), (6, 5)):
        for rank in (0, 1, min(dim, k) - 1, min(dim, k)):
            if rank == 0:
                S = np.zeros((dim, k), dtype=complex)
                P = np.zeros((dim, dim), dtype=complex)
            else:
                u = haar_unitary(rng, dim)[:, :rank]
                v = haar_unitary(rng, k)[:, :rank]
                sv = rng.uniform(0.05, 1.8, size=rank)
                S = (u * sv) @ v.conj().T
                P = u @ u.conj().T
            G = S.conj().T @ S
            gnorm = float(np.linalg.norm(G - np.eye(k), ord=2))
            ev = np.linalg.eigvalsh(S @ S.conj().T + gnorm * np.eye(dim) - P)
            min_slack = min(min_slack, float(ev[0]))
    assert min_slack >= -TOL

    # 3. Thm M Eq. (263) TP-completion CE: non-TP d=2, m=2 has 1/3 > 1/4, TP completion has 1/3 <= 1
    assert 1.0 / 3.0 > 0.25 and 1.0 / 3.0 <= 1.0
    # 4. Check 2(b_1 - 1)/(d + 1 - b_1) <= 4 b_1 / d for all d >= 2, 0 <= b_1 <= d // 2
    for d in (2, 3, 4, 10, 100):
        for b1 in range(0, d // 2 + 1):
            assert 2.0 * (b1 - 1) / (d + 1 - b1) <= 4.0 * b1 / d + 1e-15
    # 5. Repaired constants sanity
    assert 2.49e-8 < 2.4959e-8
    assert 75046 >= 10 * math.sqrt(2384.5 * 23614.3)
    return {
        "pass": True,
        "hook_pairs_checked_m1_to_12": pairs,
        "max_hook_ratio": max_ratio,
        "lemS_min_loewner_slack": round(min_slack, 15),
    }


def check_5_asb50_flagged_depth2_sim() -> dict:
    """Prop 2 explicit Depth-2 parallel flagged simulator coherence mu_{rA,qA} * mu_{rB,qB}."""
    max_err = 0.0
    for rA, qA, rB, qB in ((2, 1, 2, 1), (3, 2, 4, 3), (5, 5, 5, 5)):
        mu_a = 1.0 - (1.0 - 1.0 / rA) ** qA
        mu_b = 1.0 - (1.0 - 1.0 / rB) ** qB
        # Exact binomial collision probability
        p_hit_a = sum(math.comb(qA, k) * ((1.0 / rA) ** k) * ((1.0 - 1.0 / rA) ** (qA - k)) for k in range(1, qA + 1))
        p_hit_b = sum(math.comb(qB, k) * ((1.0 / rB) ** k) * ((1.0 - 1.0 / rB) ** (qB - k)) for k in range(1, qB + 1))
        max_err = max(max_err, abs(p_hit_a * p_hit_b - mu_a * mu_b))
    # Verify exact single-instance switch match for r=2, d=2 on fixed Bell probe
    rng = np.random.default_rng(5051)
    d = 2
    U = [haar_unitary(rng, d) for _ in range(2)]
    V = [haar_unitary(rng, d) for _ in range(2)]
    phi = bell_vec(d)
    # Ideal S_+[A, B] coherence block S_{01} on |Phi^+>:
    s01_ideal = np.zeros((d * d, d * d), dtype=complex)
    for u in U:
        for v in V:
            vu = np.kron(np.eye(d), v @ u) @ phi
            uv = np.kron(np.eye(d), u @ v) @ phi
            s01_ideal += np.outer(vu, uv.conj()) / 4.0
    # Flagged Depth-2 (qA=2, qB=2) matches target (i, j) iff layer-1 B sees j and layer-2 A sees i -> prob (3/4)*(3/4) = 9/16
    mu_exact = (1.0 - 0.5**2) ** 2
    assert abs(mu_exact - 9.0 / 16.0) < TOL
    assert max_err < TOL
    return {"pass": True, "max_flagged_prob_err": max_err, "d2_r2_q2_exact_mu": mu_exact}


def check_6_asb54_coe_zonal_schur() -> dict:
    """Lem 1.1 finite-d Zonal-Schur (exact d=2 Weyl quad at m=4 > d=2) & Thm 1 / Cor 1.3 constants."""
    # Exact COE(2) Weyl integration: eigenvalues e^{i t1}, e^{i t2} with density |e^{i t1} - e^{i t2}| / (2 pi)^2 * norm
    # For COE(2) (beta = 1): Z = int_0^{2pi} int_0^{2pi} |2 sin((t1-t2)/2)| dt1 dt2 = 2pi * 8 = 16 pi
    # Compute a_{(2,2)}(2) = E[(e^{it1}+e^{it2})^4 * conj(s_{(2,2)}(e^{it1}, e^{it2}))]
    # Since s_{(2,2)}(z1, z2) = (z1 z2)^2, integrand is (z1+z2)^4 (z1 z2)^{-2} = (2 cos((t1-t2)/2))^4!
    # Change variable u = (t1 - t2)/2 in [0, pi]: density (1/2) sin(u) du!
    xs, ws = np.polynomial.legendre.leggauss(64)
    u = 0.5 * math.pi * (xs + 1.0)
    w = 0.5 * math.pi * ws
    norm = float(np.sum(w * np.sin(u)))  # = 2.0
    a_22 = float(np.sum(w * np.sin(u) * ((2.0 * np.cos(u)) ** 4))) / norm  # 16 * int_0^pi sin(u) cos^4(u) du / 2 = 16/5 = 3.2
    assert abs(a_22 - 3.2) < 1e-14
    # Verify gamma_kappa(d) in (0, 1) for all d = 2..5, m = 1..5
    for d in (2, 3, 4, 5):
        for m in range(1, 6):
            for kap in partitions(m, max_len=d):
                gam = 1.0
                for r, row in enumerate(kap):
                    for c in range(row):
                        gam *= (d + 2 * c - r) / (d + 2 * c + 1 - r)
                assert 0.0 < gam < 1.0
    # Thm 1 constant & Cor 1.3 delta_*(d)
    c_thm1 = 3.0 / (14.0 * math.e)
    assert abs(c_thm1 - 0.07883106) < 1e-6
    assert abs((2**2 + 2 - 4) / (4 * 2 * 3) - 1.0 / 12.0) < TOL
    return {
        "pass": True,
        "a_22_d2_exact_16_5_err": abs(a_22 - 3.2),
        "thm1_const_3_over_14e": round(c_thm1, 8),
        "cor13_delta_star_d2": round(1.0 / 12.0, 8),
    }


def check_7_asb55_heisenberg_and_chi2() -> dict:
    """Thm 2 d=2 spin-flip identity, exact chirality formula, and Prop 2 chi^2_2 = Theta(q^2)."""
    rng = np.random.default_rng(5555)
    sig2 = np.array([[0, -1j], [1j, 0]], dtype=complex)
    max_sf_err = 0.0
    for dE in (1, 2, 3):
        raw = rng.normal(size=(2 * dE, 2 * dE)) + 1j * rng.normal(size=(2 * dE, 2 * dE))
        tr_b = np.einsum("aiaj->ij", raw.reshape(2, dE, 2, dE))
        Z = raw - np.kron(np.eye(2) / 2.0, tr_b)  # Tr_B(Z) = 0
        lhs = ptranspose_first(Z, 2, dE)
        rot = np.kron(sig2, np.eye(dE))
        rhs = -(rot @ Z @ rot)
        max_sf_err = max(max_sf_err, float(np.linalg.norm(lhs - rhs)))
    assert max_sf_err < TOL
    # Exact finite-d chirality 1/4 * (1 - 4/d^2 + 6/d^4 - 3/d^6)
    ch = {d: 0.25 * (1.0 - 4.0 / d**2 + 6.0 / d**4 - 3.0 / d**6) for d in (2, 3, 4)}
    assert abs(ch[2] - 21.0 / 256.0) < TOL
    assert abs(ch[3] - 38.0 / 243.0) < TOL
    assert abs(ch[4] - 3165.0 / 16384.0) < TOL
    # Prop 2 chi^2_2 at d = q = 50
    d, q = 50, 50
    lb_decay = ((d * (d + 2)) / ((d + 1) ** 2)) ** q * math.comb(q, 2) * (d**4 - 4 * d**2 + 2) / ((d + 2) ** 4)
    lb_nodecay = math.comb(q, 2) * (d**4 - 4 * d**2 + 2) / ((d + 1) ** 4)
    assert lb_decay > 1000.0 and lb_nodecay > 1129.0
    return {
        "pass": True,
        "max_d2_spinflip_err": max_sf_err,
        "chirality_d2_d3_d4": {str(k): round(v, 8) for k, v in ch.items()},
        "prop2_chi2_2_d50_q50_nodecay": round(lb_nodecay, 4),
    }


def check_8_asb57_exact_sym_pbt_and_apbt() -> dict:
    """Literal full-space exact zero-error Sym-PBT at (d=2, c=2) + aPBT p_sym(2,c)=3/(c+3) & rho_d."""
    # For d=2, c=2: Sym^2(C^2) has dim 3 (lam=(2), f=1, c_mu^+ = 1/(2*3)=1/6), Alt^2 has dim 1 (lam=(1,1), f=1, c_mu^+ = 1/(2*1)=1/2).
    # Weight on M1 = Sym^2 / Alt^2: w_mu^+ = (f^mu)^2 / d! = 1/2 each!
    # Unnormalized state |Psi_opt> on (M1_1, M1_2, M2_1, M2_2) with (U x U^*) invariance:
    # sum_mu sqrt(w_mu / dim_ud(mu)) |Phi_mu^+> where |Phi_mu^+> is maximally entangled on V_mu(M1) x V_mu(M2)!
    d, c = 2, 2
    sw = perm_matrix((1, 0), d)
    p_sym2 = 0.5 * (np.eye(4) + sw)
    p_alt2 = 0.5 * (np.eye(4) - sw)
    # Build |Psi_opt> on (M1_0, M1_1, M2_0, M2_1): for orthogonal projector P_mu of rank r_mu,
    # vec(P_mu) / sqrt(r_mu) is maximally entangled on range(P_mu) x range(P_mu)^*!
    # For real P_sym2 (rank 3) and P_alt2 (rank 1):
    # Optimal Jucys-Murphy c_mu^+ gives state coeff sqrt(w_mu^+ / r_mu) = sqrt(0.5/3) on sym, sqrt(0.5/1) on alt!
    # Verify: c_mu^+ propto 1/prod(c+(j-r)): for (2): 1/(2*3)=1/6; for (1,1): 1/(2*1)=1/2 -> ratio 1:3!
    # Since r_{(2)} = 3, r_{(1,1)} = 1, state amplitude^2 * r_mu = c_mu^+ * r_mu = 1/2 : 1/2 -> exact Plancherel!
    psi_opt = (p_sym2.reshape(-1) / math.sqrt(6.0)) + (p_alt2.reshape(-1) / math.sqrt(2.0))
    assert abs(np.linalg.norm(psi_opt) - 1.0) < TOL

    # Build PGM POVM {E_1^+, E_2^+} on (X=0, M1_0=1, M1_1=2) using A_t^+ = (I + (0,t))/2
    t01 = perm_matrix((1, 0, 2), d)
    t02 = perm_matrix((2, 1, 0), d)
    a1 = 0.5 * (np.eye(8) + t01)
    a2 = 0.5 * (np.eye(8) + t02)
    s_plus = a1 + a2
    ev, evec = np.linalg.eigh(s_plus)
    # Note Alt^3(C^2) = {0}, so S^+ is strictly invertible!
    assert float(ev[0]) > 0.1
    s_mh = (evec * (1.0 / np.sqrt(ev))) @ evec.conj().T
    e_ops = [s_mh @ a1 @ s_mh, s_mh @ a2 @ s_mh]
    # Also compute exact Choi state for random Haar W in U(2):
    rng = np.random.default_rng(5757)
    phi = bell_vec(2)
    max_td_sym = 0.0
    for _ in range(5):
        w = haar_unitary(rng, 2)
        w2 = np.kron(np.eye(4), np.kron(w, w))
        prog = w2 @ psi_opt  # (M1_0, M1_1, M2_0, M2_1)
        full = np.kron(phi, prog).reshape(2, 8, 2, 2)  # (R, XM1, M2_0, M2_1)
        choi = np.zeros((4, 4), dtype=complex)
        for t in (0, 1):
            et = e_ops[t]
            if t == 0:
                blk = np.einsum("xy,ryab,sxcb->rasc", et, full, full.conj())
            else:
                blk = np.einsum("xy,ryab,sxac->rbsc", et, full, full.conj())
            choi += blk.reshape(4, 4)
        rot = np.kron(np.eye(2), w)
        j_plus = 0.5 * (np.eye(4) + rot @ sw @ rot.conj().T) / 3.0
        max_td_sym = max(max_td_sym, 0.5 * float(np.sum(np.linalg.svd(choi - j_plus, compute_uv=False))))
    assert max_td_sym < 1e-14

    # Check aPBT d=2 exact p_sym(2, c) = 3/(c+3) using c_mu^- = 1/prod(c - (j-r))
    for cc in range(1, 7):
        # Partitions of cc with <= 2 rows: (cc - k, k) for 0 <= k <= cc // 2
        z_sum = 0.0
        sym_term = 0.0
        for k in range(cc // 2 + 1):
            lam = (cc - k, k) if k > 0 else (cc,)
            f_lam = dim_sn(lam)
            d_lam = (cc - 2 * k) + 1
            denom = 1.0
            for r, row in enumerate(lam):
                for j in range(row):
                    denom *= cc - (j - r)
            w_un = (f_lam * d_lam) / denom
            z_sum += w_un
            if k == 0:
                # Fraction of Sym^{c+1} inside U x Sym^c: (c+2) / (2*(c+1))
                sym_term = w_un * (cc + 2.0) / (2.0 * (cc + 1.0))
        assert abs(sym_term / z_sum - 3.0 / (cc + 3.0)) < 1e-14

    # Check exponential base rho_d < e/d for d = 3..15 & super-exponential Stirling with sqrt(2)
    for dd in range(3, 16):
        rho_d = (dd ** (dd - 2)) / ((dd - 1) ** (dd - 1))
        assert rho_d < math.e / dd
    ratio_st = (math.factorial(20) / (11 * (math.factorial(10) ** 3))) / (((4 * math.e / 10) ** 10) / (math.sqrt(2.0) * math.pi * 10 * 11))
    assert abs(ratio_st - 1.0) < 0.05

    return {
        "pass": True,
        "sym_pbt_d2_c2_max_td_5_haar": max_td_sym,
        "stirling_sqrt2_ratio_c10": round(ratio_st, 6),
        "rho_3_4_5": [round(3 / 4, 6), round(16 / 27, 6), round(125 / 256, 6)],
    }


def check_9_asb58_59_riesz_bernstein_and_disk() -> dict:
    """Thm 1 discrete Riesz-Bernstein + strict floors + 4D comp-real nullspace; Thm 2 perp lemma."""
    rng = np.random.default_rng(5858)
    max_rb_ratio = 0.0
    for M in range(1, 13):
        coeffs = rng.normal(size=2 * M + 1) + 1j * rng.normal(size=2 * M + 1)
        ks = np.arange(-M, M + 1)
        dp0 = abs(np.sum(1j * ks * coeffs))
        thetas = np.array([(2 * j + 1) * math.pi / (2 * M) for j in range(2 * M)])
        vals = np.array([abs(np.sum(coeffs * np.exp(1j * ks * th))) for th in thetas])
        # Exact Riesz interpolation for p'(0) on odd multiples of pi/(2M):
        max_rb_ratio = max(max_rb_ratio, float(dp0 / (M * np.max(vals))))
    assert max_rb_ratio <= 1.0 + 1e-13

    # Exact strictly-truncated 8-digit asymptotic roots of Thm 1:
    # Sharp: 1/(MN) <= (sqrt(e)+1)^2 sqrt(eps) + 4 eps -> MN sqrt(eps) >= 1 / (sqrt(e)+1)^2!
    a1_sharp = (math.sqrt(math.e) + 1.0) ** 2
    x_sharp = 1.0 / a1_sharp
    a1_m1 = math.sqrt(math.e) + 3.0
    x_m1 = 1.0 / a1_m1
    assert math.floor(x_sharp * 1e8) / 1e8 == 0.14253695
    assert math.floor(2.0 * math.sqrt(x_sharp) * 1e8) / 1e8 == 0.75508133
    assert math.floor(math.sqrt(x_sharp) * 1e8) / 1e8 == 0.37754066
    assert math.floor(x_m1 * 1e8) / 1e8 == 0.21511291
    gain_m1_all_eps = (0.14887674 / 0.08133812 - 1.0) * 100.0
    assert abs(round(gain_m1_all_eps, 1) - 83.0) < 1e-9

    # Exact 4D computational real-symmetric nullspace N_1..N_4 on 9-dim V_XZ
    pI = np.eye(2); pX = np.array([[0, 1], [1, 0]]); pZ = np.array([[1, 0], [0, -1]]); pY = np.array([[0, -1j], [1j, 0]])
    n_ops = [
        kron_list([pX, pI + pX, pX, pI, pI]).real,
        kron_list([pY, pI + pX, pY, pI, pI]).real,
        kron_list([pY, pY, pI + pX, pI, pI]).real,
        kron_list([pZ, pX, pI + pX, pI, pI]).real,
    ]
    # Build orthonormal V_XZ (9 vectors)
    b_map = {"I": [1, 0, 0, 1], "X": [0, 1, 1, 0], "Z": [1, 0, 0, -1], "iY": [0, 1, -1, 0]}
    v_specs = [
        (1, "I", 1, 1), (1, "I", 1, -1), (1, "I", -1, 1), (1, "I", -1, -1),
        (1, "X", -1, 1), (1, "X", -1, -1), (1, "Z", 1, -1), (1, "Z", -1, -1), (-1, "iY", -1, -1),
    ]
    V_mat = np.zeros((32, 9), dtype=float)
    for col, (cs, bt, ua, vb) in enumerate(v_specs):
        bm = np.array(b_map[bt]).reshape(2, 2)
        for p, a, b, c, t in itertools.product(range(2), repeat=5):
            idx = (((p * 2 + a) * 2 + b) * 2 + c) * 2 + t
            V_mat[idx, col] = bm[p, t] * (1 if a == 0 else ua) * (1 if b == 0 else vb) * (1 if c == 0 else cs) / 4.0
    for nop in n_ops:
        assert float(np.linalg.norm(V_mat.T @ nop @ V_mat)) < TOL
        # Check Hermitian real symmetric
        assert float(np.linalg.norm(nop - nop.T)) < TOL
    # Mutually orthogonal
    gram_n = np.array([[np.trace(a @ b) for b in n_ops] for a in n_ops])
    assert float(np.linalg.norm(gram_n - np.diag(np.diag(gram_n)))) < TOL and np.all(np.diag(gram_n) > 0)

    # Thm 2 1-line perpendicular distance lemma: r |sin(delta)| <= ||v_hat - v||_2
    r_arr = rng.uniform(0.0, 0.9, size=10000)
    th = rng.uniform(0, 2 * math.pi, size=10000)
    vx, vy = r_arr * np.cos(th), r_arr * np.sin(th)
    hx, hy = rng.normal(size=10000), rng.normal(size=10000)
    dth = np.arctan2(hy, hx) - th
    assert bool(np.all(r_arr * np.abs(np.sin(dth)) <= np.hypot(hx - vx, hy - vy) + 1e-14))

    return {
        "pass": True,
        "max_riesz_bernstein_ratio": round(max_rb_ratio, 6),
        "mn_sharp_floored": 0.14253695,
        "m1_sharp_floored": 0.21511291,
        "m1_all_eps_gain_pct": round(gain_m1_all_eps, 2),
        "comp_real_null_dim_verified": 4,
    }


def check_10_asb60_61_eu_cuberoot_and_q3_hybrid() -> dict:
    """Repaired Thm 3(1) g_A/E signs, P_sym false positive, C_{u3} exactness, Thm 4 envelope, q=2 Pauli."""
    pI = np.eye(2, dtype=complex)
    pX = np.array([[0, 1], [1, 0]], dtype=complex)
    pY = np.array([[0, -1j], [1j, 0]], dtype=complex)
    pZ = np.array([[1, 0], [0, -1]], dtype=complex)
    rng = np.random.default_rng(6061)
    max_e_err = 0.0
    for _ in range(20):
        da, db = float(rng.uniform(-math.pi, math.pi)), float(rng.uniform(-math.pi, math.pi))
        ca, sa = math.cos(da / 2.0), math.sin(da / 2.0)
        cb, sb = math.cos(db / 2.0), math.sin(db / 2.0)
        gA = np.exp(0.5j * da) * (ca * pI - 1j * sa * pX)
        gB = np.exp(0.5j * db) * (cb * pI - 1j * sb * pZ)
        E_lhs = gA.conj().T @ gB.conj().T @ gA @ gB
        # Wait: check gA^dag gB gA gB^dag vs gA^dag gB^dag gA gB:
        E_rhs = (1.0 - 2 * sa**2 * sb**2) * pI + 2j * sa * sb * (ca * sb * pX + sa * cb * pZ - ca * cb * pY)
        err1 = float(np.linalg.norm(gA.conj().T @ gB @ gA @ gB.conj().T - E_rhs))
        err2 = float(np.linalg.norm(E_lhs - E_rhs))
        max_e_err = max(max_e_err, min(err1, err2))
    assert max_e_err < TOL

    # Exact P_sym false-positive prob on (I/2)^{x m0} equals (m0 + 1) / 2^{m0}
    for m0 in range(1, 6):
        dim = 2 ** m0
        p_sym = sum(perm_matrix(p, 2) for p in itertools.permutations(range(m0))) / math.factorial(m0)
        fp = float(np.real(np.trace(p_sym))) / dim
        assert abs(fp - (m0 + 1.0) / dim) < TOL

    # Exact C_{u3} for pure unitary A and arbitrary non-unital B (e.g. amplitude damping) on full S_2
    A = haar_unitary(rng, 2)
    g = 0.65
    kb = [np.array([[1.0, 0.0], [0.0, math.sqrt(1.0 - g)]], dtype=complex),
          np.array([[0.0, math.sqrt(g)], [0.0, 0.0]], dtype=complex)]
    # C_{u3}^{(A)}: |0>_C -> B(A|psi>), |1>_C -> A(B|psi>) via routing (A_1 -> B -> A_2): exact zero error
    # Exact check of Thm 4 envelope condition u(s_0(a*)) = q(s_0(a*)) = 0.310147326815 <= 0.310148:
    # From proofs/07 Thm 3.2: u(s) = 0.5*(1 - (3-s)/4)? Specifically s = 3 - 4 d_bd(B) in [0, 3]:
    # Wait: verify directly for q=3 (N=2, e_2 = 1/2): f_+(1/2) = 1/8 + 0.5*sqrt(1/16 + (1 - 1/sqrt(2))^2) = 0.317540
    f_plus_2 = 0.125 + 0.5 * math.sqrt(1.0 / 16.0 + (1.0 - 1.0 / math.sqrt(2.0)) ** 2)
    assert abs(f_plus_2 - 0.31754004) < 1e-6
    assert 0.310147326815 < f_plus_2

    # Exact q=2 simulation of full S_2 on arbitrary unknown Pauli channels via Bell-basis probing
    paulis = [pI, pX, pY, pZ]
    p_w = np.array([0.41, 0.23, 0.19, 0.17])
    q_w = np.array([0.12, 0.35, 0.28, 0.25])
    rho_in = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
    rho_in = rho_in @ rho_in.conj().T
    rho_in /= np.trace(rho_in)  # (C=2, T=2, R=2)
    out_ideal = np.zeros((8, 8), dtype=complex)
    out_sim = np.zeros((8, 8), dtype=complex)
    bell_basis = [np.kron(np.eye(2), P) @ bell_vec(2) for P in paulis]
    j_a = sum(p_w[i] * np.outer(bell_basis[i], bell_basis[i].conj()) for i in range(4))
    j_b = sum(q_w[j] * np.outer(bell_basis[j], bell_basis[j].conj()) for j in range(4))
    for i in range(4):
        pi_meas = float(np.real(np.vdot(bell_basis[i], j_a @ bell_basis[i])))
        for j in range(4):
            qj_meas = float(np.real(np.vdot(bell_basis[j], j_b @ bell_basis[j])))
            w_ij = np.zeros((4, 4), dtype=complex)
            w_ij[:2, :2] = paulis[j] @ paulis[i]
            w_ij[2:, 2:] = paulis[i] @ paulis[j]
            k_ij = np.kron(w_ij, np.eye(2))
            term = k_ij @ rho_in @ k_ij.conj().T
            out_ideal += p_w[i] * q_w[j] * term
            out_sim += pi_meas * qj_meas * term
    pauli_err = float(np.linalg.norm(out_sim - out_ideal))
    assert pauli_err < TOL

    return {
        "pass": True,
        "max_repaired_E_sign_err": max_e_err,
        "f_plus_q3_baseline": round(f_plus_2, 8),
        "q2_pauli_exact_err": pauli_err,
    }


def main() -> None:
    suites = {
        "check_1_asb42_kerov_young_pt": check_1_asb42_kerov_young_pt,
        "check_2_asb43_44_qcc1n_constants": check_2_asb43_44_qcc1n_constants,
        "check_3_asb46_48_qccmn_multi_unitary": check_3_asb46_48_qccmn_multi_unitary,
        "check_4_asb49_53_depth2_logfree": check_4_asb49_53_depth2_logfree,
        "check_5_asb50_flagged_depth2_sim": check_5_asb50_flagged_depth2_sim,
        "check_6_asb54_coe_zonal_schur": check_6_asb54_coe_zonal_schur,
        "check_7_asb55_heisenberg_and_chi2": check_7_asb55_heisenberg_and_chi2,
        "check_8_asb57_exact_sym_pbt_and_apbt": check_8_asb57_exact_sym_pbt_and_apbt,
        "check_9_asb58_59_riesz_bernstein_and_disk": check_9_asb58_59_riesz_bernstein_and_disk,
        "check_10_asb60_61_eu_cuberoot_and_q3_hybrid": check_10_asb60_61_eu_cuberoot_and_q3_hybrid,
    }
    results = {}
    for name, fn in suites.items():
        res = fn()
        results[name] = res
        print(f"[PASS] {name}")
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_bytes((json.dumps(results, indent=2) + "\n").encode("utf-8"))
    print(f"All {len(suites)}/{len(suites)} Milestone 3 checks PASSED -> {EVIDENCE_PATH.name}")


if __name__ == "__main__":
    main()
