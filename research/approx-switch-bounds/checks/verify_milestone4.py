"""Reproducible pure-NumPy verification suite for proofs 17-21 (ASB-62 to ASB-83).

Also covers the latent scaling patch in proofs/12 Lemma 5.2(4).
Companion to ``checks/verify_all.py`` (proofs 01-03),
``checks/verify_rational_certs.py`` (exact Q dual witnesses),
``checks/verify_milestone1.py`` (proofs 04-07),
``checks/verify_milestone2.py`` (proofs 08-11), and
``checks/verify_milestone3.py`` (proofs 12-16).
Uses only Python standard library + NumPy; writes JSON summary to
``evidence/validation_milestone4.json``.
"""

from __future__ import annotations

from decimal import Decimal, localcontext
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import time

import numpy as np

TOL = 1e-12
HERE = Path(__file__).resolve().parent
EVIDENCE_PATH = HERE.parent / "evidence" / "validation_milestone4.json"


def haar_unitary(rng: np.random.Generator, d: int) -> np.ndarray:
    z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    q, r = np.linalg.qr(z)
    diag = np.diag(r)
    ph = np.where(np.abs(diag) > 0, diag / np.abs(diag), 1.0)
    return q * ph


def haar_su(rng: np.random.Generator, d: int) -> np.ndarray:
    u = haar_unitary(rng, d)
    det = np.linalg.det(u)
    return u * (det ** (-1.0 / d))


def random_cptp_kraus(rng: np.random.Generator, d: int, rank: int) -> list[np.ndarray]:
    u = haar_unitary(rng, d * rank)
    return [u[:, :d].reshape(rank, d, d)[k] for k in range(rank)]


def random_nonunital_kraus(rng: np.random.Generator, d: int, p_ad: float = 0.55) -> list[np.ndarray]:
    """Generate a strongly non-unital rank-d^2 CPTP channel on C^d."""
    k_ad = [np.diag([1.0] + [math.sqrt(1.0 - p_ad)] * (d - 1)).astype(complex)]
    for j in range(1, d):
        kj = np.zeros((d, d), dtype=complex)
        kj[0, j] = math.sqrt(p_ad)
        k_ad.append(kj)
    u_l = haar_unitary(rng, d)
    u_r = haar_unitary(rng, d)
    k_mix = random_cptp_kraus(rng, d, d * d)
    w = 0.75
    out = [math.sqrt(w) * (u_l @ k @ u_r) for k in k_ad]
    out.extend(math.sqrt(1.0 - w) * k for k in k_mix)
    return out


def random_isometry(rng: np.random.Generator, d_out: int, d_in: int) -> np.ndarray:
    assert d_out >= d_in
    return haar_unitary(rng, d_out)[:, :d_in]


def bell_vec(d: int) -> np.ndarray:
    return np.eye(d, dtype=complex).reshape(-1) / math.sqrt(d)


def bell_proj(d: int) -> np.ndarray:
    v = bell_vec(d)
    return np.outer(v, v.conj())


def swap_matrix(d: int) -> np.ndarray:
    return perm_matrix((1, 0), d)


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


def ptrace_first(mat: np.ndarray, d0: int, d1: int) -> np.ndarray:
    return np.einsum("aiaj->ij", mat.reshape(d0, d1, d0, d1))


def ptrace_second(mat: np.ndarray, d0: int, d1: int) -> np.ndarray:
    return np.einsum("aibi->ab", mat.reshape(d0, d1, d0, d1))


def op_norm(mat: np.ndarray) -> float:
    return float(np.linalg.svd(mat, compute_uv=False)[0])


def trace_norm(mat: np.ndarray) -> float:
    return float(np.sum(np.linalg.svd(mat, compute_uv=False)))


def trace_dist(rho: np.ndarray, sigma: np.ndarray) -> float:
    return 0.5 * trace_norm(rho - sigma)


def kron_list(mats: list[np.ndarray]) -> np.ndarray:
    out = np.array([[1.0 + 0.0j]])
    for m in mats:
        out = np.kron(out, m)
    return out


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


def cycle_type(perm: tuple[int, ...]) -> tuple[int, ...]:
    n = len(perm)
    seen = [False] * n
    cyc = []
    for i in range(n):
        if not seen[i]:
            length = 0
            cur = i
            while not seen[cur]:
                seen[cur] = True
                cur = perm[cur]
                length += 1
            cyc.append(length)
    return tuple(sorted(cyc, reverse=True))


def perm_compose_inv(alpha: tuple[int, ...], beta: tuple[int, ...]) -> tuple[int, ...]:
    """Return alpha^{-1} o beta as a tuple."""
    inv_a = [0] * len(alpha)
    for k, ak in enumerate(alpha):
        inv_a[ak] = k
    return tuple(inv_a[b] for b in beta)


def perm_sign(perm: tuple[int, ...]) -> int:
    ct = cycle_type(perm)
    return -1 if sum(c - 1 for c in ct) % 2 == 1 else 1


def wh_paulis(d: int) -> list[np.ndarray]:
    omega = np.exp(2j * math.pi / d)
    x_op = np.roll(np.eye(d, dtype=complex), 1, axis=0)
    z_op = np.diag([omega ** j for j in range(d)])
    ops = []
    for a in range(d):
        xa = np.linalg.matrix_power(x_op, a)
        for b in range(d):
            zb = np.linalg.matrix_power(z_op, b)
            ops.append(xa @ zb)
    return ops


def choi_state_id_chan(kraus: list[np.ndarray], d: int) -> np.ndarray:
    """Normalized Choi state (id_R otimes Phi)(|Phi^+_d><Phi^+_d|)."""
    j = np.zeros((d * d, d * d), dtype=complex)
    for k in kraus:
        vec = k.T.reshape(-1) / math.sqrt(d)  # (I otimes K)|Phi^+>
        j += np.outer(vec, vec.conj())
    return j


def choi_state_chan_id(kraus: list[np.ndarray], d: int) -> np.ndarray:
    """Normalized Choi state (Phi otimes id_R)(|Phi^+_d><Phi^+_d|)."""
    j = np.zeros((d * d, d * d), dtype=complex)
    for k in kraus:
        vec = k.reshape(-1) / math.sqrt(d)  # (K otimes I)|Phi^+>
        j += np.outer(vec, vec.conj())
    return j


def full_switch_kraus(
    kraus_a: list[np.ndarray],
    kraus_b: list[np.ndarray],
    ctrl0_order: str = "BA",
) -> list[np.ndarray]:
    """Kraus operators of full-control S_d[A, B] on C otimes T."""
    d = kraus_a[0].shape[0]
    p0 = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
    p1 = np.array([[0.0, 0.0], [0.0, 1.0]], dtype=complex)
    out = []
    for ka in kraus_a:
        for kb in kraus_b:
            if ctrl0_order == "BA":
                m = np.kron(p0, kb @ ka) + np.kron(p1, ka @ kb)
            elif ctrl0_order == "AB":
                m = np.kron(p0, ka @ kb) + np.kron(p1, kb @ ka)
            else:
                raise ValueError(f"unknown ctrl0_order={ctrl0_order}")
            out.append(m)
    assert len(out) == len(kraus_a) * len(kraus_b) and out[0].shape == (2 * d, 2 * d)
    return out


def random_traceless_onb(
    rng: np.random.Generator,
    d: int,
    m: int,
    hermitian_sym: bool = False,
) -> list[np.ndarray]:
    """Unit-HS orthonormal basis of an m-dim subspace of sl(d)."""
    basis: list[np.ndarray] = []
    while len(basis) < m:
        g = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        if hermitian_sym:
            g = 0.5 * (g + g.conj().T)
        g = g - (np.trace(g) / d) * np.eye(d, dtype=complex)
        for q in basis:
            g = g - np.vdot(q, g) * q
        nrm = float(np.linalg.norm(g, "fro"))
        if nrm > 1e-8:
            basis.append(g / nrm)
    return basis


def apply_subspace_proj_first(mat: np.ndarray, basis: list[np.ndarray], d_b: int) -> np.ndarray:
    """Apply P_U(M) = sum_u Tr(q_u^dag M) q_u on first tensor factor (dim d)."""
    d = basis[0].shape[0]
    blk = mat.reshape(d, d_b, d, d_b)
    out = np.zeros_like(mat)
    for q in basis:
        coeff = np.einsum("ij,iajb->ab", q.conj(), blk)
        out += np.kron(q, coeff)
    return out


def n_bt_exact(a: Fraction) -> Fraction:
    """Exact 5-piece continuous QC-CC(1, N) exponent n(a) from proofs/17."""
    if a <= Fraction(1, 2):
        return Fraction(2)
    if a <= Fraction(4, 5):
        return Fraction(5, 3) + Fraction(2, 3) * a
    if a <= Fraction(16, 5):
        return Fraction(9, 5) + Fraction(1, 2) * a
    if a <= Fraction(11, 3):
        return Fraction(11, 7) + Fraction(4, 7) * a
    return Fraction(11, 6) + Fraction(1, 2) * a


def floor_digits(val: float, digits: int) -> float:
    scale = 10 ** digits
    return math.floor(val * scale + 1e-12) / scale


def check_1_asb62_berezin_toeplitz() -> dict:
    """Proofs/17 Thm 1, Cor 1.1, Thm 1.2, Lem 3.1: exact Berezin-Toeplitz symbol & Choi-Holder."""
    c_vals = [Fraction(1, 10), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5, 2)]
    checked_triples = 0
    adv_checked = set()

    for d in (2, 3, 4):
        mu_adv = (1,) * (d - 1) + (0,)
        mu_list: list[tuple[int, ...]] = []
        for t in range(5):
            for p in partitions(t, max_len=d):
                mu_list.append(p + (0,) * (d - len(p)))
        assert mu_adv in mu_list

        for mu in mu_list:
            ell = [mu[k] + d - 1 - k for k in range(d)]
            assert all(ell[k] > ell[k + 1] for k in range(d - 1)) and ell[-1] >= 0
            valid = [i for i in range(d) if i == d - 1 or mu[i] > mu[i + 1]]

            for c in c_vals:
                xs: list[Fraction] = []
                for r in range(d):
                    prod = Fraction(1)
                    for k in range(r):
                        prod *= (ell[k] + d * c + 1) / (ell[k] + d * c)
                    xs.append(Fraction(d) / (ell[r] + d * c) * prod)

                # Strict monotonicity and uniform upper bound (eq. 3.3)
                assert xs[0] > 0
                assert all(xs[r] < xs[r + 1] for r in range(d - 1))
                sharp_ub = (1 + Fraction(1) / c) / (c + Fraction(1, d))
                unif_ub = (1 + Fraction(1) / c) / c
                assert xs[-1] <= sharp_ub < unif_ub
                if mu == (0,) * d:
                    assert xs[-1] == sharp_ub

                # Midpoint-shift factor 1/2 (Cor. 1.1(2))
                x_bar = (xs[0] + xs[-1]) / 2
                half_rad = max(abs(x - x_bar) for x in xs)
                assert half_rad == (xs[-1] - xs[0]) / 2 < unif_ub / 2

                # Exact stick-breaking matrix, Weyl ratio, and telescoping identity
                for i in valid:
                    weyl_ratio = Fraction(1)
                    for k in range(d):
                        if k != i:
                            weyl_ratio *= Fraction(ell[k] - ell[i], ell[k] - ell[i] + 1)
                    s_seq: list[Fraction] = []
                    for r in range(i + 2):
                        prod = Fraction(1)
                        for k in range(r):
                            prod *= (
                                Fraction(ell[k] - ell[i], ell[k] - ell[i] + 1)
                                * ((ell[k] + d * c + 1) / (ell[k] + d * c))
                            )
                        s_seq.append(Fraction(d) / (ell[i] + d * c) * prod)
                    assert s_seq[0] == Fraction(d) / (ell[i] + d * c)
                    assert s_seq[i + 1] == 0

                    alpha_i = Fraction(0)
                    for r in range(i + 1):
                        m_ir = Fraction(1, ell[r] - ell[i] + 1)
                        for k in range(r):
                            m_ir *= Fraction(ell[k] - ell[i], ell[k] - ell[i] + 1)
                        p_ri = Fraction(1, ell[r] - ell[i] + 1)
                        for k in range(r, d):
                            if k != i:
                                p_ri *= Fraction(ell[k] - ell[i] + 1, ell[k] - ell[i])
                        assert weyl_ratio * p_ri == m_ir
                        assert s_seq[r] - s_seq[r + 1] == m_ir * xs[r]
                        alpha_i += m_ir * xs[r]
                    assert alpha_i == Fraction(d) / (ell[i] + d * c)

                checked_triples += 1
                if mu == mu_adv:
                    adv_checked.add(d)

    assert adv_checked == {2, 3, 4}
    assert 0.75 < math.exp(0.5) / 2.0
    assert 110.0 < math.exp(10.0) / 0.1

    # Literal matrix PPT + Cor. 1.1(2) factor-1/2 check on rho_{[t]}
    rng = np.random.default_rng(6201)
    max_pr_ratio = 0.0
    for d, t, c_f in [(2, 2, 0.5), (2, 2, 2.0), (2, 3, 2.0), (3, 2, 2.0)]:
        d_b = d ** t
        rho = np.zeros((d * d_b, d * d_b), dtype=complex)
        bp = bell_proj(d)
        for j in range(t):
            # Embed Pi^+ on (A_O, B_j)
            tensor = np.zeros((d,) * (t + 1) + (d,) * (t + 1), dtype=complex)
            bp_t = bp.reshape(d, d, d, d)
            eye_rest = np.eye(d ** (t - 1), dtype=complex).reshape((d,) * (2 * (t - 1)))
            raw = np.tensordot(bp_t, eye_rest, axes=0)
            # raw axes: (a_out, bj_out, a_in, bj_in, rest_out..., rest_in...)
            out_axes = [0]
            in_axes = [2]
            r_idx = 0
            for slot in range(t):
                if slot == j:
                    out_axes.append(1)
                    in_axes.append(3)
                else:
                    out_axes.append(4 + r_idx)
                    in_axes.append(4 + (t - 1) + r_idx)
                    r_idx += 1
            tensor = np.transpose(raw, axes=out_axes + in_axes)
            rho += tensor.reshape(d * d_b, d * d_b)
        r_mat = np.linalg.inv(rho + c_f * np.eye(d * d_b))
        phi_mat = np.eye(d * d_b) - c_f * r_mat
        r_pt = ptranspose_first(r_mat, d, d_b)
        phi_pt = ptranspose_first(phi_mat, d, d_b)
        ev_r = np.linalg.eigvalsh(0.5 * (r_pt + r_pt.conj().T))
        ev_phi = np.linalg.eigvalsh(0.5 * (phi_pt + phi_pt.conj().T))
        ub = (1.0 + 1.0 / c_f) / c_f
        assert float(ev_r[0]) > 0.0 and float(ev_r[-1]) <= ub + TOL
        assert float(ev_phi[0]) >= -1.0 / c_f - TOL and float(ev_phi[-1]) <= 1.0 + TOL

        # Hermitian-symmetric subspace P_R midpoint bound (eq. 3.6)
        basis = random_traceless_onb(rng, d, min(2, d * d - 1), hermitian_sym=True)
        pr_phi = apply_subspace_proj_first(phi_mat, basis, d_b)
        pr_phi_pt = ptranspose_first(pr_phi, d, d_b)
        sup_l1 = 0.0
        for _ in range(400):
            v = rng.normal(size=d) + 1j * rng.normal(size=d)
            v /= np.linalg.norm(v)
            proj_v = sum(np.vdot(q, np.outer(v, v.conj())) * q for q in basis)
            sup_l1 = max(sup_l1, trace_norm(proj_v))
        rhs_half = 0.5 * (1.0 + 1.0 / c_f) * sup_l1
        lhs_max = max(op_norm(pr_phi), op_norm(pr_phi_pt))
        assert lhs_max <= rhs_half + 1e-6
        max_pr_ratio = max(max_pr_ratio, lhs_max / rhs_half)

    # Lem. 3.1 Meckes LSI constants
    assert 106.0 * math.sqrt(3.0) <= 184.0
    assert 104.0 * math.sqrt(3.0) <= 181.0
    assert (52.0 ** 2) / 24.0 - 4.0 * math.log(9.0) > 100.0

    # Thm. 1.2 Choi-Holder 3-line SVD identity and bound on random non-Hermitian H
    max_svd_id_err = 0.0
    max_ch_ratio = 0.0
    for d in (2, 3, 4):
        d_a = d * d - 1
        d_b = 3 if d < 4 else 2
        basis = random_traceless_onb(rng, d, max(1, d - 1), hermitian_sym=False)
        m_r = len(basis)
        for map_kind in ("proj_diff", "general_nonherm"):
            if map_kind == "proj_diff":
                def d_map(mat_x: np.ndarray, _b=basis, _d=d, _mr=m_r, _da=d_a) -> np.ndarray:
                    pr = sum(np.vdot(q, mat_x) * q for q in _b)
                    return pr - (_mr / _da) * (mat_x - (np.trace(mat_x) / _d) * np.eye(_d))
            else:
                k_l = [rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)) for _ in range(3)]
                k_r = [rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)) for _ in range(3)]

                def d_map(mat_x: np.ndarray, _kl=k_l, _kr=k_r) -> np.ndarray:
                    return sum(a @ mat_x @ b for a, b in zip(_kl, _kr))

            e_r = np.zeros((d * d, d * d), dtype=complex)
            for a in range(d):
                for b in range(d):
                    eab = np.zeros((d, d), dtype=complex)
                    eab[a, b] = 1.0
                    e_r += np.kron(d_map(eab), eab) / d
            e_r_norm = op_norm(e_r)

            for _ in range(5):
                h_mat = rng.normal(size=(d * d_b, d * d_b)) + 1j * rng.normal(size=(d * d_b, d * d_b))
                assert op_norm(h_mat - h_mat.conj().T) > 0.5
                h_blk = h_mat.reshape(d, d_b, d, d_b)
                dh = np.zeros_like(h_mat)
                for a in range(d):
                    for b in range(d):
                        eab = np.zeros((d, d), dtype=complex)
                        eab[a, b] = 1.0
                        dh += np.kron(d_map(eab), h_blk[a, :, b, :])

                # Exact 3-line SVD identity on random unit vectors
                u_s, s_vals, vh_s = np.linalg.svd(h_mat)
                alpha = rng.normal(size=d * d_b) + 1j * rng.normal(size=d * d_b)
                alpha /= np.linalg.norm(alpha)
                beta = rng.normal(size=d * d_b) + 1j * rng.normal(size=d * d_b)
                beta /= np.linalg.norm(beta)
                a_blk = alpha.reshape(d, d_b)
                b_blk = beta.reshape(d, d_b)
                rhs_sum = 0.0 + 0.0j
                for k_idx, sk in enumerate(s_vals):
                    uk = u_s[:, k_idx].reshape(d, d_b)
                    vk = vh_s[k_idx, :].conj().reshape(d, d_b)
                    pk = math.sqrt(sk) * np.einsum("ai,xi->xa", uk.conj(), a_blk).reshape(-1)
                    qk = math.sqrt(sk) * np.einsum("bi,yi->yb", vk.conj(), b_blk).reshape(-1)
                    rhs_sum += np.vdot(pk, e_r @ qk)
                lhs_val = np.vdot(alpha, dh @ beta)
                max_svd_id_err = max(max_svd_id_err, float(abs(lhs_val - d * rhs_sum)))

                abs_h = (vh_s.conj().T * s_vals) @ vh_s
                abs_hd = (u_s * s_vals) @ u_s.conj().T
                rhs_bnd = d * e_r_norm * math.sqrt(
                    op_norm(ptrace_first(abs_hd, d, d_b)) * op_norm(ptrace_first(abs_h, d, d_b))
                )
                lhs_norm = op_norm(dh)
                assert lhs_norm <= rhs_bnd + 1e-12
                max_ch_ratio = max(max_ch_ratio, lhs_norm / rhs_bnd)

    assert max_svd_id_err < TOL
    return {
        "pass": True,
        "exact_fraction_triples_checked": checked_triples,
        "max_pr_midpoint_ratio": round(max_pr_ratio, 6),
        "max_choi_holder_svd_id_err": max_svd_id_err,
        "max_choi_holder_ratio": round(max_ch_ratio, 6),
    }


def _phi_adj_vec(d: int) -> np.ndarray:
    """|Phi_adj> on (A_O, F_T, B_I, B_O) of dim d^4."""
    d_a = d * d - 1
    bv = bell_vec(d).reshape(d, d)
    t1 = d * np.einsum("ai,fo->afio", bv, bv)
    t2 = np.einsum("af,io->afio", bv, bv)
    return ((t1 - t2) / math.sqrt(d_a)).reshape(-1)


def _undamped_col_sums(d: int, k1: int, m_r: int) -> tuple[float, float, float]:
    """Exact Prop. 5.1(1) column-sum upper bounds for E^{und}."""
    d_a = d * d - 1
    x = k1 / d_a
    y = m_r / d_a
    r_r = (m_r + k1 - 1) / d_a
    g_inv = 1.0 / (1.0 - (k1 - 1) / d_a)
    p_bnd = (1.0 + d ** (-0.5)) / math.sqrt(d_a)
    s_l = d_a ** (-0.5) + p_bnd
    s_r = 1.0 + p_bnd
    e_aa = math.sqrt((1.0 + x) * x) * g_inv + math.sqrt(max(0.0, r_r)) * (
        math.sqrt(g_inv) + math.sqrt(x) * g_inv
    )
    e_ba = math.sqrt(x) * (math.sqrt(g_inv) + math.sqrt(x) * g_inv)
    e_bb_self = p_bnd + s_l + math.sqrt(y) * (s_r + s_l)
    e_bb_up = math.sqrt(x) * (math.sqrt(1.0 + x) + math.sqrt(x) + 2.0 * math.sqrt(k1) * p_bnd)
    e_cb = math.sqrt(k1) * (
        2.0 * math.sqrt(k1) / d_a + (math.sqrt(1.0 + x) + math.sqrt(max(0.0, r_r))) * (p_bnd + s_l)
    )
    e_bc_self = (
        math.sqrt(k1) / d_a * g_inv
        + math.sqrt(x) * g_inv
        + math.sqrt(y) * (math.sqrt(g_inv) + math.sqrt(x) * g_inv)
    )
    col_a = e_aa + e_ba
    col_b = e_bb_self + e_bb_up + e_cb
    col_c = e_aa + e_ba + e_bc_self
    return col_a, col_b, col_c


def check_2_asb63_65_swap_contraction_and_phase() -> dict:
    """Proofs/17 Lems 4.1-4.2, Prop 5.1, Lem 6.1, 5-piece n(a), and proofs/12 Lem 5.2(4) patch."""
    rng = np.random.default_rng(6302)

    # 1. Lem. 4.1 deterministic SWAP-compression (||T_1||, ||T_2|| <= 1)
    max_t1_err = 0.0
    max_t2_err = 0.0
    max_t1_norm = 0.0
    max_t2_norm = 0.0
    for d in (2, 3, 4):
        sw_01 = perm_matrix((1, 0, 2), d)  # SWAP_{A_O, B_I} otimes I_{B_O}
        sw_02 = perm_matrix((2, 1, 0), d)  # I_{B_I} otimes SWAP_{A_O, B_O}
        for m_u in (1, min(3, d * d - 1), min(5, d * d - 1)):
            qs = random_traceless_onb(rng, d, m_u, hermitian_sym=False)
            t1 = np.zeros((d * m_u, d * m_u), dtype=complex)
            t2 = np.zeros((d * m_u, d * m_u), dtype=complex)
            for u in range(m_u):
                for v in range(m_u):
                    qu_qv_d = qs[u] @ qs[v].conj().T
                    qu_d_qv = qs[u].conj().T @ qs[v]
                    for a in range(d):
                        for b in range(d):
                            t1[a * m_u + v, b * m_u + u] = qu_qv_d[a, b]
                            t2[a * m_u + u, b * m_u + v] = qu_d_qv[b, a]
            q_star_cols = np.column_stack([q.conj().reshape(-1) for q in qs])  # |q_u^*>_row
            q_cols = np.column_stack([q.reshape(-1) for q in qs])  # |q_u>_row
            e1 = np.kron(np.eye(d, dtype=complex), q_star_cols)
            e2 = np.kron(np.eye(d, dtype=complex), q_cols)
            max_t1_err = max(max_t1_err, op_norm(t1 - (e1.conj().T @ sw_01 @ e1).conj()))
            max_t2_err = max(max_t2_err, op_norm(t2 - (e2.conj().T @ sw_02 @ e2)))
            n1 = op_norm(t1)
            n2 = op_norm(t2)
            assert n1 <= 1.0 + TOL and n2 <= 1.0 + TOL
            max_t1_norm = max(max_t1_norm, n1)
            max_t2_norm = max(max_t2_norm, n2)
    assert max_t1_err < TOL and max_t2_err < TOL

    # Explicit F_{U,k} factorization & eq. (4.1) at d = 2, K_1 = 2
    d, d_a = 2, 3
    qs = random_traceless_onb(rng, d, 2, hermitian_sym=False)
    f0 = sum(kron_list([q, q.T.reshape(1, 4).conj(), np.eye(4)]) for q in qs)
    f1 = sum(kron_list([q, np.eye(4), q.T.reshape(1, 4).conj()]) for q in qs)
    assert op_norm(f0 @ f1.conj().T) <= 1.0 + TOL
    assert op_norm(ptranspose_first(f0.conj().T @ f0, d, 16)) <= 1.0 + TOL

    phi_adj = _phi_adj_vec(d).reshape(d, d, 4)  # (A_O, F_T, B_k)
    bv_af = bell_vec(d).reshape(d, d)
    # Build R_k(X_k) = d Tr_{F_T}[|Phi^+_{A_O F_T}> X_k <Phi_{adj, k}|]
    x0 = rng.normal(size=(16, 4)) + 1j * rng.normal(size=(16, 4))
    x1 = rng.normal(size=(16, 4)) + 1j * rng.normal(size=(16, 4))
    r0_core = d * np.einsum("af,cfb->acb", bv_af, phi_adj.conj())  # (A_O out, A_O in, B_0 in)
    r0 = np.einsum("acb,pj->apcbj", r0_core, x0).reshape(32, 32)
    r1 = np.einsum("acb,pj->apcjb", r0_core, x1).reshape(32, 32)
    pr_r0 = apply_subspace_proj_first(r0, qs, 16)
    pr_r1 = apply_subspace_proj_first(r1, qs, 16)
    fac_err = max(
        op_norm(pr_r0 - math.sqrt(d / d_a) * np.kron(np.eye(d), x0) @ f0),
        op_norm(pr_r1 - math.sqrt(d / d_a) * np.kron(np.eye(d), x1) @ f1),
    )
    assert fac_err < TOL
    sq = sum(q @ q.conj().T for q in qs)
    x_row = math.sqrt(op_norm(x0 @ x0.conj().T + x1 @ x1.conj().T))
    assert op_norm(pr_r0 + pr_r1) <= math.sqrt((d / d_a) * (op_norm(sq) + 1.0)) * x_row + TOL

    # 2. Lem. 4.2(1) non-Hermitian trivial-slot identity (d = 2 w/ ancilla, and d = 3)
    max_triv_err = 0.0
    for d_t, d_rest in [(2, 2), (3, 1)]:
        da_t = d_t * d_t - 1
        pa_t = _phi_adj_vec(d_t).reshape(d_t, d_t, d_t * d_t)  # (A_O, F_T, B_slot)
        p_adj = np.eye(d_t * d_t, dtype=complex) - bell_proj(d_t)
        # S0: (B_1, rest) -> (A_O, F_T, B_0, B_1, rest)
        # S1: (B_0, rest) -> (A_O, F_T, B_0, B_1, rest)
        eye_b = np.eye(d_t * d_t, dtype=complex)
        eye_r = np.eye(d_rest, dtype=complex)
        s0 = np.einsum("afb,cd,xy->afbcxdy", pa_t, eye_b, eye_r).reshape(
            d_t ** 2 * (d_t ** 4) * d_rest, d_t ** 2 * d_rest
        )
        s1 = np.einsum("afc,bd,xy->afbcxdy", pa_t, eye_b, eye_r).reshape(
            d_t ** 2 * (d_t ** 4) * d_rest, d_t ** 2 * d_rest
        )
        h_ar = rng.normal(size=(d_t * d_rest, d_t * d_rest)) + 1j * rng.normal(
            size=(d_t * d_rest, d_t * d_rest)
        )
        assert op_norm(h_ar - h_ar.conj().T) > 0.5
        assert op_norm(ptranspose_first(h_ar, d_t, d_rest) - h_ar.conj()) > 0.5
        h_blk = h_ar.reshape(d_t, d_rest, d_t, d_rest)
        h_full = np.einsum(
            "axey,fg,pq->afpxegqy",
            h_blk,
            np.eye(d_t, dtype=complex),
            np.eye(d_t ** 4, dtype=complex),
        ).reshape(d_t ** 6 * d_rest, d_t ** 6 * d_rest)
        lhs_01 = s0.conj().T @ h_full @ s1
        h_ta = ptranspose_first(h_ar, d_t, d_rest).reshape(d_t, d_rest, d_t, d_rest)
        mid = np.einsum("ixjy,oq->ioxjqy", h_ta, np.eye(d_t, dtype=complex)).reshape(
            d_t ** 2 * d_rest, d_t ** 2 * d_rest
        )
        padj_r = np.kron(p_adj, eye_r)
        rhs_01 = (1.0 / da_t) * (padj_r @ mid @ padj_r)
        max_triv_err = max(max_triv_err, op_norm(lhs_01 - rhs_01))
        lhs_00 = s0.conj().T @ h_full @ s0
        rhs_00 = np.kron(eye_b, ptrace_first(h_ar, d_t, d_rest) / d_t)
        max_triv_err = max(max_triv_err, op_norm(lhs_00 - rhs_00))
    assert max_triv_err < TOL

    # 3. Prop. 5.1(1) undamped contraction column sums & constants
    s_pt = _undamped_col_sums(40, 3, 3)
    assert all(abs(a - b) < 2e-6 for a, b in zip(s_pt, (0.147010, 0.334977, 0.236684)))
    d40_max = max(
        max(_undamped_col_sums(40, k1, mr))
        for k1 in range(1, 7)
        for mr in range(0, 7 - k1)
    )
    assert d40_max <= 0.3792 < 0.5
    for d_c in (40, 60, 100, 500):
        da_c = d_c * d_c - 1
        k_lim = max(1, da_c // 100)
        for k1 in sorted({1, 2, max(1, k_lim // 4), max(1, k_lim // 2), k_lim}):
            for mr in sorted({0, 1, k_lim // 2, k_lim}):
                z = (k1 + mr) / da_c
                ca, cb, cc = _undamped_col_sums(d_c, k1, mr)
                assert ca <= 3.2273 * math.sqrt(z)
                assert cb <= 5.4471 * math.sqrt(z) + 3.3173 / d_c
                assert cc <= 4.4508 * math.sqrt(z)
                assert max(ca, cb, cc) < 5.5 * math.sqrt(z) + 3.4 / d_c
    bnd_4e3 = 5.5 * math.sqrt(4e-3) + 3.4 / 40.0
    bnd_3e3 = 6.0 * (math.sqrt(3e-3) + 1.0 / 40.0)
    bnd_2e3 = 6.0 * (math.sqrt(2e-3 * 1600.0 / 1599.0) + 1.0 / 40.0)
    assert bnd_4e3 <= 0.4329 < 0.5
    assert bnd_3e3 <= 0.4787 < 0.5
    assert bnd_2e3 <= 0.4185 < 0.5
    assert (Fraction(1, 12) - Fraction(1, 40)) ** 2 == Fraction(49, 14400)
    assert 4.0 * (100.0 / 99.0) * math.sqrt(1.25) <= 4.5174 < 10.0
    assert 4.0 * math.sqrt(1.25) + 2.5 * (1.0 + 40.0 ** (-0.5)) + 2.5 * math.sqrt(0.06) <= 7.9798 < 10.0

    # 4. Lem. 6.1 exact d = 3 vs d = 2 Woodbury coefficient & Lem. 6.2 series
    def woodbury_coeff(dd: int) -> float:
        return (
            9.0 * math.sqrt(3.0)
            + (27.0 * math.sqrt(3.0) / 16.0) * (dd + 2) / (dd * dd)
            + (9.0 * math.sqrt(3.0) / 4.0) * (dd + 2) / dd
        )

    c_d3 = woodbury_coeff(3)
    c_d2 = woodbury_coeff(2)
    assert abs(c_d3 - 219.0 * math.sqrt(3.0) / 16.0) < 1e-13
    assert c_d3 <= 23.7075 <= 23.71 < 25.0
    assert c_d2 > 26.3055 > 25.0
    c_phi = sum((0.25 ** (m - 2)) / math.factorial(m) * 6.0 * (m ** 2.5) * math.log(4 * m) for m in range(2, 30))
    c_3 = sum((0.25 ** (m - 2)) / math.factorial(m) * 6.0 * (m ** 1.5) for m in range(2, 30))
    c_unif = sum((0.25 ** (m - 2)) / math.factorial(m) * 3.0 * (m ** 1.5) for m in range(2, 30))
    assert c_phi <= 46.5001 and c_3 <= 9.9186 and c_unif <= 4.9593

    # 5. Exact Fraction continuity of all 5 n(a) phase pieces
    knots = [Fraction(0), Fraction(1, 2), Fraction(4, 5), Fraction(16, 5), Fraction(11, 3)]
    pieces = [
        lambda a: Fraction(2),
        lambda a: Fraction(5, 3) + Fraction(2, 3) * a,
        lambda a: Fraction(9, 5) + Fraction(1, 2) * a,
        lambda a: Fraction(11, 7) + Fraction(4, 7) * a,
        lambda a: Fraction(11, 6) + Fraction(1, 2) * a,
    ]
    expected_vals = [Fraction(2), Fraction(2), Fraction(11, 5), Fraction(17, 5), Fraction(11, 3)]
    for idx, k in enumerate(knots):
        assert pieces[idx](k) == expected_vals[idx]
        if idx > 0:
            assert pieces[idx - 1](k) == pieces[idx](k)
        assert n_bt_exact(k) == expected_vals[idx]
        assert n_bt_exact(k) >= Fraction(7, 4) + Fraction(1, 2) * k
    assert n_bt_exact(Fraction(1, 2)) == Fraction(7, 4) + Fraction(1, 4)
    assert n_bt_exact(Fraction(1)) == Fraction(23, 10)
    assert n_bt_exact(Fraction(2)) == Fraction(14, 5)
    # Cross-check against Thm 3 (theta=(1+a)/3) and Thm 4 (theta=(1+a)/7)
    for a_test in [Fraction(1, 2), Fraction(2, 3), Fraction(4, 5)]:
        th = (1 + a_test) / 3
        assert min(2 - th + a_test, (3 + th) / 2 + a_test / 2) == n_bt_exact(a_test)
    for a_test in [Fraction(16, 5), Fraction(17, 5), Fraction(11, 3)]:
        th = (1 + a_test) / 7
        assert min(2 - 3 * th + a_test, (3 + th) / 2 + a_test / 2) == n_bt_exact(a_test)

    # 6. proofs/12 Lem. 5.2(4) |R|^{3/2}/d^3 scaling & vector identity check
    for th in [Fraction(1, 3), Fraction(1, 2), Fraction(3, 5)]:
        exp_val = (7 * th - 5) / 2
        assert exp_val <= Fraction(-2, 5)
    assert (7 * Fraction(3, 5) - 5) / 2 == Fraction(-2, 5)
    assert (7 * Fraction(5, 7) - 5) / 2 == Fraction(0)

    d_p, r_sz = 3, 2
    da_p = d_p * d_p - 1
    vs = [haar_su(rng, d_p) for _ in range(r_sz)]
    v_hats = []
    for v in vs:
        vr = v - (np.trace(v) / d_p) * np.eye(d_p)
        v_hats.append(vr / math.sqrt(np.real(np.trace(vr.conj().T @ vr)) / d_p))
    gens = [vh.conj() for vh in v_hats] + [vh.T for vh in v_hats]
    q_sym: list[np.ndarray] = []
    for g in gens:
        w = g.copy()
        for q in q_sym:
            w -= np.vdot(q, w) * q
        q_sym.append(w / np.linalg.norm(w, "fro"))
    assert len(q_sym) == 2 * r_sz
    pi_k = np.kron(bell_proj(d_p), np.eye(d_p))  # on (A_O, B_I, B_O)
    pr_pik = apply_subspace_proj_first(pi_k, q_sym, d_p * d_p).reshape(
        d_p, d_p * d_p, d_p, d_p * d_p
    )
    pa_p = _phi_adj_vec(d_p).reshape(d_p, d_p, d_p * d_p)
    sq_c = sum(q.conj() @ q.T for q in q_sym)
    max_w_err = 0.0
    col_sq = 0.0
    for vh in v_hats:
        # Unit-normalized <v_hat|_{A_O F_T} with |v_hat> = (1/sqrt(d)) sum vh_{o,i} |i, o>
        bra_v = vh.T.conj() / math.sqrt(d_p)
        # Direct matrix form on (A_O, F_T, B_k):
        pr_pik_af = np.einsum("abce,fg->afbcge", pr_pik, np.eye(d_p, dtype=complex)).reshape(
            d_p ** 4, d_p ** 4
        )
        ket = pr_pik_af @ _phi_adj_vec(d_p)
        w_lhs = np.einsum("af,afb->b", bra_v, ket.reshape(d_p, d_p, d_p * d_p))
        mat_rhs = (sq_c @ vh.conj().T - (1.0 / d_p) * vh.conj().T) / (d_p * math.sqrt(d_p * da_p))
        w_rhs = mat_rhs.reshape(-1)
        max_w_err = max(max_w_err, float(np.linalg.norm(w_lhs - w_rhs)))
        col_sq += float(np.linalg.norm(w_lhs) ** 2)
    assert max_w_err < TOL
    col_norm = math.sqrt(col_sq)
    assert col_norm <= (12 * r_sz + 1) * math.sqrt(r_sz) / (d_p ** 2 * math.sqrt(da_p)) + TOL

    return {
        "pass": True,
        "max_T1_norm": round(max_t1_norm, 6),
        "max_T2_norm": round(max_t2_norm, 6),
        "max_trivial_slot_err": max_triv_err,
        "undamped_z4e3_d40": round(bnd_4e3, 6),
        "undamped_loose_z3e3_d40": round(bnd_3e3, 6),
        "lem61_d3_coeff": round(c_d3, 6),
        "lem61_d2_coeff": round(c_d2, 6),
        "p12_lem52_4_vec_err": max_w_err,
        "p12_lem52_4_exp_theta35": "-2/5",
    }


def _orth_proj_from_cols(cols: np.ndarray, tol: float = 1e-10) -> tuple[np.ndarray, int]:
    u, s, _ = np.linalg.svd(cols, full_matrices=False)
    rank = int(np.sum(s > tol))
    u_r = u[:, :rank]
    return u_r @ u_r.conj().T, rank


def check_3_asb66_67_weak_sar_and_depth2() -> dict:
    """Proofs/18 Thm 1 (Lemma W_1), Thm 2, Cor 2b: weak SAR, Repair A, teleportation & constants."""
    rng = np.random.default_rng(6603)
    max_y_err = 0.0
    max_adj_perp = 0.0
    max_repair_a_err = 0.0
    min_mlam_ev = float("inf")

    for d in (2, 3, 4):
        d2 = d * d
        d4 = d2 * d2
        bp = bell_proj(d)
        bv = bell_vec(d)
        padj = np.eye(d2, dtype=complex) - bp
        p0 = np.kron(padj, bp)
        p1 = np.kron(padj, padj)
        p01 = p0 + p1

        # Build Y_1_raw on (I, O, R) of dim d^3
        sw = swap_matrix(d)
        pi_ir = np.transpose(
            np.kron(bp, np.eye(d, dtype=complex)).reshape(d, d, d, d, d, d),
            axes=(0, 2, 1, 3, 5, 4),
        ).reshape(d ** 3, d ** 3)
        sw_or = np.kron(np.eye(d, dtype=complex), sw)
        y1_raw = pi_ir - (1.0 / d) * sw_or
        padj_r = np.kron(padj, np.eye(d, dtype=complex))
        y1_ior = padj_r @ y1_raw @ padj_r
        y1 = np.kron(y1_ior, np.eye(d, dtype=complex))

        # Four operator identities (Step 3)
        max_y_err = max(max_y_err, float(abs(np.trace(y1_ior))))
        ev_y1 = np.linalg.eigvalsh(0.5 * (y1 + y1.conj().T) + (1.0 / d) * p01)
        assert float(ev_y1[0]) >= -TOL
        max_y_err = max(max_y_err, op_norm(p0 @ y1 @ p0))
        y1_01 = p0 @ y1 @ p1
        max_y_err = max(max_y_err, op_norm(y1_01 @ y1_01.conj().T - (2.0 / d2) * p0))

        # |Omega_adj> on (I, O, R, F)
        t_irof = np.einsum("ir,of->iorf", bv.reshape(d, d), bv.reshape(d, d)).reshape(-1)
        t_iorf = np.kron(bv, bv)
        omega_adj = (d * t_irof - t_iorf) / math.sqrt(d2 - 1)
        assert abs(np.linalg.norm(omega_adj) - 1.0) < TOL
        max_y_err = max(max_y_err, float(np.linalg.norm(y1 @ omega_adj - omega_adj)))

        # Full 4-copy adj-isotypic subspace of V_I otimes V_O^* otimes V_R^* otimes V_F
        sl_basis = random_traceless_onb(rng, d, d2 - 1, hermitian_sym=False)
        # In im(P_1): |X^*>>_{IO} |Y>_{RF} <-> X^dag otimes Y
        # Phi_L(A otimes B) = A B - Tr(AB)/d I; Phi_R(A otimes B) = B A - Tr(BA)/d I
        adj_p1_cols = []
        adj_0a_cols = []
        adj_0b_cols = []
        for e in sl_basis:
            # Adjoint of Phi_L applied to e: sum_{u,v} <e, u v> (u otimes v)
            # In basis |i,o,r,f>: |X^*>> = sum X^*_{oi} |i,o> = (X^dag)_{io} |i,o>
            # So A otimes B maps to sum A_{io} B_{fr} |i,o,r,f> / sqrt(d)
            col_l = np.zeros((d, d, d, d), dtype=complex)
            col_r = np.zeros((d, d, d, d), dtype=complex)
            for i_idx in range(d):
                for o_idx in range(d):
                    for r_idx in range(d):
                        for f_idx in range(d):
                            # <(E_{io} E_{fr}), e>^* = e_{ir} delta_{of} - (1/d) delta_{ir} delta_{of} Tr(e)
                            if o_idx == f_idx:
                                col_l[i_idx, o_idx, r_idx, f_idx] = e[i_idx, r_idx]
                            if i_idx == r_idx:
                                col_r[i_idx, o_idx, r_idx, f_idx] = e[f_idx, o_idx]
            adj_p1_cols.append(p1 @ col_l.reshape(-1))
            adj_p1_cols.append(p1 @ col_r.reshape(-1))
            adj_0a_cols.append(np.kron(e.reshape(-1), bv))
            adj_0b_cols.append(np.kron(bv, e.T.reshape(-1)))

        pi_adj_p1, rank_adj_p1 = _orth_proj_from_cols(np.column_stack(adj_p1_cols))
        expected_adj_p1 = (d2 - 1) if d == 2 else 2 * (d2 - 1)
        assert rank_adj_p1 == expected_adj_p1
        pi_adj_all, rank_adj_all = _orth_proj_from_cols(
            np.column_stack(adj_p1_cols + adj_0a_cols + adj_0b_cols)
        )
        assert rank_adj_all == expected_adj_p1 + 2 * (d2 - 1)

        # Build SWAP_{IF} and SWAP_{OR} on (I, O, R, F)
        sw_if = perm_matrix((3, 1, 2, 0), d)
        sw_or_4 = perm_matrix((0, 2, 1, 3), d)
        p_sym_if = 0.5 * (np.eye(d4) + sw_if)
        p_alt_if = 0.5 * (np.eye(d4) - sw_if)
        p_sym_or = 0.5 * (np.eye(d4) + sw_or_4)
        p_alt_or = 0.5 * (np.eye(d4) - sw_or_4)

        if d >= 3:
            p_sa = p_sym_if @ p_alt_or
            p_as = p_alt_if @ p_sym_or
            # Subtract the unique adj copy inside Sym^2(I,F) otimes Alt^2(O^*,R^*)
            pi_r211 = p_sa @ (np.eye(d4) - pi_adj_all) @ p_sa
            pi_r112 = p_as @ (np.eye(d4) - pi_adj_all) @ p_as
            dim_r211 = (d2 - 4) * (d2 - 1) // 4
            assert abs(np.real(np.trace(pi_r211)) - dim_r211) < 1e-9
            assert op_norm(pi_r211 @ pi_r211 - pi_r211) < 1e-9

        # Test random NON-HERMITIAN traceless unitaries V
        omega = np.exp(2j * math.pi / d)
        specs = []
        if d == 2:
            specs.append(np.exp(0.37j) * np.diag([1.0, -1.0]))
            specs.append(np.exp(1.13j) * np.diag([1.0, -1.0]))
        elif d == 3:
            specs.append(np.diag([1.0, omega, omega ** 2]))
            specs.append(np.exp(0.41j) * np.diag([1.0, omega, omega ** 2]))
        else:
            specs.append(np.diag([1.0, omega, omega ** 2, omega ** 3]))
            specs.append(np.diag([1.0, -1.0, np.exp(0.7j), -np.exp(0.7j)]))

        for diag_v in specs:
            for _ in range(3):
                g = haar_su(rng, d)
                v_mat = g @ diag_v @ g.conj().T
                assert abs(np.trace(v_mat)) < TOL
                assert op_norm(v_mat - v_mat.conj().T) > 0.2
                ket_vs_un = v_mat.conj().T.reshape(-1)  # |V^*>> = sum V^*_{oi} |i,o>
                ket_v = v_mat.T.reshape(-1) / math.sqrt(d)  # |V> = (1/sqrt(d)) sum V_{fr} |r,f>
                psi_v = np.kron(ket_vs_un, ket_v)
                assert abs(np.vdot(psi_v, psi_v) - d) < TOL
                assert float(np.linalg.norm(p1 @ psi_v - psi_v)) < TOL
                assert abs(np.vdot(omega_adj, psi_v) - math.sqrt(d / (d2 - 1))) < TOL
                max_adj_perp = max(max_adj_perp, float(np.linalg.norm(pi_adj_all @ psi_v)))
                if d >= 3:
                    tr_v2_sq = abs(np.trace(v_mat @ v_mat)) ** 2
                    target = 0.25 * (d - tr_v2_sq / d)
                    ov_r211 = float(np.real(np.vdot(psi_v, pi_r211 @ psi_v)))
                    ov_sa = float(np.real(np.vdot(psi_v, p_sa @ psi_v)))
                    ov_as = float(np.real(np.vdot(psi_v, p_as @ psi_v)))
                    ov_r112 = float(np.real(np.vdot(psi_v, pi_r112 @ psi_v)))
                    max_repair_a_err = max(
                        max_repair_a_err,
                        abs(ov_r211 - target),
                        abs(ov_sa - target),
                        abs(ov_as - target),
                        abs(ov_r112 - target),
                    )
                if d == 4:
                    p_aa = p_alt_if @ p_alt_or
                    tr_v2_sq = abs(np.trace(v_mat @ v_mat)) ** 2
                    ov_aa = float(np.real(np.vdot(psi_v, p_aa @ psi_v)))
                    assert abs(ov_aa - 0.25 * (d - 2.0 + tr_v2_sq / d)) < TOL
                    assert ov_aa <= 0.5 * (d - 1.0) + TOL

        # Explicit dual witness PSD check M(lam) >= 0 on d = 2, 3 (clock orbit: Tr(V^2) = 0 for d=3)
        if d in (2, 3):
            pi_triv = np.outer(omega_adj, omega_adj.conj())
            if d == 2:
                pi_big = p1 - pi_triv - pi_adj_p1
                tilde_o = pi_triv + (2.0 / 5.0) * pi_big
            else:
                pi_27 = p1 - pi_triv - pi_adj_p1 - pi_r211 - pi_r112
                # Clock orbit has Tr(V^2)=0 => mu_10 = mu_10bar = 1/5; trace=7 => mu_27=(7-4)/27=1/9
                tilde_o = pi_triv + (1.0 / 5.0) * (pi_r211 + pi_r112) + (1.0 / 9.0) * pi_27
            m0 = p1 - tilde_o
            for lam in (0.05, 0.25, 1.0, 4.0, 15.0):
                m_lam = m0 + lam * (y1 - tilde_o) + (9.0 * lam * lam / (4.0 * d2)) * p01
                ev = np.linalg.eigvalsh(0.5 * (m_lam + m_lam.conj().T))
                min_mlam_ev = min(min_mlam_ev, float(ev[0]))
                assert float(ev[0]) >= -1e-12

            # Primal 1-slot offline combs verify L >= (d^2 / 9) S^2
            o_i = (d / (d2 - 1)) * p0
            o_tr0 = (d / (d2 - 1)) * tilde_o
            for _ in range(10):
                # Random twirled-causality comb Tr_F(C) = (1/d) I_{IOR} via random CPTP IOR -> F
                u_ret = haar_unitary(rng, d ** 4)
                v_iso = u_ret[:, : d ** 3].reshape(d, d ** 3, d ** 3)  # (F, env, IOR)
                c_mat = np.einsum("fex,gey->xfyg", v_iso, v_iso.conj()).reshape(d4, d4) / d
                f_i = float(np.real(np.trace(o_i @ c_mat))) / d
                s_val = float(np.real(np.trace(o_tr0 @ c_mat))) / d
                l_val = 1.0 - f_i - s_val
                assert l_val >= (d2 / 9.0) * (s_val ** 2) - 1e-12

    assert max_y_err < TOL and max_adj_perp < TOL and max_repair_a_err < TOL

    # Exact Fraction irrep discriminants < 9/4 and ||tilde O_perp|| <= 9/(2 d^2)
    def disc(dd: int, mu_r: Fraction) -> Fraction:
        return (1 + dd * mu_r) ** 2 / (4 * (1 - mu_r))

    assert disc(2, Fraction(2, 5)) == Fraction(27, 20) < Fraction(9, 4)
    assert disc(3, Fraction(7, 27)) == Fraction(16, 15) < Fraction(9, 4)
    assert disc(3, Fraction(1, 5)) == Fraction(4, 5) < Fraction(9, 4)
    assert disc(4, Fraction(9, 32)) == Fraction(289, 184) < Fraction(9, 4)
    for dd in range(4, 15):
        mu_22 = Fraction(4 * (dd * dd - 2), dd * dd * (dd + 3) * (dd - 1))
        mu_211 = Fraction(1, dd * dd - 4)
        mu_1111 = Fraction(2 * (dd - 1) ** 2, dd ** 3 * (dd - 3))
        for mr in (mu_22, mu_211, mu_1111):
            assert disc(dd, mr) < Fraction(9, 4)
            assert mr <= Fraction(9, 2 * dd * dd)

    # Thm. 2 Pauli teleportation identity for non-Hermitian V (d = 2, 3)
    max_tele_err = 0.0
    for d in (2, 3):
        paulis = wh_paulis(d)
        bv = bell_vec(d)
        state_4 = np.kron(bv, bv).reshape(d, d, d, d)  # (R', X', R, X)
        w = haar_su(rng, d)
        g = haar_su(rng, d)
        omega = np.exp(2j * math.pi / d)
        v_nh = g @ (np.exp(0.51j) * np.diag([omega ** j for j in range(d)])) @ g.conj().T
        assert op_norm(v_nh - v_nh.conj().T) > 0.2
        ket_v = v_nh.T.reshape(-1) / math.sqrt(d)

        for pk in paulis:
            psi_k = np.kron(np.eye(d), pk.conj()) @ bv  # on (X', R)
            # Class 2 teleportation
            st_w = np.einsum("ax,rxyb->rayb", w.conj().T, state_4)
            post = np.einsum("ay,rayb->rb", psi_k.conj().reshape(d, d), st_w).reshape(-1)
            tgt = (np.kron(np.eye(d), pk @ w.conj().T) @ bv) / d
            max_tele_err = max(max_tele_err, float(np.linalg.norm(post - tgt)))

            # SU(d) phase adjustment U_{W,k} = e^{i theta_k} W P_k^dag
            raw_u = w @ pk.conj().T
            ph = np.linalg.det(raw_u) ** (-1.0 / d)
            u_wk = ph * raw_u
            assert abs(np.linalg.det(u_wk) - 1.0) < TOL
            lhs_v = np.kron((pk @ w.conj().T).conj(), np.eye(d)) @ ket_v
            rhs_v = ph.conj() * ((v_nh @ u_wk).T.reshape(-1) / math.sqrt(d))
            max_tele_err = max(max_tele_err, float(np.linalg.norm(lhs_v - rhs_v)))
            lhs_i = np.kron((pk @ w.conj().T).conj(), np.eye(d)) @ bv
            rhs_i = ph.conj() * (u_wk.T.reshape(-1) / math.sqrt(d))
            max_tele_err = max(max_tele_err, float(np.linalg.norm(lhs_i - rhs_i)))

            # Class 3 teleportation
            st_g = np.einsum("ax,cy,rxyb->racb", g.conj().T, g.T, state_4)
            post_g = np.einsum("ac,racb->rb", psi_k.conj().reshape(d, d), st_g).reshape(-1)
            tgt_g = (np.kron(np.eye(d), g @ pk @ g.conj().T) @ bv) / d
            max_tele_err = max(max_tele_err, float(np.linalg.norm(post_g - tgt_g)))
    assert max_tele_err < 1e-14

    # Safe constants (Thm. 2 and Cor. 2b)
    c_ts = max(384.0 / 5.0, 3104.0 / 45.0 + math.sqrt(65536.0 / 45.0), math.sqrt(2.0))
    assert 107.14 < c_ts < 107.140005 < 108.0
    c_ts1 = 1.2e-4 / (2.0 * 108.0)
    c_ts2 = c_ts1 ** 2
    c_sym = min((c_ts1 / 4.0) ** (1.0 / 3.0), (c_ts2 / 16.0) ** 0.2, 1.0 / (16.0 * 108.0 ** 2))
    assert c_ts1 > 5.55e-7
    assert c_ts2 > 3.08e-13
    assert c_sym > 5.35e-6

    # Cor. 2b parallel Layer-3 exact assembly (d >= 8, 2 <= b_2 <= d/4, q_B eps <= 1)
    # 15/64 * Delta <= (16/3)*(32 q_B eps / Delta) + 9*sqrt(e)*sqrt(b_1 q_B eps)/d
    #                  + (3*e + 0.5*e + sqrt(e))*sqrt(q_B eps) + 0.5 * err_b2(d=8)
    e_val = math.e
    fac = 64.0 / 15.0
    a_par = fac * (16.0 / 3.0) * 32.0  # coeff of q_B eps
    b_par_1 = fac * 9.0 * math.sqrt(e_val)
    # Class 3: 0.5 * (sum N_00 + 2 sqrt(b_2 sum N_00)) with sum N_00 <= e q_B eps, plus Class 2 3e q_B eps
    # Worst-case d = 8, b_2 / d <= 1/4:
    c_par_2_qbeps = fac * (3.0 * e_val + 0.5 * e_val + math.sqrt(e_val)) + math.sqrt(a_par)
    c_par_2_b2 = fac * 0.5 * (
        (2.0 * 8.0 ** 2 / 63.0 ** 2) + 2.0 + 0.25 + (2.0 * 64.0 + 1.0) / 63.0 ** 2 * 8.0 + 4.5 * 8.0 / 63.0
    )
    assert b_par_1 < 64.0 and c_par_2_qbeps < 80.0 and c_par_2_b2 < 80.0

    return {
        "pass": True,
        "max_Y1_identity_err": max_y_err,
        "max_adj_orth_err": max_adj_perp,
        "max_repair_a_err": max_repair_a_err,
        "min_M_lambda_ev": min_mlam_ev,
        "max_pauli_teleport_err": max_tele_err,
        "C_ts_exact": round(c_ts, 6),
        "c_ts1_gt_555e7": c_ts1 > 5.55e-7,
        "c_ts2_gt_308e13": c_ts2 > 3.08e-13,
        "c_sym_gt_535e6": c_sym > 5.35e-6,
        "C_par2_safe_80": True,
    }


def _single_qubit_cliffords() -> list[np.ndarray]:
    """Generate the 24 single-qubit Clifford unitaries (exact unitary 2-design)."""
    h = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=complex) / math.sqrt(2.0)
    s = np.array([[1.0, 0.0], [0.0, 1.0j]], dtype=complex)
    group: list[np.ndarray] = [np.eye(2, dtype=complex)]
    queue = [np.eye(2, dtype=complex)]
    while queue:
        cur = queue.pop()
        for gen in (h, s):
            cand = gen @ cur
            if not any(abs(abs(np.trace(g.conj().T @ cand)) - 2.0) < 1e-10 for g in group):
                group.append(cand)
                queue.append(cand)
    assert len(group) == 24
    return group


def check_4_asb68_71_linear_depth2_ub1_ub2_ub4() -> dict:
    """Proofs/18 Lem N, Thm 3, UB-1 (Thm 4), UB-2 (Thm 5), UB-4 (Thm 6)."""
    rng = np.random.default_rng(6804)

    # 1. 16-term S_2 x S_2 Weingarten vs exact Gram inverse (d = 3, 4) & Lem. N eq. (5.3)-(5.4)
    max_wg_err = 0.0
    for d in (2, 3, 4):
        d2 = d * d
        gram2 = np.array([[d2, d], [d, d2]], dtype=float)
        wg2 = np.linalg.inv(gram2)
        wg_exact = np.array([[1.0, -1.0 / d], [-1.0 / d, 1.0]]) / (d2 - 1.0)
        max_wg_err = max(max_wg_err, op_norm(wg2 - wg_exact))
        gram16 = np.kron(gram2, gram2)
        wg16 = np.kron(wg_exact, wg_exact)
        max_wg_err = max(max_wg_err, op_norm(gram16 @ wg16 - np.eye(4)))

        # Compare 16-term sum against explicit eq. (5.3) on factorized/random unit vectors
        # Subsystems: (R, I_1, I_2) of dim d^3 and (O_1, O_2, F) of dim d^3
        bp = bell_proj(d)
        eye_d = np.eye(d, dtype=complex)
        p1 = np.kron(bp, eye_d)
        p2 = np.transpose(
            np.kron(bp, eye_d).reshape(d, d, d, d, d, d), axes=(0, 2, 1, 3, 5, 4)
        ).reshape(d ** 3, d ** 3)
        q1 = np.transpose(
            np.kron(bp, eye_d).reshape(d, d, d, d, d, d), axes=(0, 2, 1, 3, 5, 4)
        ).reshape(d ** 3, d ** 3)  # Pi^+_{O_1 F}
        q2 = np.kron(eye_d, bp)  # Pi^+_{O_2 F}
        eye3 = np.eye(d ** 3, dtype=complex)
        c_ops = {(0, 0): d2 * (p1 @ p2), (0, 1): d * p1, (1, 0): d * p2, (1, 1): eye3}
        r_ops = {(0, 0): d2 * (q1 @ q2), (0, 1): d * q1, (1, 0): d * q2, (1, 1): eye3}

        # Evaluate <psi|op|psi> via tensor contraction (d^3 x d^3 matrix) to stay instant at d = 4
        psi = rng.normal(size=(d ** 3, d ** 3)) + 1j * rng.normal(size=(d ** 3, d ** 3))
        psi /= np.linalg.norm(psi, "fro")
        # Tr((C otimes R) |psi><psi|) = sum psi^*_{ab} C_{ac} R_{bd} psi_{cd} = Tr(psi^dag C psi R^T)
        lhs16 = 0.0 + 0.0j
        for sr, tr, sc, tc in itertools.product((0, 1), repeat=4):
            w_val = wg2[sr, sc] * wg2[tr, tc]
            term = np.trace(psi.conj().T @ c_ops[(sc, tc)] @ psi @ r_ops[(sr, tr)].T)
            lhs16 += w_val * term
        lhs16 *= (d2 - 1.0) ** 2

        def exp_cr(cm: np.ndarray, rm: np.ndarray) -> complex:
            return complex(np.trace(psi.conj().T @ cm @ psi @ rm.T))

        rhs53 = (
            (d ** 4) * exp_cr(p1 @ p2, q1 @ q2)
            + exp_cr(eye3, eye3)
            + d2 * exp_cr(p1, q1)
            + d2 * exp_cr(p2, q2)
            + exp_cr(p1, q2)
            + exp_cr(p2, q1)
            - d2 * (
                exp_cr(p1 @ p2, q1)
                + exp_cr(p1 @ p2, q2)
                + exp_cr(p1, q1 @ q2)
                + exp_cr(p2, q1 @ q2)
            )
            + (exp_cr(p1 @ p2, eye3) + exp_cr(eye3, q1 @ q2))
            - exp_cr(p1 + p2, eye3)
            - exp_cr(eye3, q1 + q2)
        )
        max_wg_err = max(max_wg_err, float(abs(lhs16 - rhs53)))

        # Check eq. (5.4) with tilde_sigma = 0.5 * |psi><psi| (Tr = 0.5)
        val = 0.5 * lhs16 / ((d2 - 1.0) ** 2)
        f1 = 0.5 * float(np.real(exp_cr(p1, q1)))
        f2 = 0.5 * float(np.real(exp_cr(p2, q2)))
        ub54 = (d2 * math.sqrt(f1 * f2) + 0.5 * (4.0 * d + 4.0 + 2.0 / d)) / ((d2 - 1.0) ** 2)
        assert -float(np.real(val)) <= ub54 + 1e-13

    # Exact Clifford 2-design verification of Lem. N eq. (5.3) at d = 2
    cliffs = _single_qubit_cliffords()
    psi_2 = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
    psi_2 /= np.linalg.norm(psi_2, "fro")
    psi_t = psi_2.reshape(2, 2, 2, 2, 2, 2)  # (R, I1, I2, O1, O2, F)
    # Build (V^*>>_{I1 O1}) (V^*>>_{I2 O2}) contraction -> <V2|rho(V1,V2)|V1>
    v_vecs = np.array([v.T.reshape(-1) / math.sqrt(2.0) for v in cliffs])  # (24, 4) |V>_{RF}
    vs_vecs = np.array([v.conj().T.reshape(-1) for v in cliffs])  # (24, 4) |V^*>>_{IO}
    # alpha[a, b, r, f] = <V_a^*>>_{I1 O1} <V_b^*>>_{I2 O2} |psi>
    psi_rf_io = np.transpose(psi_t, (0, 5, 1, 3, 2, 4)).reshape(4, 4, 4)
    amp = np.einsum("ai,bj,xij->abx", vs_vecs.conj(), vs_vecs.conj(), psi_rf_io)
    ov_v2 = np.einsum("bx,abx->ab", v_vecs.conj(), amp)
    ov_v1 = np.einsum("ax,abx->ab", v_vecs.conj(), amp)
    ip_12 = v_vecs.conj() @ v_vecs.T  # <V_a|V_b>
    # rho(V1, V2) = Tr_{IO}[(|V1^*>><<V1^*| otimes |V2^*>><<V2^*|) C], with C = d^2 tilde_sigma
    design_avg = 4.0 * complex(np.mean(ip_12 * ov_v2 * ov_v1.conj()))
    bp2 = bell_proj(2)
    e2 = np.eye(2, dtype=complex)
    p1_2 = np.kron(bp2, e2)
    p2_2 = np.transpose(np.kron(bp2, e2).reshape(2, 2, 2, 2, 2, 2), (0, 2, 1, 3, 5, 4)).reshape(8, 8)
    q1_2 = p2_2.copy()
    q2_2 = np.kron(e2, bp2)
    wg2_2 = np.linalg.inv(np.array([[4.0, 2.0], [2.0, 4.0]]))
    c2 = {(0, 0): 4 * (p1_2 @ p2_2), (0, 1): 2 * p1_2, (1, 0): 2 * p2_2, (1, 1): np.eye(8)}
    r2 = {(0, 0): 4 * (q1_2 @ q2_2), (0, 1): 2 * q1_2, (1, 0): 2 * q2_2, (1, 1): np.eye(8)}
    wg_avg = sum(
        wg2_2[sr, sc] * wg2_2[tr, tc] * np.trace(psi_2.conj().T @ c2[(sc, tc)] @ psi_2 @ r2[(sr, tr)].T)
        for sr, tr, sc, tc in itertools.product((0, 1), repeat=4)
    )
    max_wg_err = max(max_wg_err, float(abs(design_avg - wg_avg)))
    assert max_wg_err < TOL

    # 2. Thm. 3 constant C_joint' (< 1.08e9)
    c_r_exact = 0.0004 / (8.0 * math.log(9.0))
    assert c_r_exact > 2.275e-5
    d_min = max(400, math.ceil(math.sqrt(32.0 / c_r_exact)))
    assert d_min == 1186
    c_m_exact = 848.0 / 3.0 + 856.4439 * math.sqrt(c_r_exact) + 192.0 * (math.exp(0.125) - 1.125) * c_r_exact / 16.0
    c_m_ceil = 283.0 + 857.0 * math.sqrt(c_r_exact) + 1.6 * c_r_exact / 16.0
    assert c_m_exact <= 286.7522 and c_m_ceil <= 287.0882 <= 287.09
    a_c = math.sqrt(8.0 * math.log(9.0)) + 8.0 / d_min
    c_g2_exact = 32.0 * (a_c ** 2 + 4.0 * a_c * math.sqrt(math.pi) + 8.0) + 64.0 * (a_c ** 4 + 64.0) * c_r_exact
    assert c_g2_exact <= 1773.57 <= 2550.0

    def c_joint_prime(cm: float, cr_lb: float, cg2: float, dd: int = 1186) -> float:
        # From eq. (5.6) + Lem. GS(2) assembly at q_2 <= floor(d/2) + 1:
        # 4 * ((32/3)*(2 + 2*cm/cr_lb + 1) + (296/27)*cg2 + 7) + 4*dd^2/(dd^2-1) + 104
        tail_q = 4.0 * (41.0 + dd ** 4) * 2.0 * math.exp(-1e-4 * dd * dd) * (dd ** 2)
        q1_coeff = 4.0 * ((32.0 / 3.0) * (2.0 + 2.0 * cm / cr_lb + 1.0) + (296.0 / 27.0) * cg2)
        q2_coeff = (
            4.0 * ((32.0 / 3.0) * (2.0 * cm / cr_lb + 1.0) + (296.0 / 27.0) * cg2 + 7.0)
            + 4.0 * (dd ** 2) / (dd ** 2 - 1.0)
            + 104.0
        )
        return max(160.0, q1_coeff, q2_coeff, tail_q)

    c_jp_safe = c_joint_prime(287.09, 2.275e-5, 2550.0)
    assert c_jp_safe < 1.08e9
    assert c_jp_safe > 1.076e9
    assert 49.0 / 3.0 < 17.0  # UB-1 C_int

    # 3. UB-1 exact 1-call-to-A Stinespring switch on strongly non-unital A and mixed B (d = 2, 3)
    max_ub1_err = 0.0
    for d in (2, 3):
        ka = random_nonunital_kraus(rng, d, p_ad=0.6)
        a_id = sum(k @ (np.eye(d) / d) @ k.conj().T for k in ka)
        assert op_norm(a_id - np.eye(d) / d) > 0.05
        rank_b = d * d
        kb = random_cptp_kraus(rng, d, rank_b)
        # Build Stinespring isometry W_B: T -> T otimes E, extend to unitary U_B in U(d * rank_b)
        w_b = np.zeros((d * rank_b, d), dtype=complex)
        for idx, k in enumerate(kb):
            for col in range(d):
                w_b[:, col] += np.kron(k[:, col], np.eye(rank_b)[:, idx])
        assert op_norm(w_b.conj().T @ w_b - np.eye(d)) < TOL
        # Extend W_B to full unitary U_B with U_B(|psi>|0>_E) = W_B|psi>
        cols_0 = [col * rank_b for col in range(d)]
        q_full, _ = np.linalg.qr(
            np.hstack([w_b, rng.normal(size=(d * rank_b, d * rank_b - d)) + 1j * rng.normal(size=(d * rank_b, d * rank_b - d))])
        )
        # Fix first d columns exactly to w_b via orthogonal complement
        u_b = np.zeros((d * rank_b, d * rank_b), dtype=complex)
        u_b[:, cols_0] = w_b
        other_cols = [c for c in range(d * rank_b) if c not in cols_0]
        comp = q_full[:, d:]
        comp -= w_b @ (w_b.conj().T @ comp)
        q_comp, _ = np.linalg.qr(comp)
        u_b[:, other_cols] = q_comp
        assert op_norm(u_b.conj().T @ u_b - np.eye(d * rank_b)) < 1e-13

        # Circuit: append |0>_E -> ctrl-|1>_C(U_B) -> A on T -> ctrl-|0>_C(U_B) -> Tr_E
        # Effective Kraus on (C, T) for (i, e):
        e0_ket = np.eye(rank_b, dtype=complex)[:, 0]
        app_e0 = np.kron(np.eye(d, dtype=complex), e0_ket[:, None])  # (d*rank_b, d)
        p0_c = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
        p1_c = np.array([[0.0, 0.0], [0.0, 1.0]], dtype=complex)
        j_sim = np.zeros(((2 * d) ** 2, (2 * d) ** 2), dtype=complex)
        for l_a in ka:
            l_te = np.kron(l_a, np.eye(rank_b, dtype=complex))
            b0 = u_b @ l_te @ app_e0  # (d*rank_b, d)
            b1 = l_te @ u_b @ app_e0  # (d*rank_b, d)
            for e_idx in range(rank_b):
                k0 = b0[e_idx::rank_b, :]
                k1 = b1[e_idx::rank_b, :]
                m_ct = np.kron(p0_c, k0) + np.kron(p1_c, k1)
                vec = m_ct.T.reshape(-1) / math.sqrt(2 * d)
                j_sim += np.outer(vec, vec.conj())
        j_ideal = choi_state_id_chan(full_switch_kraus(ka, kb, ctrl0_order="BA"), 2 * d)
        max_ub1_err = max(max_ub1_err, trace_dist(j_sim, j_ideal))
    assert max_ub1_err < 1e-14

    # 4. UB-2 live multi-tag m = 2, d = 2 simulation: unconditional (broken) vs conditioned swap
    p_i = np.eye(2, dtype=complex)
    p_x = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    v_set = [p_i, p_x]
    flags_1 = (0, 0)
    flags_2 = (0, 1)
    ka_2 = random_nonunital_kraus(rng, 2, p_ad=0.5)
    # Input state |+>_C |Phi^+_2>_{RT}
    ket_plus = np.array([1.0, 1.0], dtype=complex) / math.sqrt(2.0)
    bv2 = bell_vec(2).reshape(2, 2)  # (R, T)
    ket0 = np.array([1.0, 0.0], dtype=complex)

    def _run_multitag(conditioned: bool, repair_phases: tuple[float, float] | None = None) -> tuple[np.ndarray, np.ndarray]:
        """Return post-selected (R, C, T) states on matched tag b=0 and unmatched tag b=1."""
        out_b0 = np.zeros((8, 8), dtype=complex)
        out_b1 = np.zeros((8, 8), dtype=complex)
        for l_a in ka_2:
            # Registers: (R, C, T, tag, D0, D1, Dp0, Dp1) each dim 2
            psi = np.zeros((2,) * 8, dtype=complex)
            for b in (0, 1):
                amp_tag = 1.0 / math.sqrt(2.0)
                # Branch C = 0: Layer 1 puts all dummies in slots 0,1; A on T; Layer 2 puts T in slot b
                d0_c0 = v_set[flags_1[0]] @ ket0
                d1_c0 = v_set[flags_1[1]] @ ket0
                t_c0 = v_set[flags_2[b]] @ l_a  # acts on T of bv2
                dp0_c0 = ket0 if b == 0 else v_set[flags_2[0]] @ ket0
                dp1_c0 = ket0 if b == 1 else v_set[flags_2[1]] @ ket0
                rt_c0 = np.einsum("ij,rj->ri", t_c0, bv2)  # (R, T)
                if repair_phases is not None and flags_1[b] != flags_2[b]:
                    vh_j = np.exp(1j * repair_phases[flags_1[b]]) * v_set[flags_1[b]]
                    vh_jp = np.exp(1j * repair_phases[flags_2[b]]) * v_set[flags_2[b]]
                    r_t = vh_j @ vh_jp.conj().T
                    r_d = vh_jp @ vh_j.conj().T
                    rt_c0 = np.einsum("ij,rj->ri", r_t, rt_c0)
                    if b == 0:
                        d0_c0 = r_d @ d0_c0
                    else:
                        d1_c0 = r_d @ d1_c0
                psi[:, 0, :, b, :, :, :, :] += (
                    ket_plus[0] * amp_tag * np.einsum("rt,a,c,e,f->rtacef", rt_c0, d0_c0, d1_c0, dp0_c0, dp1_c0)
                )

                # Branch C = 1: Layer 1 puts T in slot b; A on T; Layer 2 puts all dummies in slots 0,1
                t_c1 = l_a @ v_set[flags_1[b]]
                d0_c1 = ket0 if b == 0 else v_set[flags_1[0]] @ ket0
                d1_c1 = ket0 if b == 1 else v_set[flags_1[1]] @ ket0
                dp0_c1 = v_set[flags_2[0]] @ ket0
                dp1_c1 = v_set[flags_2[1]] @ ket0
                if conditioned:
                    # Swap ONLY active dummy pair D_b <-> D'_b
                    if b == 0:
                        d0_c1, dp0_c1 = dp0_c1, d0_c1
                    else:
                        d1_c1, dp1_c1 = dp1_c1, d1_c1
                else:
                    # Unconditional swap of ALL pairs D_c <-> D'_c on |1>_C (BROKEN!)
                    d0_c1, dp0_c1 = dp0_c1, d0_c1
                    d1_c1, dp1_c1 = dp1_c1, d1_c1
                rt_c1 = np.einsum("ij,rj->ri", t_c1, bv2)
                psi[:, 1, :, b, :, :, :, :] += (
                    ket_plus[1] * amp_tag * np.einsum("rt,a,c,e,f->rtacef", rt_c1, d0_c1, d1_c1, dp0_c1, dp1_c1)
                )
            p0_m = psi[:, :, :, 0, :, :, :, :].reshape(8, 16)
            p1_m = psi[:, :, :, 1, :, :, :, :].reshape(8, 16)
            out_b0 += 2.0 * (p0_m @ p0_m.conj().T)  # divide by prob 1/2
            out_b1 += 2.0 * (p1_m @ p1_m.conj().T)
        return out_b0, out_b1

    # Ideal S_2[A, Ad_{V_0}](|+><+|_C otimes Pi^+_{RT}) on (R, C, T)
    rho_ideal_v0 = np.zeros((8, 8), dtype=complex)
    for l_a in ka_2:
        st = np.zeros((2, 2, 2), dtype=complex)
        st[:, 0, :] = ket_plus[0] * np.einsum("ij,rj->ri", v_set[0] @ l_a, bv2)
        st[:, 1, :] = ket_plus[1] * np.einsum("ij,rj->ri", l_a @ v_set[0], bv2)
        sv = st.reshape(-1)
        rho_ideal_v0 += np.outer(sv, sv.conj())

    uncond_b0, _ = _run_multitag(conditioned=False)
    cond_b0, cond_b1_rep = _run_multitag(conditioned=True, repair_phases=(0.73, -1.91))
    td_uncond_b0 = trace_dist(uncond_b0, rho_ideal_v0)
    td_cond_b0 = trace_dist(cond_b0, rho_ideal_v0)
    td_cond_b1_rep = trace_dist(cond_b1_rep, rho_ideal_v0)
    assert td_uncond_b0 > 0.25  # broken coherence (exact 0.5 for V_0=I)
    assert td_cond_b0 < 1e-14
    assert td_cond_b1_rep < 1e-14
    assert (2.0 + math.sqrt(13.0)) / 3.0 < 2.0

    # 5. UB-4 deterministic variational fidelity inequality (eq. 6.4) across 200 non-commuting PSD pairs
    max_fid_slack_viol = -float("inf")
    for idx in range(200):
        n_dim = (2, 3, 4, 6, 8)[idx % 5]
        rank_a = n_dim if idx % 3 != 0 else max(1, n_dim // 2)
        rank_b = n_dim if idx % 4 != 0 else max(1, n_dim - 1)
        ga = rng.normal(size=(n_dim, rank_a)) + 1j * rng.normal(size=(n_dim, rank_a))
        gb = rng.normal(size=(n_dim, rank_b)) + 1j * rng.normal(size=(n_dim, rank_b))
        mat_a = ga @ ga.conj().T
        if idx % 5 == 0:
            # Near-equal non-commuting pair
            mat_b = mat_a + 0.05 * (gb @ gb.conj().T)
        else:
            mat_b = gb @ gb.conj().T
        ev_a, u_a = np.linalg.eigh(mat_a)
        ev_b, u_b = np.linalg.eigh(mat_b)
        ev_a = np.maximum(ev_a, 0.0)
        ev_b = np.maximum(ev_b, 0.0)
        sqrt_a = (u_a * np.sqrt(ev_a)) @ u_a.conj().T
        sqrt_b = (u_b * np.sqrt(ev_b)) @ u_b.conj().T
        fid_1 = float(np.sum(np.linalg.svd(sqrt_a @ sqrt_b, compute_uv=False)))
        lam_max = max(float(ev_a[-1]), float(ev_b[-1]))
        diff_f2 = float(np.sum(np.abs(mat_a - mat_b) ** 2))
        rhs = 0.5 * float(np.sum(ev_a) + np.sum(ev_b)) - diff_f2 / (16.0 * lam_max)
        viol = fid_1 - rhs
        max_fid_slack_viol = max(max_fid_slack_viol, viol)
        assert viol <= 1e-12

    c_deph = 0.0499
    c0_m = 2.49e-8
    d0_t = 18_234_419
    assert 0.05 * (1.0 - 1.0 / (d0_t ** 2)) > c_deph
    c_deph_p = c_deph * (c0_m - 1.0 / (d0_t ** 2)) / 8.0
    assert c_deph_p > 1.55e-10
    assert 1024.0 / c_deph < 20522.0 and math.ceil(1024.0 / c_deph) == 20522

    return {
        "pass": True,
        "max_s2x2_weingarten_err": max_wg_err,
        "C_joint_prime_safe": round(c_jp_safe, 2),
        "max_ub1_choi_td": max_ub1_err,
        "ub2_uncond_broken_td": round(td_uncond_b0, 6),
        "ub2_cond_matched_td": td_cond_b0,
        "ub2_cond_repaired_td": td_cond_b1_rep,
        "ub4_200_max_viol": max_fid_slack_viol,
        "ub4_C_sharp": 20522,
    }


def _g_wg3(ct: tuple[int, ...], d: int) -> Fraction:
    u = Fraction(d * d)
    if ct == (1, 1, 1):
        return (u - 2) / (u - 4) * u / (u - 1)
    if ct == (2, 1):
        return u / (u - 4) * u / (u - 1)
    if ct == (3,):
        return 2 * u / (u - 4) * u / (u - 1)
    raise ValueError(ct)


def _g_wg4(ct: tuple[int, ...], d: int) -> Fraction:
    u = Fraction(d * d)
    if ct == (1, 1, 1, 1):
        return (u * u - 8 * u + 6) / ((u - 9) * (u - 4)) * u / (u - 1)
    if ct == (2, 1, 1):
        return u / (u - 9) * u / (u - 1)
    if ct == (2, 2):
        return (u + 6) / (u - 9) * u / (u - 4) * u / (u - 1)
    if ct == (3, 1):
        return (2 * u - 3) / (u - 9) * u / (u - 4) * u / (u - 1)
    if ct == (4,):
        return 5 * u / (u - 9) * u / (u - 4) * u / (u - 1)
    raise ValueError(ct)


def check_5_asb72_73_wh_online_and_switch() -> dict:
    """Proofs/19 Lem 0.1, Prop 1.1, Lem 1.2, Thm 1, Lem 2.2, Thm 2b dynamic routing."""
    rng = np.random.default_rng(7205)

    # 1. Conjugate formula W_{b a'} W^*_{b' a} & exact quadratic factorization of H_T(W)
    max_ht_err = 0.0
    max_tight_err = 0.0
    for d in (2, 3):
        dm, de, dg1, dg2 = 2, 2, 2, 2
        v1 = random_isometry(rng, d * de * dg1, d * dm).reshape(d, de, dg1, d, dm)
        v2 = random_isometry(rng, d * dg2, d * de).reshape(d, dg2, d, de)
        w = haar_unitary(rng, d) * np.exp(0.47j)
        sw = swap_matrix(d)
        w_swap = np.kron(np.eye(d), w) @ sw @ np.kron(np.eye(d), w.conj().T)

        # Verify T_W(|a><a'|) = sum_{b,b'} W_{b a'} W^*_{b' a} |b><b'|
        for a in range(d):
            for ap in range(d):
                ea = np.zeros((d, d), dtype=complex)
                ea[a, ap] = 1.0
                tw_dir = w @ ea.T @ w.conj().T
                tw_idx = np.outer(w[:, ap], w[:, a].conj())
                max_ht_err = max(max_ht_err, op_norm(tw_dir - tw_idx))

        # Direct H_T[M', M] via explicit index contraction
        v1_blk = np.transpose(v1, (0, 3, 1, 2, 4))  # (a, r, e, g1, m)
        v2_blk = np.transpose(v2, (0, 2, 1, 3))  # (f, b, g2, e)
        # Direct channel simulation on |r'><r| otimes |M><M'|
        ht_dir = np.zeros((dm, dm), dtype=complex)
        for m_col in range(dm):
            for m_row in range(dm):
                j_mat = np.zeros((d * d, d * d), dtype=complex)
                for rp in range(d):
                    for r in range(d):
                        st_r = v1_blk[:, r, :, :, m_col]  # (a, e, g1)
                        st_rp = v1_blk[:, rp, :, :, m_row]  # (a', e', g1)
                        rho_ae = np.einsum("aeg,xhg->axeh", st_r, st_rp.conj())
                        # Apply T_W on (a, a'): sum W_{b a'} W^*_{b' a}
                        rho_be = np.einsum("bx,ya,axeh->byeh", w, w.conj(), rho_ae)
                        out_f = np.einsum("fbge,byeh,zygh->fz", v2_blk, rho_be, v2_blk.conj())
                        # Tr(W_swap J) = sum W_swap[r',f'; r,f] J[r,f; r',f']
                        j_mat[r * d : (r + 1) * d, rp * d : (rp + 1) * d] = out_f / d
                ht_dir[m_row, m_col] = np.trace(w_swap @ j_mat)

        # Quadratic factorization C(W) (eq. 1.2)
        c_w = np.einsum("ba,fr,fbgh,arekm->kghem", w.conj(), w, v2_blk.conj(), v1_blk)
        # Swap (e', e) = axes (2, 3)
        ht_quad = np.einsum("kgehm,kgehn->mn", c_w.conj(), np.transpose(c_w, (0, 1, 3, 2, 4))) / d
        max_ht_err = max(max_ht_err, op_norm(ht_dir - ht_quad))

        # (00) + (01) + (11) decomposition (eq. 1.3)
        b1 = np.einsum("aaegm->egm", v1_blk)
        b2 = np.einsum("ffge->ge", v2_blk)
        k_blk = v1_blk - np.einsum("ar,egm->aregm", np.eye(d), b1) / d
        l_blk = v2_blk - np.einsum("fb,ge->fbge", np.eye(d), b2) / d
        c0 = np.einsum("gh,ekm->kghem", b2.conj(), b1) / d
        c1 = np.einsum("ba,fr,fbgh,arekm->kghem", w.conj(), w, l_blk.conj(), k_blk)
        max_ht_err = max(max_ht_err, float(np.linalg.norm(c_w - (c0 + c1))))
        h00 = np.einsum("kgehm,kgehn->mn", c0.conj(), np.transpose(c0, (0, 1, 3, 2, 4))) / d
        z_w = np.einsum("kgehm,kgehn->mn", c0.conj(), np.transpose(c1, (0, 1, 3, 2, 4))) / d
        h11 = np.einsum("kgehm,kgehn->mn", c1.conj(), np.transpose(c1, (0, 1, 3, 2, 4))) / d
        max_ht_err = max(max_ht_err, op_norm(ht_quad - (h00 + z_w + z_w.conj().T + h11)))

        # Prop. 1.1 tightness: Ad_U o Psi_{W,+} with traceless U gives H_T(W) = 0
        omega = np.exp(2j * math.pi / d)
        u_tr0 = np.diag([omega ** j for j in range(d)])
        uw = u_tr0 @ w
        ht_u = np.einsum("xr,fy,xr,fy->", w, w.conj(), uw.conj(), uw) / d
        max_tight_err = max(max_tight_err, float(abs(ht_u)))
    assert max_ht_err < 1e-14 and max_tight_err < 1e-14

    # 2. Lem. 0.1 strict monotonicity of g^{(3)} and g^{(4)}
    for ct3 in ((1, 1, 1), (2, 1), (3,)):
        vals = [_g_wg3(ct3, dd) for dd in range(3, 18)]
        assert all(vals[i] > vals[i + 1] > 0 for i in range(len(vals) - 1))
    for ct4 in ((1, 1, 1, 1), (2, 1, 1), (2, 2), (3, 1), (4,)):
        vals = [_g_wg4(ct4, dd) for dd in range(4, 18)]
        assert all(vals[i] > vals[i + 1] > 0 for i in range(len(vals) - 1))

    # 3. Lem. 1.2 exact 81-term D_4 x D_4 computation & non-monotone C_2(d) dip at d = 32
    d4_shapes = {
        (1, 0, 3, 2): ((1, 2, 1, 2), (1, 2, 1, 2)),
        (2, 3, 0, 1): ((1, 2, 1, 2), (1, 2, 1, 2)),
        (3, 2, 1, 0): ((1, 2, 1, 2), (1, 2, 1, 2)),
        (2, 3, 1, 0): ((1, 2, 1, 2), (1, 2, 1, 2)),
        (3, 2, 0, 1): ((1, 2, 1, 2), (1, 2, 1, 2)),
        (1, 2, 3, 0): ((1, 3, 1, 3), (4, 1, 4, 1)),
        (3, 0, 1, 2): ((16, 1, 16, 1), (1, 3, 1, 3)),
        (2, 0, 3, 1): ((16, 1, 1, 3), (1, 3, 4, 1)),
        (1, 3, 0, 2): ((1, 3, 16, 1), (4, 1, 1, 3)),
    }
    der4 = [p for p in itertools.permutations(range(4)) if all(p[i] != i for i in range(4))]
    assert set(der4) == set(d4_shapes.keys()) and len(der4) == 9

    pairs_info = []
    for alpha in der4:
        ca_l, ea_l, ca_r, ea_r = d4_shapes[alpha][0]
        for beta in der4:
            cb_l, eb_l, cb_r, eb_r = d4_shapes[beta][1]
            rel = perm_compose_inv(alpha, beta)
            ct = cycle_type(rel)
            dist = 4 - len(ct)
            e_sum = ea_l + eb_l + ea_r + eb_r
            assert e_sum % 2 == 0
            e_ab = e_sum // 2
            assert e_ab <= 4 + dist
            c_prod = ca_l * cb_l * ca_r * cb_r
            c_ab = math.isqrt(c_prod)
            assert c_ab * c_ab == c_prod
            pairs_info.append((ct, dist, c_ab, e_ab - (4 + dist)))
    assert len(pairs_info) == 81

    def c11_exact(dd: int) -> Fraction:
        g_cache = {ct: _g_wg4(ct, dd) for ct in ((1, 1, 1, 1), (2, 1, 1), (2, 2), (3, 1), (4,))}
        tot = Fraction(0)
        for ct, _, c_ab, dexp in pairs_info:
            tot += g_cache[ct] * c_ab * (Fraction(dd) ** dexp)
        return tot

    c11_4 = float(c11_exact(4))
    c11_5 = float(c11_exact(5))
    c11_6 = float(c11_exact(6))
    c11_10 = float(c11_exact(10))
    c11_11 = float(c11_exact(11))
    assert abs(c11_4 - 169.701587) < 1e-6 and c11_4 <= 169.702 < 170.0
    assert abs(c11_5 - 100.712302) < 1e-6 and c11_5 <= 100.713
    assert abs(c11_6 - 79.743651) < 1e-6 and c11_6 <= 79.744
    assert abs(c11_10 - 58.326516) < 1e-6 and c11_10 <= 58.327
    assert abs(c11_11 - 56.538543) < 1e-6 and c11_11 <= 56.539
    lim_c11 = sum(c_ab for _, _, c_ab, dexp in pairs_info if dexp == 0)
    assert lim_c11 == 46

    def c2_float(dd: int) -> float:
        return ((dd / (dd + 1.0)) ** 2) * float(c11_exact(dd))

    c2_4 = c2_float(4)
    assert abs(c2_4 - 108.609016) < 1e-6 and c2_4 <= 108.610 < 109.0
    c2_grid = {dd: c2_float(dd) for dd in range(4, 120)}
    d_min_c2 = min(c2_grid, key=lambda k: c2_grid[k])
    assert d_min_c2 == 32
    assert round(c2_grid[32], 6) == 45.562768
    assert c2_grid[32] < c2_grid[31] and c2_grid[32] < c2_grid[33]
    assert c2_grid[32] < c2_grid[100] < c2_float(1000) < 46.0

    # Online Lemma I at d = 4
    sig4 = 4.0 / 5.0 + 32.0 / (5.0 * math.sqrt(15.0)) + math.sqrt(c11_4) / 5.0
    assert sig4 * sig4 <= 25.582 < 26.0

    # 4. Thm. 1 /90 and all-d >= 11 K_on = 30 envelopes
    e_val = math.e
    rhs_90 = (1.0 + 8.0 / math.sqrt(15.0)) * math.sqrt(e_val / 90.0) + (
        math.sqrt(170.0) * math.sqrt(4.0 * e_val + 11.0 * e_val * e_val) / 360.0
    )
    assert rhs_90 <= 0.8805 < 1.0
    for dd in range(2, 11):
        assert Fraction(dd * dd * (dd + 2) ** 2, 120 * (dd + 1) ** 2) <= Fraction(120, 121) < 2
    assert Fraction(14 * 14 * 16 * 16, 120 * 15 * 15) < 2 < Fraction(15 * 15 * 17 * 17, 120 * 16 * 16)
    x_sup = e_val / 120.0
    t1_30 = (1.0 + 22.0 / math.sqrt(120.0)) / (2.0 * (1.0 - x_sup)) * math.sqrt(e_val / 30.0)
    t2_30 = 0.5 * math.sqrt(c11_11) * math.sqrt(
        e_val / (30.0 * 144.0 * (1.0 - x_sup) ** 2)
        + 3.0 * e_val * e_val / (3600.0 * (1.0 - x_sup) ** 3)
    )
    rhs_30 = t1_30 + t2_30
    assert rhs_30 <= 0.78349 < 1.0

    # 5. Thm. 2b dynamic-routing identity D_X^{(B)}(U^T)^dag = -D_X^{(A)}[K_{1a}, K0t^T](U)
    max_dyn_err = 0.0
    for d in (2, 3, 4):
        de = 2
        dg = d  # 2 * d * dg = 2 * d^2 >= d^2 * de
        v_full = random_isometry(rng, 2 * d * dg, d * d * de).reshape(2, d, dg, d, d, de)
        k0 = np.transpose(v_full[0], (0, 2, 3, 1, 4))  # (f, r, b, g, e)
        k1 = np.transpose(v_full[1], (0, 2, 3, 1, 4))
        tr_k0 = np.einsum("ffbge->bge", k0)
        k0t = k0 - np.einsum("fr,bge->frbge", np.eye(d), tr_k0) / d
        k1a = 0.5 * (k1 - np.transpose(k1, (1, 0, 2, 3, 4)))
        u_mat = haar_unitary(rng, d) * np.exp(0.31j)

        # D_X^{(B)}(U^T)[a', a] = (2/d) sum U_{x a'} U^*_{y a} U_{f f'} U^*_{r r'} K0t_{f',r',y}^dag K1a_{f,r,x}
        k0_u = np.einsum("ya,pqyge->pqage", u_mat.conj(), k0t.conj())
        k1_u = np.einsum("xA,frxge->frAge", u_mat, k1a)
        k1_rot = np.einsum("fp,rq,frAge->pqAge", u_mat, u_mat.conj(), k1_u)
        dx_b = (2.0 / d) * np.einsum("pqagm,pqAgn->Aman", k0_u, k1_rot).reshape(d * de, d * de)

        # Q_0 = K_{1a}, Q_1[f', r', x] = K0t[r', f', x]
        q0 = k1a
        q1 = np.transpose(k0t, (1, 0, 2, 3, 4))
        q0_u = np.einsum("ya,pqyge->pqage", u_mat.conj(), q0.conj())
        q1_u = np.einsum("xA,frxge->frAge", u_mat, q1)
        q1_rot = np.einsum("pf,qr,frAge->pqAge", u_mat, u_mat.conj(), q1_u)
        dx_a = (2.0 / d) * np.einsum("pqagm,pqAgn->Aman", q0_u, q1_rot).reshape(d * de, d * de)
        max_dyn_err = max(max_dyn_err, op_norm(dx_b.conj().T + dx_a))
    assert max_dyn_err < 1e-14

    # Verify X_C O_{01}(W^T) X_C != O_{01}(W) at d = 3
    w3 = haar_unitary(rng, 3)
    pi_asym3 = 0.5 * (np.eye(9) - swap_matrix(3))
    e01 = np.array([[0.0, 1.0], [0.0, 0.0]], dtype=complex)
    px = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)

    def o01(wm: np.ndarray) -> np.ndarray:
        blk = np.kron(wm.conj(), wm) @ pi_asym3
        return -0.5 * (np.kron(e01, blk) + np.kron(e01.T, blk.conj().T))

    xc_full = np.kron(px, np.eye(9))
    assert op_norm(xc_full @ o01(w3.T) @ xc_full - o01(w3)) > 0.1

    # Exact Fraction checks for delta_sw (d=5 fail vs d=6 pass) & delta_dyn (d=8 fail vs d=9 pass)
    def delta_sw(dd: int) -> Fraction:
        return Fraction((dd - 1) * (dd + 2), 4 * (dd + 1) ** 2) - Fraction(dd, dd * dd - 1)

    def delta_dyn(dd: int) -> Fraction:
        return Fraction((dd - 1) * (dd + 2), 4 * (dd + 1) ** 2) - Fraction(2 * dd * dd, (dd + 1) * (dd * dd - 1))

    assert delta_sw(5) == Fraction(-1, 72) < 0
    assert delta_sw(6) == Fraction(8, 245) > 0
    assert delta_dyn(8) == Fraction(-11, 1134) < 0
    assert delta_dyn(9) == Fraction(7, 400) > 0
    assert float(delta_dyn(9)) == 0.0175

    # Check K = 320 (coarse) and K = 75 (exact x_1) dynamic routing envelopes at d = 9
    c1d_9 = 2.281656
    c2d_9 = 13.049269
    a1_9 = 1.0 / math.sqrt(2.0 * (1.0 - 1.0 / 81.0)) + math.sqrt(c1d_9)
    a2_9 = math.sqrt(c2d_9)
    env_320 = 2.0 * (2.0 * a1_9 * math.sqrt(e_val / 320.0) + a2_9 * math.sqrt(11.0) * e_val * 0.25 / 320.0)
    x_75 = e_val / (16.0 * 75.0)
    env_75 = 2.0 * (
        a1_9 * math.sqrt(e_val / 75.0) / (1.0 - x_75)
        + a2_9 * math.sqrt(3.0) * e_val * 0.25 / (75.0 * (1.0 - x_75) ** 1.5)
    )
    assert env_320 < 0.871 < 1.0 and env_75 < 0.962 < 1.0

    return {
        "pass": True,
        "max_HT_conjugate_factor_err": max_ht_err,
        "C11_5": round(c11_5, 6),
        "C11_11": round(c11_11, 6),
        "C2_dip_d": d_min_c2,
        "C2_dip_val": round(c2_grid[32], 6),
        "thm1_K90_env": round(rhs_90, 6),
        "thm1_K30_env_d_ge_11": round(rhs_30, 6),
        "max_dyn_branchB_err": max_dyn_err,
        "delta_dyn_8": "-11/1134",
        "delta_dyn_9": "+7/400",
    }


def _wh_plus_kraus(d: int, w: np.ndarray) -> list[np.ndarray]:
    """Canonical Kraus operators of Psi_{W,+}(rho) = (I Tr(rho) + W rho^T W^dag) / (d + 1)."""
    sw = swap_matrix(d)
    pi_sym = 0.5 * (np.eye(d * d, dtype=complex) + np.kron(np.eye(d), w) @ sw @ np.kron(np.eye(d), w.conj().T))
    j_state = (2.0 / (d * (d + 1.0))) * pi_sym
    ev, evec = np.linalg.eigh(j_state)
    kraus = []
    for val, vec in zip(ev, evec.T):
        if val > 1e-13:
            # vec = (1/sqrt(d)) sum K_{fr} |r, f> = K.T.reshape(-1) / sqrt(d)
            kraus.append(math.sqrt(val * d) * vec.reshape(d, d).T)
    return kraus


def _hodge_star_op(d: int) -> np.ndarray:
    """Hodge-star partial isometry H_* : (C^d)^{otimes(d-1)} -> C^d."""
    h_op = np.zeros((d, d ** (d - 1)), dtype=complex)
    scale = 1.0 / math.sqrt(math.factorial(d - 1))
    for p in itertools.permutations(range(d)):
        sgn = perm_sign(p)
        col = 0
        for idx in p[1:]:
            col = col * d + idx
        h_op[p[0], col] += sgn * scale
    return h_op


def check_6_asb75_hodge_sym_pbt_and_nogo() -> dict:
    """Proofs/19 Thms 4a-4c: exact c=d-1 Hodge-star Sym-PBT, exact switch, aPBT & impossibility."""
    rng = np.random.default_rng(7506)
    max_pbt_td = {2: 0.0, 3: 0.0}
    max_sw_td = {2: 0.0, 3: 0.0}
    p0_seen = {}

    assert math.comb(2 * 2 + 2 - 2, 1) == 4
    assert math.comb(3 * 3 + 3 - 2, 2) == 45

    for d in (2, 3):
        c = d - 1
        dc = d ** c
        h_star = _hodge_star_op(d)
        assert op_norm(h_star @ h_star.conj().T - np.eye(d)) < TOL
        p_alt_c = h_star.conj().T @ h_star
        assert op_norm(p_alt_c @ p_alt_c - p_alt_c) < TOL

        # Program operator O_c^+ on A^c
        if d == 2:
            o_c = np.eye(2, dtype=complex)
            exp_p0 = 0.25
        else:
            sw3 = swap_matrix(3)
            p_sym2 = 0.5 * (np.eye(9, dtype=complex) + sw3)
            p_alt2 = 0.5 * (np.eye(9, dtype=complex) - sw3)
            # c_{(2)}^+ = 1/(2*3)=1/6, c_{(1,1)}^+ = 1/(2*1)=1/2; Z = (6/6 + 3/2)/9 = 5/18
            o_c = math.sqrt(3.0 / 5.0) * p_sym2 + math.sqrt(9.0 / 5.0) * p_alt2
            exp_p0 = 1.0 / 15.0
        assert abs(np.real(np.trace(o_c @ o_c)) - dc) < TOL

        # PGM {E_1, ..., E_c, E_0} on X A^c (dim d^{c+1})
        dx = d ** (c + 1)
        a_ops = []
        for t in range(1, c + 1):
            perm = list(range(c + 1))
            perm[0], perm[t] = perm[t], perm[0]
            a_ops.append(0.5 * (np.eye(dx, dtype=complex) + perm_matrix(tuple(perm), d)))
        s_op = sum(a_ops)
        ev_s, u_s = np.linalg.eigh(s_op)
        ker_mask = ev_s < 1e-11
        assert int(np.sum(ker_mask)) == 1
        inv_sqrt = np.where(ker_mask, 0.0, 1.0 / np.sqrt(np.maximum(ev_s, 1e-30)))
        s_mh = (u_s * inv_sqrt) @ u_s.conj().T
        e_clicks = [s_mh @ at @ s_mh for at in a_ops]
        u0 = np.zeros(dx, dtype=complex)
        for p in itertools.permutations(range(d)):
            pos = 0
            for idx in p:
                pos = pos * d + idx
            u0[pos] = perm_sign(p) / math.sqrt(math.factorial(d))
        e0 = np.outer(u0, u0.conj())
        assert op_norm(sum(e_clicks) + e0 - np.eye(dx)) < TOL
        assert float(np.linalg.norm(s_op @ u0)) < TOL

        # Kraus square roots of E_t
        e_roots: list[list[np.ndarray]] = []
        for et in e_clicks:
            ev_e, u_e = np.linalg.eigh(0.5 * (et + et.conj().T))
            vecs = [math.sqrt(val) * vec.conj() for val, vec in zip(ev_e, u_e.T) if val > 1e-13]
            e_roots.append(vecs)
        k_psi_i = _wh_plus_kraus(d, np.eye(d, dtype=complex))

        for _ in range(3):
            # Haar W in U(d) with explicitly non-unit determinant
            w = haar_su(rng, d) * np.exp(1j * rng.uniform(0.8, 1.8) / d)
            assert abs(np.linalg.det(w) - 1.0) > 0.4
            w_c = kron_list([w] * c)
            # Cofactor identity H_* W^{otimes(d-1)} = (det W) W^* H_*
            assert op_norm(h_star @ w_c - np.linalg.det(w) * (w.conj() @ h_star)) < TOL

            psi_w = (np.kron(o_c, w_c) @ bell_vec(dc)).reshape(dc, dc)  # (A^c, B^c)
            if d == 3:
                # Confirm permutation symmetry inside Sym^2(C^9) (dim 45)
                pt = psi_w.reshape(3, 3, 3, 3)
                assert float(np.linalg.norm(pt - np.transpose(pt, (1, 0, 3, 2)))) < TOL

            # Extract exact effective Kraus operators {L_alpha(W)} of P(. otimes |Psi(W)><Psi(W)|)
            l_kraus: list[np.ndarray] = []
            for t_idx, bras in enumerate(e_roots):
                for bra in bras:
                    bra_t = bra.reshape(d, dc)  # (X, A^c)
                    # M[b_full, x] = sum_{a} bra_t[x, a] psi_w[a, b_full]
                    m_bx = (bra_t @ psi_w).T  # (B^c, X)
                    if c == 1:
                        l_kraus.append(m_bx)
                    else:
                        m_b = m_bx.reshape(d, d, d)  # (B_0, B_1, X)
                        for b_tr in range(d):
                            l_kraus.append(m_b[:, b_tr, :] if t_idx == 0 else m_b[b_tr, :, :])

            # Failure click t = 0: confirm complementary (I - P_{Lambda^{d-1}}) vanishes identically
            m0_bx = (u0.conj().reshape(d, dc) @ psi_w).T  # (B^c, X)
            comp_norm = op_norm((np.eye(dc) - p_alt_c) @ m0_bx)
            assert comp_norm < 1e-14
            p0_val = float(np.real(np.trace(m0_bx.conj().T @ m0_bx))) / d
            assert abs(p0_val - exp_p0) < 1e-14
            p0_seen[d] = p0_val
            h_m0 = h_star @ m0_bx
            for ki in k_psi_i:
                l_kraus.append(ki @ h_m0)

            tp_err = op_norm(sum(lk.conj().T @ lk for lk in l_kraus) - np.eye(d))
            assert tp_err < 1e-14
            j_sim = choi_state_id_chan(l_kraus, d)
            k_ideal_b = _wh_plus_kraus(d, w)
            j_ideal_b = choi_state_id_chan(k_ideal_b, d)
            max_pbt_td[d] = max(max_pbt_td[d], trace_dist(j_sim, j_ideal_b))

            # Full-control exact switch S_d[A, Psi_{W,+}] on strongly non-unital rank-d^2 A
            ka = random_nonunital_kraus(rng, d, p_ad=0.6)
            j_sw_sim = choi_state_id_chan(full_switch_kraus(ka, l_kraus, ctrl0_order="AB"), 2 * d)
            j_sw_ideal = choi_state_id_chan(full_switch_kraus(ka, k_ideal_b, ctrl0_order="AB"), 2 * d)
            max_sw_td[d] = max(max_sw_td[d], trace_dist(j_sw_sim, j_sw_ideal))

    # Also verify literal Stinespring unitary gate circuit at (d=2, c=1)
    # V_P: X P -> F E_P where P = A_1 B_1 (dim 4), E_P has dim 6 (click 1: 3 sym vecs; click 0: 3 Psi_{I,+} Kraus)
    sw2 = swap_matrix(2)
    ev_sym, u_sym = np.linalg.eigh(0.5 * (np.eye(4) + sw2))
    sym_bras = [u_sym[:, i].conj() for i in range(4) if ev_sym[i] > 0.5]
    u0_2 = np.array([0.0, 1.0, -1.0, 0.0], dtype=complex) / math.sqrt(2.0)
    h2 = _hodge_star_op(2)
    ki_2 = _wh_plus_kraus(2, np.eye(2, dtype=complex))
    v_p = np.zeros((2 * 6, 2 * 4), dtype=complex)  # (F, E_P; X, A_1, B_1)
    for x in range(2):
        for a1 in range(2):
            for b1 in range(2):
                col = (x * 2 + a1) * 2 + b1
                xa = x * 2 + a1
                for e_idx, sb in enumerate(sym_bras):
                    v_p[b1 * 6 + e_idx, col] += sb[xa]
                for e_idx, ki in enumerate(ki_2):
                    out_v = ki @ (h2[:, b1]) * u0_2.conj()[xa]
                    for f in range(2):
                        v_p[f * 6 + 3 + e_idx, col] += out_v[f]
    assert op_norm(v_p.conj().T @ v_p - np.eye(8)) < 1e-14
    assert max_pbt_td[2] < 1e-14 and max_pbt_td[3] < 1e-14
    assert max_sw_td[2] < 1e-14 and max_sw_td[3] < 1e-14

    # p_sym(2, c) = 3 / (c + 3) exact Fraction vs super-exponential c <= d bound
    for cc in range(1, 9):
        z_sum = Fraction(0)
        sym_term = Fraction(0)
        for k in range(cc // 2 + 1):
            lam = (cc - k, k) if k > 0 else (cc,)
            f_lam = dim_sn(lam)
            d_lam = (cc - 2 * k) + 1
            denom = 1
            for r_i, row in enumerate(lam):
                for s_i in range(row):
                    denom *= cc - (s_i - r_i)
            w_un = Fraction(f_lam * d_lam, denom)
            z_sum += w_un
            if k == 0:
                sym_term = w_un * Fraction(cc + 2, 2 * (cc + 1))
        assert sym_term / z_sum == Fraction(3, cc + 3)
    for cc in range(1, 16):
        exact_ub = math.factorial(2 * cc) / ((cc + 1) * (math.factorial(cc) ** 3))
        stirl_ub = ((4.0 * math.e / cc) ** cc) / (math.sqrt(2.0) * math.pi * cc * (cc + 1))
        assert exact_ub < stirl_ub
    # At c = 5, d = 2 polynomial 3/8 exceeds super-exponential Stirling curve
    stirl_5 = ((4.0 * math.e / 5.0) ** 5) / (math.sqrt(2.0) * math.pi * 5.0 * 6.0)
    assert 3.0 / 8.0 > stirl_5
    for dd in range(3, 16):
        rho_d = (dd ** (dd - 2)) / ((dd - 1) ** (dd - 1))
        assert rho_d <= 0.75 + 1e-15 and rho_d < math.e / dd

    # Thm. 4c impossibility spectral check (d = 3, c = 1, 2)
    d = 3
    e_gl = []
    for a in range(d):
        row = []
        for b in range(d):
            m = np.zeros((d, d), dtype=complex)
            m[a, b] = 1.0
            row.append(m)
        e_gl.append(row)

    min_irrep_overlap = float("inf")
    n_irreps_checked = 0
    for c_val, mu_name, iso, hw_idx in [
        (1, "(1)", np.eye(3, dtype=complex), 0),
        (
            2,
            "(2)",
            np.linalg.eigh(0.5 * (np.eye(9) + swap_matrix(3)))[1][:, 3:],
            None,
        ),
        (
            2,
            "(1,1)",
            np.linalg.eigh(0.5 * (np.eye(9) - swap_matrix(3)))[1][:, 6:],
            None,
        ),
    ]:
        # Re-orthonormalize so column 0 is exact highest-weight vector of V_mu^3
        if c_val == 1:
            hw = np.array([1.0, 0.0, 0.0], dtype=complex)
        elif mu_name == "(2)":
            hw = np.zeros(9, dtype=complex)
            hw[0] = 1.0  # |0, 0>
        else:
            hw = np.zeros(9, dtype=complex)
            hw[1] = 1.0 / math.sqrt(2.0)
            hw[3] = -1.0 / math.sqrt(2.0)  # (|0,1> - |1,0>)/sqrt(2)
        d_mu = iso.shape[1]
        assert float(np.linalg.norm(iso @ (iso.conj().T @ hw) - hw)) < TOL
        # Build ONB starting with hw
        rest = iso - np.outer(hw, hw.conj() @ iso)
        u_r, s_r, _ = np.linalg.svd(rest, full_matrices=False)
        basis_mu = np.column_stack([hw, u_r[:, : d_mu - 1]])
        assert op_norm(basis_mu.conj().T @ basis_mu - np.eye(d_mu)) < TOL

        def pi_mu(eab: np.ndarray, _c=c_val, _b=basis_mu) -> np.ndarray:
            if _c == 1:
                act = eab
            else:
                act = np.kron(eab, np.eye(3)) + np.kron(np.eye(3), eab)
            return _b.conj().T @ act @ _b

        # Conjugate action pi^*(E_{ab}) = -pi(E_{ab})^T; check |0>_mu is lowest-weight
        for j in range(d):
            for i in range(j):
                assert float(np.linalg.norm((-pi_mu(e_gl[j][i]).T)[:, 0])) < TOL

        # Quadratic cross-Casimir sum_{a,b} pi^*(E_{ab}) otimes E_{ba} splits irreps cleanly
        cas = sum(np.kron(-pi_mu(e_gl[a][b]).T, e_gl[b][a]) for a in range(d) for b in range(d))
        cas = 0.5 * (cas + cas.conj().T)
        ev_c, u_c = np.linalg.eigh(cas)
        ket_00 = np.zeros(d_mu * d, dtype=complex)
        ket_00[0] = 1.0  # |0>_mu otimes |0>_F
        # Cluster distinct eigenvalues
        clusters: list[list[int]] = []
        for idx, val in enumerate(ev_c):
            if not clusters or abs(val - ev_c[clusters[-1][0]]) > 1e-6:
                clusters.append([idx])
            else:
                clusters[-1].append(idx)
        for cl in clusters:
            u_cl = u_c[:, cl]
            ov = float(np.linalg.norm(u_cl.conj().T @ ket_00) ** 2)
            assert ov > 1e-4
            min_irrep_overlap = min(min_irrep_overlap, ov)
            n_irreps_checked += 1

    assert n_irreps_checked == 6  # (1): 1+8; (2): 3+15; (1,1): 3+6
    return {
        "pass": True,
        "sym_pbt_d2_c1_dim": 4,
        "sym_pbt_d3_c2_dim": 45,
        "sym_pbt_d2_c1_max_td": max_pbt_td[2],
        "sym_pbt_d3_c2_max_td": max_pbt_td[3],
        "switch_d2_c1_max_td": max_sw_td[2],
        "switch_d3_c2_max_td": max_sw_td[3],
        "p0_d2_d3": [round(p0_seen[2], 8), round(p0_seen[3], 8)],
        "thm4c_d3_irreps_checked": n_irreps_checked,
        "thm4c_min_irrep_overlap": round(min_irrep_overlap, 6),
    }


def _cu3_phi_b_choi(
    ka: list[np.ndarray], kb: list[np.ndarray], d: int, fixed_plus: bool = False
) -> np.ndarray:
    """Literal 3-call C_{u3}^{Phi+,(B)}[A, B] Choi state (proofs/20 conv: |0>->BoA, |1>->AoB)."""
    # Branch 0: B_1 on D, A on S, B_2 on S; Branch 1: B_1 on S, A on S, B_2 on D.
    # Dummy (D, R_D) initialized in |Phi^+_d> and traced out -> <Phi^+|(L_a^dag L_b otimes I)|Phi^+> = Tr(L_a^dag L_b)/d
    dim_c = 1 if fixed_plus else 2
    dim_in = dim_c * d
    dim_out = 2 * d
    j_out = np.zeros((dim_in * dim_out, dim_in * dim_out), dtype=complex)
    # Compute literal dummy inner product matrix G[a, b] = <Phi^+|(L_a^dag L_b otimes I)|Phi^+>
    n_b = len(kb)
    bv = bell_vec(d)
    d_states_0 = [np.kron(lb, np.eye(d)) @ bv for lb in kb]  # B_1 acting on D
    d_states_1 = [np.kron(la, np.eye(d)) @ bv for la in kb]  # B_2 acting on D
    # Diagonal blocks agree with B o A and A o B via TP; off-diag mixes via <d_1[a]|d_0[b]>
    g_ab = np.array([[np.vdot(d_states_1[a], d_states_0[b]) for b in range(n_b)] for a in range(n_b)])

    # Assemble blocks in (R_in, C_out, S_out)
    j_blk = np.zeros((dim_c, d, 2, d, dim_c, d, 2, d), dtype=complex)
    for la in ka:
        # 00 block: B o A
        for lb in kb:
            op00 = lb @ la  # (S_out, S_in)
            op11 = la @ lb
            if fixed_plus:
                j_blk[0, :, 0, :, 0, :, 0, :] += 0.5 * np.einsum("si,tj->isjt", op00, op00.conj()) / d
                j_blk[0, :, 1, :, 0, :, 1, :] += 0.5 * np.einsum("si,tj->isjt", op11, op11.conj()) / d
            else:
                j_blk[0, :, 0, :, 0, :, 0, :] += np.einsum("si,tj->isjt", op00, op00.conj()) / (2 * d)
                j_blk[1, :, 1, :, 1, :, 1, :] += np.einsum("si,tj->isjt", op11, op11.conj()) / (2 * d)
        # 01 block: sum_{a, b} G[a, b] (L_a A) (.) (A L_b)^dag
        for a_i in range(n_b):
            for b_i in range(n_b):
                w_ab = g_ab[a_i, b_i]
                if abs(w_ab) < 1e-16:
                    continue
                op_l = kb[a_i] @ la
                op_r = la @ kb[b_i]
                term = w_ab * np.einsum("si,tj->isjt", op_l, op_r.conj()) / (2 * d)
                if fixed_plus:
                    j_blk[0, :, 0, :, 0, :, 1, :] += term
                    j_blk[0, :, 1, :, 0, :, 0, :] += np.transpose(term.conj(), (2, 3, 0, 1))
                else:
                    j_blk[0, :, 0, :, 1, :, 1, :] += term
                    j_blk[1, :, 1, :, 0, :, 0, :] += np.transpose(term.conj(), (2, 3, 0, 1))
    return j_blk.reshape(dim_in * dim_out, dim_in * dim_out)


def _ad_single_level_kraus(d: int, p: float) -> list[np.ndarray]:
    k0 = np.eye(d, dtype=complex)
    k0[1, 1] = math.sqrt(1.0 - p)
    k1 = np.zeros((d, d), dtype=complex)
    k1[0, 1] = math.sqrt(p)
    return [k0, k1]


def _schur_x_kraus(c_val: complex) -> list[np.ndarray]:
    """Qubit X-Schur channel A_c(|+><-|) = c |+><-| (c in D)."""
    r = abs(c_val)
    phi = np.angle(c_val)
    p_x = 0.5 * (1.0 - r)
    hp = np.array([[1.0, 1.0], [1.0, 1.0]], dtype=complex) * 0.5
    hm = np.array([[1.0, -1.0], [-1.0, 1.0]], dtype=complex) * 0.5
    u_phi = hp + np.exp(-1j * phi) * hm
    px = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    out = []
    if 1.0 - p_x > 1e-15:
        out.append(math.sqrt(1.0 - p_x) * u_phi)
    if p_x > 1e-15:
        out.append(math.sqrt(p_x) * (u_phi @ px))
    return out


def _schur_z_kraus(c_val: complex) -> list[np.ndarray]:
    """Qubit Z-Schur channel B_c(|0><1|) = c |0><1| (c in D)."""
    r = abs(c_val)
    phi = np.angle(c_val)
    p_z = 0.5 * (1.0 - r)
    u_phi = np.diag([1.0, np.exp(-1j * phi)]).astype(complex)
    pz = np.diag([1.0, -1.0]).astype(complex)
    out = []
    if 1.0 - p_z > 1e-15:
        out.append(math.sqrt(1.0 - p_z) * u_phi)
    if p_z > 1e-15:
        out.append(math.sqrt(p_z) * (u_phi @ pz))
    return out


def check_7_asb76_77_all_d_eu_and_separation() -> dict:
    """Proofs/20 Thm 1, Cor 1.1, Lem 1.1-1.2, Lem 2.1, Thm 2 3-curve Fraction table."""
    rng = np.random.default_rng(7607)

    # 1. Exact Choi-TD identity TD_Choi(C_{u3}^{Phi+,(B)}[U, B], S_d[U, B]) == gamma_B / 2
    max_cu3_err = 0.0
    for d in (2, 3, 4):
        for _ in range(3):
            u_a = haar_unitary(rng, d)
            kb = random_nonunital_kraus(rng, d, p_ad=rng.uniform(0.15, 0.85))
            jb = choi_state_chan_id(kb, d)
            gamma_b = float(np.real(1.0 - np.trace(jb @ jb)))
            j_cu3_full = _cu3_phi_b_choi([u_a], kb, d, fixed_plus=False)
            j_sw_full = choi_state_id_chan(full_switch_kraus([u_a], kb, ctrl0_order="BA"), 2 * d)
            td_full = trace_dist(j_cu3_full, j_sw_full)
            j_cu3_plus = _cu3_phi_b_choi([u_a], kb, d, fixed_plus=True)
            # Fixed |+>_C switch Choi state on (R_S, C_out, S_out)
            k_sw = full_switch_kraus([u_a], kb, ctrl0_order="BA")
            ket_p = np.array([1.0, 1.0], dtype=complex) / math.sqrt(2.0)
            bv = bell_vec(d)
            inp_p = np.einsum("rs,c->rcs", bv.reshape(d, d), ket_p).reshape(d, 2 * d)
            j_sw_plus = np.zeros((2 * d * d, 2 * d * d), dtype=complex)
            for mk in k_sw:
                v_out = (inp_p @ mk.T).reshape(-1)
                j_sw_plus += np.outer(v_out, v_out.conj())
            td_plus = trace_dist(j_cu3_plus, j_sw_plus)
            max_cu3_err = max(max_cu3_err, abs(td_full - 0.5 * gamma_b), abs(td_plus - 0.5 * gamma_b))
    assert max_cu3_err < 1e-14

    # Sharpness of A in U(d): non-unital A gives ratio -> 9/8 = 1.125 > 1
    ka_ad = _ad_single_level_kraus(2, 0.75)
    q_tiny = 1e-4
    kb_01 = [
        np.diag([math.sqrt(1.0 - q_tiny), 1.0]).astype(complex),
        np.array([[0.0, 0.0], [math.sqrt(q_tiny), 0.0]], dtype=complex),
    ]
    jb_01 = choi_state_chan_id(kb_01, 2)
    gb_01 = float(np.real(1.0 - np.trace(jb_01 @ jb_01)))
    ratio_nonunit_a = trace_dist(
        _cu3_phi_b_choi(ka_ad, kb_01, 2),
        choi_state_id_chan(full_switch_kraus(ka_ad, kb_01, ctrl0_order="BA"), 4),
    ) / (0.5 * gb_01)
    assert ratio_nonunit_a > 1.08

    # 2. Lem. 1.1 discrete Lindblad & linear purity-to-diamond bound (2d + sqrt(2)) gamma_B
    max_lind_err = 0.0
    max_lem11_diam_ratio = 0.0
    for d in (2, 3, 4):
        test_channels = [
            random_nonunital_kraus(rng, d, p_ad=0.5),
            _ad_single_level_kraus(d, 0.05),
            _ad_single_level_kraus(d, 0.7),
            [math.sqrt(0.98) * haar_unitary(rng, d)]
            + [math.sqrt(0.02) * k for k in random_nonunital_kraus(rng, d, p_ad=0.8)],
        ]
        # Rank-1 reflection
        u_ref = np.eye(d, dtype=complex)
        u_ref[0, 0] = -1.0
        test_channels.append([math.sqrt(0.95) * np.eye(d), math.sqrt(0.05) * u_ref])

        for kb in test_channels:
            jb = choi_state_chan_id(kb, d)
            gamma_b = float(np.real(1.0 - np.trace(jb @ jb)))
            ev, evec = np.linalg.eigh(jb)
            order = np.argsort(ev)[::-1]
            lams = np.maximum(ev[order], 0.0)
            ks_can = [math.sqrt(d) * evec[:, i].reshape(d, d) for i in order]
            ls_can = [math.sqrt(lams[j]) * ks_can[j] for j in range(d * d)]
            # Polar decomposition K_1 = P_1 V_1
            u_s, s_s, vh_s = np.linalg.svd(ks_can[0])
            v1 = u_s @ vh_s
            ns = [lj @ v1.conj().T for lj in ls_can]
            alphas = [np.trace(nj) / d for nj in ns]
            n_circ = [ns[j] - alphas[j] * np.eye(d) for j in range(d * d)]
            s_n = sum(nc.conj().T @ nc for nc in n_circ)
            h_n = sum(alphas[j].conj() * n_circ[j] for j in range(d * d))
            im_h = (h_n - h_n.conj().T) / (2.0j)
            re_h = 0.5 * (h_n + h_n.conj().T)
            eta_b = float(np.real(1.0 - sum(abs(a) ** 2 for a in alphas)))

            max_lind_err = max(max_lind_err, op_norm(re_h - 0.5 * (eta_b * np.eye(d) - s_n)))
            rho_t = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            lhs_l = sum(nj @ rho_t @ nj.conj().T for nj in ns) - rho_t
            rhs_l = (
                -0.5 * (s_n @ rho_t + rho_t @ s_n)
                + sum(nc @ rho_t @ nc.conj().T for nc in n_circ)
                + 1.0j * (im_h @ rho_t - rho_t @ im_h)
            )
            max_lind_err = max(max_lind_err, op_norm(lhs_l - rhs_l))
            assert 1.0 - lams[0] <= gamma_b + TOL
            assert abs(np.real(np.trace(s_n)) - d * eta_b) < TOL
            assert op_norm(s_n) <= 2.0 * d * gamma_b + TOL
            assert sum(abs(a) ** 2 for a in alphas[1:]) <= 2.0 * gamma_b * gamma_b + TOL
            assert op_norm(im_h) <= math.sqrt(2.0) * gamma_b * min(1.0, math.sqrt(d * gamma_b)) + TOL
            diam_ub = op_norm(s_n) + op_norm(im_h)
            assert diam_ub <= (2.0 * d + math.sqrt(2.0)) * gamma_b + TOL
            max_lem11_diam_ratio = max(max_lem11_diam_ratio, diam_ub / ((2.0 * d + math.sqrt(2.0)) * gamma_b))
            j_v1 = choi_state_chan_id([v1], d)
            assert trace_dist(jb, j_v1) <= (math.sqrt(d) + 1.0 + math.sqrt(2.0)) * gamma_b + TOL
    assert max_lind_err < TOL

    # 3. Cor. 1.1 non-unital counterexample (> 2x at d = 100) & repaired delta
    p_ce = 1e-3
    for d_ce in (2, 3, 4):
        ka_rst = [np.outer(np.eye(d_ce)[:, 1], np.eye(d_ce)[:, j]) for j in range(d_ce)]
        kb_ad = _ad_single_level_kraus(d_ce, p_ce)
        td_ce = trace_dist(
            choi_state_id_chan(full_switch_kraus(ka_rst, kb_ad, "BA"), 2 * d_ce),
            choi_state_id_chan(full_switch_kraus(ka_rst, [np.eye(d_ce)], "BA"), 2 * d_ce),
        )
        assert td_ce >= 0.5 * p_ce - 1e-14

    def ce_ratio(dd: int, p: float = 1e-3) -> float:
        gb = (2.0 * p / dd) * (1.0 - p / dd)
        return (0.5 * p) / ((math.sqrt(dd) + 1.0 + math.sqrt(2.0)) * gb)

    r_100 = ce_ratio(100)
    r_1000 = ce_ratio(1000)
    assert r_100 > 2.01 and r_1000 > 7.3
    # Repaired Cor. 1.1(3) delta formula check & algebraic closure
    for dd in (2, 3, 10, 100):
        eps = 0.05
        m0 = math.ceil(1.0 / (math.e * eps))
        delta_rep = eps / (m0 + math.sqrt(dd) + 4.0 * dd + 2.0 * math.sqrt(2.0))
        tot_err = 0.5 * eps + (0.5 * m0 + 0.5 * math.sqrt(dd) + 2.0 * dd + math.sqrt(2.0)) * delta_rep
        assert abs(tot_err - eps) < 1e-15

    # 4. Lem. 2.1 pinch-free CPTP-completed odd-d unitary embedding (d = 3, 5)
    pz = np.diag([1.0, -1.0]).astype(complex)
    px = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    max_emb_err = 0.0
    for d in (3, 5):
        k_blk = d // 2
        pi_perp = np.zeros((d, d), dtype=complex)
        for i in range(2 * k_blk, d):
            pi_perp[i, i] = 1.0
        pi_p = pi_perp.copy()
        pi_m = np.zeros((d, d), dtype=complex)
        pi_0 = pi_perp.copy()
        pi_1 = np.zeros((d, d), dtype=complex)
        j_isos = []
        for b in range(k_blk):
            e0 = np.eye(d, dtype=complex)[:, 2 * b]
            e1 = np.eye(d, dtype=complex)[:, 2 * b + 1]
            ep = (e0 + e1) / math.sqrt(2.0)
            em = (e0 - e1) / math.sqrt(2.0)
            pi_p += np.outer(ep, ep.conj())
            pi_m += np.outer(em, em.conj())
            pi_0 += np.outer(e0, e0.conj())
            pi_1 += np.outer(e1, e1.conj())
            j_isos.append(np.column_stack([e0, e1]))
        kp = np.array([1.0, 1.0], dtype=complex)[:, None] / math.sqrt(2.0)
        km = np.array([1.0, -1.0], dtype=complex)[:, None] / math.sqrt(2.0)
        k0 = np.array([1.0, 0.0], dtype=complex)[:, None]
        k1 = np.array([0.0, 1.0], dtype=complex)[:, None]
        e_a = np.kron(kp, pi_p) + np.kron(km, pi_m)
        e_b = np.kron(k0, pi_0) + np.kron(k1, pi_1)
        assert op_norm(e_a.conj().T @ e_a - np.eye(d)) < TOL
        assert op_norm(e_b.conj().T @ e_b - np.eye(d)) < TOL
        # Uncompleted map loses all trace on Ad_Z!
        assert op_norm(e_a.conj().T @ np.kron(pz, np.eye(d)) @ e_a) < TOL

        def embed_kraus(e_iso: np.ndarray, c_kraus: list[np.ndarray], _d=d) -> tuple[list[np.ndarray], float]:
            comp = np.eye(2 * _d, dtype=complex) - e_iso @ e_iso.conj().T
            ev_c, u_c = np.linalg.eigh(0.5 * (comp + comp.conj().T))
            c_bras = [u_c[:, i].conj() for i in range(2 * _d) if ev_c[i] > 0.5]
            out_k = [e_iso.conj().T @ np.kron(kc, np.eye(_d)) @ e_iso for kc in c_kraus]
            comp_mass = 0.0
            for kc in c_kraus:
                ke = np.kron(kc, np.eye(_d)) @ e_iso
                for cb in c_bras:
                    row_v = cb @ ke  # (d,)
                    nrm = float(np.linalg.norm(row_v))
                    comp_mass += nrm * nrm
                    if nrm > 1e-14:
                        for out_i in range(_d):
                            mat = np.zeros((_d, _d), dtype=complex)
                            mat[out_i, :] = row_v / math.sqrt(_d)
                            out_k.append(mat)
            return out_k, comp_mass

        # Strictly CPTP on Ad_Z, Ad_X, and random non-unital channels
        for ck in ([pz], [px], random_nonunital_kraus(rng, 2, 0.65)):
            for e_iso in (e_a, e_b):
                ek, _ = embed_kraus(e_iso, ck)
                assert op_norm(sum(m.conj().T @ m for m in ek) - np.eye(d)) < 1e-14

        # Pure unitary on T and vanishing completion on D
        phi_a, phi_b = 0.83, -1.27
        ta_u, cm_a = embed_kraus(e_a, _schur_x_kraus(np.exp(1j * phi_a)))
        tb_u, cm_b = embed_kraus(e_b, _schur_z_kraus(np.exp(1j * phi_b)))
        assert cm_a < 1e-14 and cm_b < 1e-14
        ua_exp = pi_p + np.exp(-1j * phi_a) * pi_m
        ub_exp = pi_0 + np.exp(-1j * phi_b) * pi_1
        assert op_norm(ua_exp.conj().T @ ua_exp - np.eye(d)) < 1e-14
        assert op_norm(ub_exp.conj().T @ ub_exp - np.eye(d)) < 1e-14
        max_emb_err = max(
            max_emb_err,
            trace_dist(choi_state_id_chan(ta_u, d), choi_state_id_chan([ua_exp], d)),
            trace_dist(choi_state_id_chan(tb_u, d), choi_state_id_chan([ub_exp], d)),
        )

        # Interior block intertwining S_d[A~, B~] o Ad_{I otimes J_b} == Ad_{I otimes J_b} o S_2[A, B]
        ca_in, cb_in = 0.65 * np.exp(0.4j), 0.72 * np.exp(-0.9j)
        ka_2, kb_2 = _schur_x_kraus(ca_in), _schur_z_kraus(cb_in)
        ka_d, cma2 = embed_kraus(e_a, ka_2)
        kb_d, cmb2 = embed_kraus(e_b, kb_2)
        assert cma2 < 1e-14 and cmb2 < 1e-14
        ksw_d = full_switch_kraus(ka_d, kb_d, "BA")
        ksw_2 = full_switch_kraus(ka_2, kb_2, "BA")
        rho4 = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        rho4 = rho4 @ rho4.conj().T
        rho4 /= np.trace(rho4)
        for jb_iso in j_isos:
            ij = np.kron(np.eye(2), jb_iso)
            lhs_b = sum(m @ (ij @ rho4 @ ij.conj().T) @ m.conj().T for m in ksw_d)
            rhs_b = ij @ sum(m @ rho4 @ m.conj().T for m in ksw_2) @ ij.conj().T
            max_emb_err = max(max_emb_err, trace_dist(lhs_b, rhs_b))
    assert max_emb_err < 1e-14

    # 5. Exact Fraction 3-curve R6-A1 x R6-D separation table (proofs/20 Sec. 3.2)
    bps = [
        Fraction(0), Fraction(1, 2), Fraction(4, 5), Fraction(1), Fraction(3, 2),
        Fraction(8, 5), Fraction(7, 4), Fraction(2), Fraction(11, 5), Fraction(5, 2),
        Fraction(3), Fraction(16, 5), Fraction(11, 3),
    ]
    gaps_lnd = {}
    gaps_choi = {}
    gaps_lf = {}
    for a in bps:
        nb = n_bt_exact(a)
        u_lnd = min(1 + a, 2 + a / 3)
        u_choi = min(a, 2 + a / 3)
        u_lf = min(1 + a, Fraction(13, 6) + a / 3)
        gaps_lnd[a] = nb - u_lnd
        gaps_choi[a] = nb - u_choi
        gaps_lf[a] = nb - u_lf

    assert min(gaps_lnd.values()) == Fraction(1, 20) and gaps_lnd[Fraction(3, 2)] == Fraction(1, 20)
    assert min(gaps_choi.values()) == Fraction(3, 10) and gaps_choi[Fraction(3)] == Fraction(3, 10)
    assert gaps_choi[Fraction(3, 2)] == Fraction(21, 20)
    assert gaps_lf[Fraction(8, 5)] == 0 and gaps_lf[Fraction(11, 5)] == 0
    assert min(gaps_lf.values()) == Fraction(-3, 40) and gaps_lf[Fraction(7, 4)] == Fraction(-3, 40)
    assert gaps_lf[Fraction(2)] == Fraction(-1, 30)
    for a in bps:
        if a < Fraction(8, 5) or a > Fraction(11, 5):
            assert gaps_lf[a] > 0
        elif Fraction(8, 5) < a < Fraction(11, 5):
            assert gaps_lf[a] < 0
    # Slope for a >= 11/3 is +1/6 on all 3 curves
    a1, a2 = Fraction(11, 3), Fraction(14, 3)
    assert (n_bt_exact(a2) - (2 + a2 / 3)) - (n_bt_exact(a1) - (2 + a1 / 3)) == Fraction(1, 6)

    return {
        "pass": True,
        "max_cu3_choi_td_err": max_cu3_err,
        "nonunital_A_sharpness_ratio": round(ratio_nonunit_a, 6),
        "max_lindblad_err": max_lind_err,
        "max_lem11_diam_ratio": round(max_lem11_diam_ratio, 6),
        "cor11_counterex_d100_ratio": round(r_100, 4),
        "cor11_counterex_d1000_ratio": round(r_1000, 4),
        "max_odd_d_embed_err": max_emb_err,
        "sep_min_diam_lnd": "+1/20 @ a=3/2",
        "sep_min_choi_lf": "+3/10 @ a=3",
        "sep_min_diam_lf": "-3/40 @ a=7/4",
    }


def _u_rsw(s: float) -> float:
    return 0.125 * min(3.0, 3.0 * s - (7.0 / 12.0) * s * s)


def _max_over_s_3way(alpha: float, beta: float, en: float, tn: float, x: float, sin_t: float) -> float:
    """Exact closed-form max over s in [0, 3] of the piecewise concave quadratic in Thm. 5."""
    gam = 1.0 - alpha - beta
    qu = 0.5 * (x * en + math.sqrt((x * en) ** 2 + (sin_t * tn) ** 2))
    # Candidate s points: endpoints, u(s) kink (7/12 s^2 - 3 s + 3 = 0), q_univ == q_tri kink,
    # and stationary points on each quadratic regime.
    cands = [0.0, 3.0]
    disc_u = 9.0 - 7.0  # 3^2 - 4*(7/12)*3 = 2
    s_uk = (3.0 - math.sqrt(disc_u)) / (7.0 / 6.0)
    if 0.0 < s_uk < 3.0:
        cands.append(s_uk)
    if x * en > 1e-15:
        s_qk = 3.0 * (1.0 - (qu - 0.5 * sin_t * tn) / (x * en))
        if 0.0 < s_qk < 3.0:
            cands.append(s_qk)
    # Stationary points where u(s) = (3 s - 7/12 s^2)/8 is quadratic:
    # u'(s) = (3 - 7/6 s)/8; slope from other terms is either -gam*en/3 or -(gam + beta*x)*en/3
    if alpha * sin_t > 1e-15:
        for lin_slope in (-gam * en / 3.0, -(gam + beta * x) * en / 3.0):
            s_st = (3.0 + 8.0 * lin_slope / (alpha * sin_t)) * (6.0 / 7.0)
            if 0.0 < s_st < 3.0:
                cands.append(s_st)
    best = -1.0
    for s in cands:
        qt = x * en * (1.0 - s / 3.0) + 0.5 * sin_t * tn
        val = alpha * sin_t * _u_rsw(s) + beta * min(qu, qt) + gam * en * (1.0 - s / 3.0)
        if val > best:
            best = val
    return best


def _eval_3way_channel_choi(
    ka: list[np.ndarray], kb: list[np.ndarray], n_ports: int, alpha: float, beta: float
) -> np.ndarray:
    """Exact full-control Choi state (16x16) of M_N^{3way}(alpha, beta)[A, B] (|0>->BoA, |1>->AoB)."""
    en = math.sin(math.pi / (n_ports + 2)) ** 2
    sqrt_fn = math.cos(math.pi / (n_ports + 2))
    p_dep = (4.0 / 3.0) * en
    gam = 1.0 - alpha - beta

    # 1. C_{u3}^{Phi+,(B)}
    j_cu3 = _cu3_phi_b_choi(ka, kb, 2, fixed_plus=False)

    # 2. One-branch coherent dPBT Q_N^{1br} (proofs/11 Thm. 3 eq. (5))
    j_1br = np.zeros((2, 2, 2, 2, 2, 2, 2, 2), dtype=complex)
    # Depolarizing channel E_PBT = (1 - p_dep) id + p_dep Omega
    paulis2 = wh_paulis(2)
    e_pbt_k = [math.sqrt(max(0.0, 1.0 - 0.75 * p_dep)) * paulis2[0]] + [
        math.sqrt(0.25 * p_dep) * p for p in paulis2[1:]
    ]
    # Note: for N = 2, en = 0.5 -> p_dep = 2/3 -> 1 - 0.75*p_dep = 0.5 >= 0 (valid for all N >= 2!)
    assert 1.0 - 0.75 * p_dep >= -1e-15
    for la in ka:
        for lb in kb:
            op11 = la @ lb
            j_1br[1, :, 1, :, 1, :, 1, :] += np.einsum("si,tj->isjt", op11, op11.conj()) / 4.0
            op00_id = lb @ la
            term01 = sqrt_fn * np.einsum("si,tj->isjt", op00_id, op11.conj()) / 4.0
            j_1br[0, :, 0, :, 1, :, 1, :] += term01
            j_1br[1, :, 1, :, 0, :, 0, :] += np.transpose(term01.conj(), (2, 3, 0, 1))
            for ke in e_pbt_k:
                op00 = lb @ ke @ la
                j_1br[0, :, 0, :, 0, :, 0, :] += np.einsum("si,tj->isjt", op00, op00.conj()) / 4.0
    j_1br = j_1br.reshape(16, 16)

    # 3. Standard isotropic dPBT(1, N): S_2[A, B o E_PBT]
    kb_dep = [lb @ ke for lb in kb for ke in e_pbt_k]
    j_dpbt = choi_state_id_chan(full_switch_kraus(ka, kb_dep, ctrl0_order="BA"), 4)
    return alpha * j_cu3 + beta * j_1br + gam * j_dpbt


def _est_half_diamond_from_choi(j_diff: np.ndarray, dim: int, rng: np.random.Generator, n_trials: int = 80) -> float:
    """Lower estimate of 0.5 ||Delta||_diamond from normalized Choi matrix (dim^2 x dim^2)."""
    # For pure input |psi>_{RS} = (sqrt(rho_R) otimes I) |Phi^+_dim| * sqrt(dim),
    # (id otimes Delta)(|psi><psi|) = dim * (sqrt(rho_R) otimes I) J_diff (sqrt(rho_R) otimes I).
    j_blk = j_diff.reshape(dim, dim, dim, dim)
    best = trace_dist(j_diff, np.zeros_like(j_diff))  # Choi-TD baseline (rho_R = I/dim)
    # Include computational |0>_C, |1>_C, |+>_C, |->_C states + random PSD rho_R
    rhos = [np.eye(dim, dtype=complex) / dim]
    for c_vec in (
        np.array([1.0, 0.0]),
        np.array([0.0, 1.0]),
        np.array([1.0, 1.0]) / math.sqrt(2.0),
        np.array([1.0, 1.0j]) / math.sqrt(2.0),
    ):
        rhos.append(np.kron(np.outer(c_vec, c_vec.conj()), np.eye(dim // 2)) / (dim // 2))
    for _ in range(n_trials):
        g = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
        r = g @ g.conj().T
        rhos.append(r / np.trace(r))
    for rho in rhos:
        ev, u = np.linalg.eigh(rho)
        sr = (u * np.sqrt(np.maximum(ev, 0.0))) @ u.conj().T
        out = dim * np.einsum("ar,rsct,cb->asbt", sr, j_blk, sr.conj())
        val = 0.5 * trace_norm(out.reshape(dim * dim, dim * dim))
        if val > best:
            best = val
    return best


def check_8_asb78_80_corner_cusp_and_3way() -> dict:
    """Proofs/20 Thm 3 (corner LBs), Lem 4.1 (4-branch Pauli), Thm 4(b) (Toeplitz), Thm 5 (3-way)."""
    rng = np.random.default_rng(7808)

    # 1. Exact 8-point & 6-point corner LB constants (Thm. 3)
    tab_2s = {
        (1, 1): 0.09549150,
        (1, 2): 0.06698729,
        (2, 2): 0.04289321,
        (2, 3): 0.03175416,
        (3, 3): 0.02291827,
        (4, 4): 0.01393202,
    }
    for (m, n), exp_f8 in tab_2s.items():
        val = 1.0 / ((math.sqrt(m * n) + math.sqrt(m * n + 4.0)) ** 2)
        assert floor_digits(val, 8) == exp_f8

    # 1-sided M = 1 fixed N
    f1_1 = 1.0 / ((math.sqrt(0.5) + math.sqrt(4.5)) ** 2)
    assert abs(f1_1 - 0.125) < 1e-15
    assert floor_digits(1.0 / ((math.sqrt(1.0) + math.sqrt(5.0)) ** 2), 6) == 0.095491
    assert floor_digits(1.0 / ((math.sqrt(1.5) + math.sqrt(5.5)) ** 2), 6) == 0.078464
    assert floor_digits(1.0 / ((math.sqrt(2.0) + math.sqrt(6.0)) ** 2), 6) == 0.066987

    # Matched corner kappa = 0.5, 1.0, 2.0
    matched_exp = {
        0.5: (0.00376956, 0.00427885, 0.18988674),
        1.0: (0.00544814, 0.00635111, 0.20764610),
        2.0: (0.00626443, 0.00738758, 0.21511291),
    }
    for kap, (exp_simp, exp_sharp, exp_m1) in matched_exp.items():
        u = min(1.0, 0.5 * kap)
        alp = u * math.exp(-u)
        c_simp = (1.0 / alp + 2.0 / math.sqrt(alp) + 2.0 + 8.0 / math.sqrt(3.0)) ** (-2)
        c_sharp = (1.0 / alp + 2.0 / math.sqrt(alp) + 1.0 + 8.0 / math.sqrt(3.0)) ** (-2)
        c_m1 = 1.0 / (1.0 / math.sqrt(alp) + 3.0)
        assert (3.0 * c_sharp) ** 0.25 <= kap
        assert floor_digits(c_simp, 8) == exp_simp
        assert floor_digits(c_sharp, 8) == exp_sharp
        assert floor_digits(c_m1, 8) == exp_m1

    # 2. Repaired Lem. 4.1 4-branch Pauli diamond inequalities + 4x counterexample
    pi2 = np.eye(2, dtype=complex)
    px = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    py = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=complex)
    pz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    p_basis = [pi2, px, py, pz]
    hp = 0.5 * (pi2 + px)
    hm = 0.5 * (pi2 - px)

    def ux(th: float) -> np.ndarray:
        return hp + np.exp(-1j * th) * hm

    def uz(th: float) -> np.ndarray:
        return np.diag([1.0, np.exp(-1j * th)]).astype(complex)

    def ccoh0_choi(ka: list[np.ndarray], kb: list[np.ndarray], hu: np.ndarray, hv: np.ndarray) -> np.ndarray:
        # |0>_C: B o A; |1>_C: hu B hv^dag hu^dag A hv
        p0 = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
        p1 = np.array([[0.0, 0.0], [0.0, 1.0]], dtype=complex)
        mid = hv.conj().T @ hu.conj().T
        ks = [np.kron(p0, lb @ la) + np.kron(p1, hu @ lb @ mid @ la @ hv) for la in ka for lb in kb]
        return choi_state_id_chan(ks, 4)

    def ccoh1_choi(ka: list[np.ndarray], kb: list[np.ndarray], hu: np.ndarray, hv: np.ndarray) -> np.ndarray:
        # |0>_C: hv A hu^dag hv^dag B hu; |1>_C: A o B
        p0 = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=complex)
        p1 = np.array([[0.0, 0.0], [0.0, 1.0]], dtype=complex)
        mid = hu.conj().T @ hv.conj().T
        ks = [np.kron(p0, hv @ la @ mid @ lb @ hu) + np.kron(p1, la @ lb) for la in ka for lb in kb]
        return choi_state_id_chan(ks, 4)

    max_chi_off = 0.0
    max_4a_ratio = 0.0
    max_4b_ratio = 0.0
    for _ in range(30):
        eta_a, eta_b = rng.uniform(0.0, 1.0, size=2)
        phi_a, phi_b = rng.uniform(-math.pi, math.pi, size=2)
        da, db = rng.uniform(-math.pi, math.pi, size=2)
        ea = math.sin(0.5 * da) ** 2
        eb = math.sin(0.5 * db) ** 2
        t_map = {
            (0, 0): 2.0 * ea * eb,
            (0, 1): 2.0 * ea * (1.0 - eb),
            (1, 0): 2.0 * (1.0 - ea) * eb,
            (1, 1): 2.0 * (1.0 - ea) * (1.0 - eb),
        }
        # Verify exact diagonal chi-matrix & t_PQ on all 4 Pauli branches
        pa_ops = (pi2, px)
        pb_ops = (pi2, pz)
        for ia in (0, 1):
            for ib in (0, 1):
                p_op, q_op = pa_ops[ia], pb_ops[ib]
                s1 = p_op @ q_op
                chi = np.zeros((4, 4), dtype=complex)
                mean_e = np.zeros((2, 2), dtype=complex)
                for sa in (-1, 1):
                    for sb in (-1, 1):
                        k1 = ux(-sa * da) @ q_op @ uz(sb * db) @ ux(sa * da) @ p_op @ uz(-sb * db)
                        e_pq = s1.conj().T @ k1
                        mean_e += 0.25 * e_pq
                        coeffs = np.array([0.5 * np.trace(pm @ e_pq) for pm in p_basis])
                        chi += 0.25 * np.outer(coeffs, coeffs.conj())
                max_chi_off = max(max_chi_off, float(np.max(np.abs(chi - np.diag(np.diag(chi))))))
                tpq = t_map[(ia, ib)]
                assert op_norm(mean_e - (1.0 - tpq) * pi2) < TOL
                assert abs(np.real(chi[0, 0]) - (1.0 - tpq) ** 2) < TOL

        ka = _schur_x_kraus((1.0 - eta_a) * np.exp(1j * phi_a))
        kb = _schur_z_kraus((1.0 - eta_b) * np.exp(1j * phi_b))
        j_sw = choi_state_id_chan(full_switch_kraus(ka, kb, "BA"), 4)
        j_c0 = sum(
            0.25 * ccoh0_choi(ka, kb, ux(phi_a - sa * da), uz(phi_b - sb * db))
            for sa in (-1, 1)
            for sb in (-1, 1)
        )
        j_c1 = sum(
            0.25 * ccoh1_choi(ka, kb, ux(phi_a - sa * da), uz(phi_b - sb * db))
            for sa in (-1, 1)
            for sb in (-1, 1)
        )
        j_bar = 0.5 * (j_c0 + j_c1)
        rhs_4a = 0.25 * eta_a * eta_b + 2.0 * eta_a * eb + 2.0 * eta_b * ea + 4.0 * ea * eb
        rhs_4b = 0.25 * eta_a * eta_b + eta_a * eb + eta_b * ea + 2.0 * ea * eb
        err_c0 = _est_half_diamond_from_choi(j_c0 - j_sw, 4, rng, n_trials=25)
        err_bar = _est_half_diamond_from_choi(j_bar - j_sw, 4, rng, n_trials=25)
        assert err_c0 <= rhs_4a + 1e-12 and err_bar <= rhs_4b + 1e-12
        max_4a_ratio = max(max_4a_ratio, err_c0 / rhs_4a)
        max_4b_ratio = max(max_4b_ratio, err_bar / rhs_4b)
    assert max_chi_off < TOL

    # Counterexample showing literal/naive equality fails by 4x: eta_A=eta_B=0, small da=db=0.02
    da_s = db_s = 0.02
    ea_s = eb_s = math.sin(0.5 * da_s) ** 2
    j_sw_id = choi_state_id_chan(full_switch_kraus([pi2], [pi2], "BA"), 4)
    j_c0_id = sum(
        0.25 * ccoh0_choi([pi2], [pi2], ux(-sa * da_s), uz(-sb * db_s))
        for sa in (-1, 1)
        for sb in (-1, 1)
    )
    # Exact half-trace-norm on input |1>_C |Phi^+_2>_{RS}: block [1,:,1,:] * 2
    blk11 = (j_c0_id - j_sw_id).reshape(2, 2, 2, 2, 2, 2, 2, 2)[1, :, :, :, 1, :, :, :].reshape(8, 8)
    exact_err_c0 = 0.5 * trace_norm(2.0 * blk11)
    naive_eq = ea_s * eb_s  # (1/4)*(0 + 2 e_A)*(0 + 2 e_B) = e_A e_B (vs true 4 e_A e_B - 4 e_A^2 e_B^2)
    ce_4x_ratio = exact_err_c0 / naive_eq
    assert abs(ce_4x_ratio - 4.0) < 1e-3

    # 3. Exact Toeplitz contraction eq. (5) & repaired 2D corner factor (Thm. 4(b))
    d_grid = np.linspace(0.0, 1.0, 21)
    ph_grid = np.linspace(-math.pi, math.pi, 65)
    dd_m, pp_m = np.meshgrid(d_grid, ph_grid)
    lhs_5 = np.abs((1.0 - dd_m ** 2) + (dd_m ** 2) * np.cos(pp_m) + 1.0j * dd_m * np.sin(pp_m)) ** 2
    rhs_5 = 1.0 - (dd_m ** 2) * (1.0 - dd_m ** 2) * ((1.0 - np.cos(pp_m)) ** 2)
    eq5_err = float(np.max(np.abs(lhs_5 - rhs_5)))
    assert eq5_err < 1e-14 and float(np.max(lhs_5)) <= 1.0 + 1e-15

    # Literal 2^N x 2^N hypercube operator A_+ and T contraction check (N = 1..5)
    for n_q in range(1, 6):
        dim_h = 1 << n_q
        a_plus = np.zeros((dim_h, dim_h), dtype=float)
        for y in range(dim_h):
            wy = y.bit_count()
            k = wy + 1
            if k <= n_q:
                w_val = 1.0 / math.sqrt(k * (n_q - k + 1))
                for bit in range(n_q):
                    if not (y & (1 << bit)):
                        a_plus[y | (1 << bit), y] = w_val
        assert op_norm(a_plus) <= 1.0 + 1e-13
        c_gap = 1.0 - math.cos(math.pi / (n_q + 2))
        for lam in (0.05, 0.4, 1.0):
            d2_t = lam / (lam + c_gap)
            d_t = math.sqrt(d2_t)
            t_op = (1.0 - d2_t) * np.eye(dim_h) + 0.5 * (d2_t + d_t) * a_plus + 0.5 * (d2_t - d_t) * a_plus.T
            assert op_norm(t_op) <= 1.0 + 1e-13

    analytic_fac = 0.5 * math.sqrt(3.5 + math.sqrt(6.0))
    assert 1.21957 < analytic_fac < 1.21958 < 1.22
    max_2d_over_h2 = 0.0
    max_real_over_h2 = 0.0
    for n_q in (1, 2, 3, 5, 10, 25, 50):
        c_gap = 1.0 - math.cos(math.pi / (n_q + 2))
        for lam in (1e-4, 0.01, 0.1, 0.3, 0.5, 0.8, 1.0):
            d2_t = lam / (lam + c_gap)
            d_t = math.sqrt(d2_t)
            h_t = lam * c_gap / (lam + c_gap)
            # Real segment [1 - lam, 1]
            for u in np.linspace(1.0 - lam, 1.0, 9):
                fn_u = (1.0 - d2_t) + d2_t * (1.0 - c_gap) * u
                max_real_over_h2 = max(max_real_over_h2, abs(fn_u - u) / h_t)
            # 2D corner R(lam, lam)
            rs = np.linspace(1.0 - lam, 1.0, 7)
            phs = np.linspace(-lam, lam, 9)
            rm, pm = np.meshgrid(rs, phs)
            um, vm = rm * np.cos(pm), rm * np.sin(pm)
            fn = (1.0 - d2_t) + d2_t * (1.0 - c_gap) * um + 1.0j * d_t * (1.0 - c_gap) * vm
            ratio = float(np.max(np.abs(fn - (um + 1.0j * vm)))) / h_t
            first_rhs = math.sqrt(
                1.0 + ((1.0 / (1.0 + d_t) + math.sqrt(lam * (lam + c_gap))) * math.sin(lam) / lam) ** 2
            )
            assert ratio <= first_rhs + 1e-12 <= 2.0 * analytic_fac + 1e-12
            max_2d_over_h2 = max(max_2d_over_h2, ratio)
    assert max_real_over_h2 <= 1.0 + 1e-11
    assert 1.495 < max_2d_over_h2 < 1.5

    # 4. Bonus Thm. 5: 3-way fixed-split hybrid (q = 3..7) beats proofs/07 Table 3.1
    specs_3way = [
        (3, 2, 0.31998, 0.418, 0.082, 0.319509),
        (4, 3, 0.25336, 0.295, 0.198, 0.250585),
        (5, 4, 0.19972, 0.218, 0.250, 0.196244),
        (6, 5, 0.15900, 0.173, 0.155, 0.156121),
        (7, 6, 0.12844, 0.140, 0.242, 0.126072),
    ]
    n_bins = 2000  # even -> splits cleanly at pi/2 so sin(theta) is monotone on every bin
    thetas = np.linspace(0.0, math.pi, n_bins + 1)
    # Build 20 diverse adversarial non-unital CPTP_2^2 pairs
    adv_pairs: list[tuple[list[np.ndarray], list[np.ndarray]]] = []
    for i in range(20):
        if i == 0:
            ka, kb = [pi2], [pi2]
        elif i == 1:
            ka, kb = _ad_single_level_kraus(2, 0.7), _ad_single_level_kraus(2, 0.35)
        elif i == 2:
            ka = [np.array([[1.0, 0.0], [0.0, 0.0]]), np.array([[0.0, 1.0], [0.0, 0.0]])]
            kb = _ad_single_level_kraus(2, 0.85)
        elif i == 3:
            ka = random_nonunital_kraus(rng, 2, 0.9)
            kb = [math.sqrt(0.8) * pi2, math.sqrt(0.2) * pz]
        else:
            ka = random_nonunital_kraus(rng, 2, float(rng.uniform(0.1, 0.95)))
            kb = random_nonunital_kraus(rng, 2, float(rng.uniform(0.05, 0.95)))
        adv_pairs.append((ka, kb))

    hybrid_summary = {}
    for q_val, n_ports, p07, alp, bet, cert in specs_3way:
        en = math.sin(math.pi / (n_ports + 2)) ** 2
        tn = 1.0 - math.cos(math.pi / (n_ports + 2))
        bin_lo = 0.0
        bin_ub = 0.0
        for b_i in range(n_bins):
            t_lo = float(thetas[b_i])
            t_hi = float(thetas[b_i + 1])
            x_hi = math.sin(0.5 * t_hi) ** 2
            s_hi = max(math.sin(t_lo), math.sin(t_hi))
            ub_i = _max_over_s_3way(alp, bet, en, tn, x_hi, s_hi)
            if ub_i > bin_ub:
                bin_ub = ub_i
            t_mid = 0.5 * (t_lo + t_hi)
            lo_i = _max_over_s_3way(alp, bet, en, tn, math.sin(0.5 * t_mid) ** 2, math.sin(t_mid))
            if lo_i > bin_lo:
                bin_lo = lo_i
        assert bin_lo <= bin_ub < cert < p07

        max_emp = 0.0
        for ka, kb in adv_pairs:
            j_hyb = _eval_3way_channel_choi(ka, kb, n_ports, alp, bet)
            j_sw = choi_state_id_chan(full_switch_kraus(ka, kb, "BA"), 4)
            err_est = _est_half_diamond_from_choi(j_hyb - j_sw, 4, rng, n_trials=20)
            assert err_est <= cert + 1e-12
            max_emp = max(max_emp, err_est)
        hybrid_summary[f"q{q_val}"] = {
            "bin_ub": round(bin_ub, 6),
            "cert": cert,
            "p07": p07,
            "max_adv_nonunital_emp": round(max_emp, 6),
        }

    return {
        "pass": True,
        "corner_N1_exact": round(f1_1, 12),
        "corner_N3_floor6": 0.078464,
        "corner_matched_m1_floor8": [0.18988674, 0.20764610, 0.21511291],
        "lem41_max_chi_offdiag": max_chi_off,
        "lem41_max_4a_ratio": round(max_4a_ratio, 6),
        "lem41_max_4b_ratio": round(max_4b_ratio, 6),
        "lem41_4x_counterex_ratio": round(ce_4x_ratio, 4),
        "toeplitz_eq5_err": eq5_err,
        "toeplitz_analytic_factor": round(analytic_fac, 6),
        "toeplitz_grid_max_over_h2": round(max_2d_over_h2, 6),
        "thm5_3way_q3_to_q7": hybrid_summary,
    }


def _exp_add(
    a: tuple[Fraction, Fraction] | None,
    b: tuple[Fraction, Fraction] | None,
) -> tuple[Fraction, Fraction] | None:
    """Dominant (deg_d, deg_cK) pair for a sum of nonnegative monomials (large d, small c_K)."""
    if a is None:
        return b
    if b is None:
        return a
    if a[0] > b[0]:
        return a
    if b[0] > a[0]:
        return b
    return (a[0], min(a[1], b[1]))


def _exp_mul(
    a: tuple[Fraction, Fraction] | None,
    b: tuple[Fraction, Fraction] | None,
) -> tuple[Fraction, Fraction] | None:
    if a is None or b is None:
        return None
    return (a[0] + b[0], a[1] + b[1])


def _exp_sqrt(a: tuple[Fraction, Fraction] | None) -> tuple[Fraction, Fraction] | None:
    return None if a is None else (a[0] / 2, a[1] / 2)


def _dec_ceil(x: Decimal) -> int:
    n = int(x)
    return n if x == Decimal(n) else (n + 1 if x > 0 else n)


def _dec_floor(x: Decimal) -> int:
    n = int(x)
    return n if x == Decimal(n) else (n - 1 if x < 0 else n)


def _int_nth_root_floor(val: int, root: int) -> int:
    lo, hi = 0, 1
    while hi ** root <= val:
        lo = hi
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** root <= val:
            lo = mid
        else:
            hi = mid
    assert lo ** root <= val < (lo + 1) ** root
    return lo


def _dec_solve(mat: list[list[Decimal]], rhs: list[Decimal]) -> list[Decimal]:
    """Dense Gaussian elimination with partial pivoting in current Decimal context."""
    n = len(rhs)
    aug = [list(mat[i]) + [rhs[i]] for i in range(n)]
    zero = Decimal(0)
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        assert aug[piv][col] != zero
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for r in range(col + 1, n):
            fac = aug[r][col] / pv
            if fac == zero:
                continue
            aug[r][col] = zero
            for c in range(col + 1, n + 1):
                aug[r][c] -= fac * aug[col][c]
    sol = [zero] * n
    for i in range(n - 1, -1, -1):
        s = aug[i][n]
        for j in range(i + 1, n):
            s -= aug[i][j] * sol[j]
        sol[i] = s / aug[i][i]
    tol_rel = Decimal("1e-65")
    for i in range(n):
        res_i = abs(sum((mat[i][j] * sol[j] for j in range(n)), zero) - rhs[i])
        scale_i = max(abs(rhs[i]), max(abs(mat[i][j] * sol[j]) for j in range(n)))
        if scale_i > zero:
            assert res_i <= scale_i * tol_rel
    return sol


def _lem31_constants_dec() -> tuple[Decimal, Decimal, Decimal, int]:
    """Exact proofs/21 Lemma 3.1 constants in the active Decimal context."""
    c_1 = Decimal(900) / Decimal(24) - Decimal("4.1") * Decimal(13).ln()
    c_2_raw = (Decimal(1) / Decimal(64)) ** 2 / (Decimal(12) * Decimal(122) ** 2)
    c_0_gram = c_2_raw / (Decimal(8) * Decimal(33).ln())
    d0_gram = _dec_ceil(Decimal(2) * c_1 / c_2_raw)
    return c_1, c_2_raw, c_0_gram, d0_gram


def _build_ss_ops(d: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Build normalized single-slot V_A and switch-signal S_0, S_1 tensors on C^d."""
    da = d * d - 1
    p_adj = np.eye(d * d, dtype=complex) - bell_proj(d)
    s0 = np.zeros((d, d, d, d, d, d), dtype=complex)
    s1 = np.zeros((d, d, d, d, d, d), dtype=complex)
    va = np.zeros((d, d, d, d), dtype=complex)
    scale_s = math.sqrt(d / (2.0 * da * da))
    scale_v = 1.0 / math.sqrt(2.0 * da)
    for f in range(d):
        t0 = np.zeros((d, d, d, d, d), dtype=complex)
        t1 = np.zeros((d, d, d, d, d), dtype=complex)
        ta = np.zeros((d, d, d), dtype=complex)
        for p in range(d):
            ta[p, p, f] = 1.0
            for q in range(d):
                t0[p, p, q, q, f] = 1.0
                t1[p, q, f, p, q] = 1.0
        s0[f] = np.einsum("ij,pjk,lk->pil", p_adj, t0.reshape(d, d * d, d * d), p_adj).reshape(
            d, d, d, d, d
        ) * scale_s
        s1[f] = np.einsum("ij,pjk,lk->pil", p_adj, t1.reshape(d, d * d, d * d), p_adj).reshape(
            d, d, d, d, d
        ) * scale_s
        va[f] = np.einsum("ij,pj->pi", p_adj, ta.reshape(d, d * d)).reshape(d, d, d) * scale_v
    return s0, s1, va, p_adj


def _ad_all_to_0_kraus(d: int, p: float) -> list[np.ndarray]:
    """Kraus operators of AD_{all->0}(p) on C^d."""
    ks = [np.diag([1.0] + [math.sqrt(1.0 - p)] * (d - 1)).astype(complex)]
    sp = math.sqrt(p)
    for k in range(1, d):
        ak = np.zeros((d, d), dtype=complex)
        ak[0, k] = sp
        ks.append(ak)
    return ks


def check_9_asb81_82_gram_and_koracle() -> dict:
    """Proofs/21 Lem. 3.1 (ASB-81) & Thm. 1 (ASB-82): two-sided Gram & K-oracle closure."""
    # 1. Lemma 3.1 exact 80-digit Decimal constants, H_V^circ threshold, and 5x5 block-row sums
    with localcontext() as ctx:
        ctx.prec = 80
        c_1, c_2_raw, c_0_gram, d0_gram = _lem31_constants_dec()
        assert Decimal("26.983707") < c_1 < Decimal("26.983708")
        assert c_2_raw > Decimal("1.3669075573e-9")
        assert Decimal("4.886688e-11") < c_0_gram < Decimal("4.88669e-11")
        assert d0_gram == 39_481_393_588 < 4 * 10**10
        assert Decimal(d0_gram - 1) < Decimal(2) * c_1 / c_2_raw < Decimal(d0_gram)

        c_k_safe = Decimal("6.99048e-6")
        c_k_unsafe = Decimal("6.99049e-6")
        assert c_k_safe ** 2 < c_0_gram < c_k_unsafe ** 2

        # Union bound: 4 + 58 exp(-((c_2_raw/2) d^2 - c_1 d)) <= 20 at d = d0_gram
        d_test = Decimal(d0_gram)
        diff_d0 = (c_2_raw / Decimal(2)) * d_test ** 2 - c_1 * d_test
        assert Decimal(4) + Decimal(58) * (-diff_d0).exp() <= Decimal(20)

        # Lipschitz comparison for polarized/linear blocks
        assert 62 < 122
        assert Decimal(2) * Decimal(61) ** 2 * Decimal(65) / Decimal(64) < Decimal(122) ** 2

        # H_V^circ off-diagonal threshold at eta_V = 1/64 (with 1/4-net factor 1/2 -> eta_V / 48)
        eta = Decimal(1) / Decimal(64)
        rate_hv_64 = (eta / Decimal(48)) ** 2 / Decimal(48)
        d_hv_64 = c_1 / rate_hv_64
        assert rate_hv_64 > c_2_raw / Decimal(2)
        assert Decimal("1.222e10") < d_hv_64 < Decimal("1.223e10") < d_test

        # 5x5 block-row sums of ||G_all - I||_op at d = d0_gram (with finite-d variance shifts)
        inv_d2 = Decimal(1) / (d_test ** 2)
        f78 = Decimal(7) / Decimal(8)
        f1516 = Decimal(15) / Decimal(16)
        var_fk = Decimal(24) * Decimal(122) ** 2 * inv_d2
        ef2_45_lo = Decimal(2) * (Decimal(1) - inv_d2) * (Decimal(1) - eta) - Decimal(4) * inv_d2
        ef2_45_hi = Decimal(2) * (Decimal(1) + eta) + Decimal(4) * inv_d2
        del_45 = eta + var_fk / ef2_45_lo.sqrt()
        b45 = (del_45 * (Decimal(2) * ef2_45_hi.sqrt() + del_45) + (Decimal(1) + eta) * inv_d2) / f78
        assert b45 < Decimal(1) / Decimal(12)

        var_hk = Decimal(24) * Decimal(62) ** 2 * inv_d2
        eh2_lo = (Decimal(1) - inv_d2) * (Decimal(2) - eta)
        eh2_hi = Decimal(2) + eta
        del_24 = eta + var_hk / eh2_lo.sqrt()
        b24 = (del_24 * (Decimal(2) * eh2_hi.sqrt() + del_24)) / f78

        var_gx = Decimal(24) * Decimal(61) ** 2 * inv_d2
        eg2_lo = (Decimal(1) - inv_d2) * (Decimal(1) - eta)
        eg2_hi = Decimal(1) + eta
        del_44 = eta + var_gx / eg2_lo.sqrt()
        mean_err_44 = max(Decimal(1) - eg2_lo, eg2_hi - Decimal(1))
        b44 = (del_44 * (Decimal(2) * eg2_hi.sqrt() + del_44) + mean_err_44) / f78

        b14 = eta / f1516
        b23 = eta / f78
        b34 = eta / f78
        row_sums = [
            Decimal(2) * b14,
            eta + b23 + Decimal(2) * b24,
            b23 + eta + Decimal(2) * b34,
            b14 + b24 + b34 + b44 + b45,
            b14 + b24 + b34 + b44 + b45,
        ]
        max_row_sum = max(row_sums)
        assert max_row_sum < Decimal("0.25")

        c1_str = f"{c_1:.12f}"
        c0g_str = f"{c_0_gram:.12e}"
        dhv_str = f"{d_hv_64:.6e}"
        max_row_sum_f = float(max_row_sum)

    # 2a. Theorem 1 exact Fraction symbolic exponent audit of 6x6 E and repaired 11x11 M
    f_one = (Fraction(0), Fraction(0))
    f_id1 = (Fraction(-1), Fraction(0))
    f_id2 = (Fraction(-2), Fraction(0))
    f_id3 = (Fraction(-3), Fraction(0))
    f_k = (Fraction(1), Fraction(1))
    f_l = f_k
    f_sql = _exp_sqrt(f_l)
    f_trpt_all = _exp_mul(f_k, f_id2)
    f_trpt_s = f_id2
    f_v0_all, f_v0_s = f_trpt_all, f_trpt_s
    f_vm_all = _exp_add(f_trpt_all, _exp_mul(f_k, f_id2))
    f_vm_s = _exp_add(f_trpt_s, _exp_mul(f_k, f_id2))
    f_gsame = _exp_mul(f_k, f_id2)
    f_grect = _exp_mul(_exp_sqrt(_exp_mul(f_k, _exp_mul(f_k, f_k))), f_id2)
    f_gall = _exp_mul(_exp_mul(f_k, f_k), f_id2)
    f_rq = _exp_mul(f_k, f_id2)
    f_q0 = _exp_sqrt(f_rq)
    f_q1s = _exp_mul(_exp_sqrt(f_k), f_id2)
    f_q1p = _exp_sqrt(f_rq)
    f_q2s = f_id1
    f_cdbl = _exp_mul(f_sql, f_id1)
    f_triv = f_id1
    f_dir_up = f_id1
    f_sadj_v = _exp_sqrt(f_v0_s)
    f_sadj_vm = _exp_sqrt(f_vm_s)

    ms: list[list[tuple[Fraction, Fraction] | None]] = [[None] * 11 for _ in range(11)]
    ms[0][0] = _exp_add(f_gsame, _exp_add(_exp_sqrt(f_v0_s), _exp_add(f_q0, _exp_mul(f_sql, _exp_add(f_grect, _exp_add(_exp_sqrt(f_v0_all), f_q0))))))
    ms[1][0] = _exp_add(_exp_sqrt(f_vm_s), _exp_add(f_q0, _exp_mul(f_sql, _exp_add(_exp_sqrt(f_vm_all), f_q0))))
    ms[2][0] = ms[1][0]
    ms[3][0] = ms[1][0]
    ms[4][0] = _exp_mul(f_sql, _exp_add(f_grect, _exp_add(_exp_sqrt(f_v0_s), f_q0)))
    ms[5][0] = _exp_mul(f_sql, _exp_add(_exp_sqrt(f_vm_s), f_q0))

    ms[0][1] = _exp_add(_exp_sqrt(f_v0_s), _exp_add(f_q1s, _exp_mul(f_sql, _exp_add(_exp_sqrt(f_v0_all), f_q1s))))
    ms[1][1] = _exp_add(f_gsame, _exp_add(_exp_sqrt(f_vm_s), _exp_add(f_q1s, _exp_mul(f_sql, _exp_add(_exp_sqrt(f_vm_all), f_q1s)))))
    ms[2][1] = _exp_add(_exp_mul(f_sql, f_id2), _exp_add(_exp_sqrt(f_vm_s), _exp_add(f_q1s, _exp_mul(f_sql, _exp_add(f_grect, _exp_add(_exp_sqrt(f_vm_all), f_q1s))))))
    ms[3][1] = _exp_add(f_grect, _exp_add(_exp_sqrt(f_vm_s), _exp_add(f_q1s, _exp_mul(f_sql, _exp_add(f_id1, _exp_add(_exp_sqrt(f_vm_all), f_q1s))))))
    ms[4][1] = _exp_mul(f_sql, _exp_add(_exp_sqrt(f_v0_s), f_q1s))
    ms[5][1] = _exp_mul(f_sql, _exp_add(_exp_mul(f_sql, f_id2), _exp_add(f_grect, _exp_add(_exp_sqrt(f_vm_s), f_q1s))))

    ms[0][2] = _exp_add(_exp_sqrt(f_v0_s), _exp_add(f_q1p, _exp_mul(f_sql, _exp_add(_exp_sqrt(f_v0_all), f_q1p))))
    ms[1][2] = _exp_add(_exp_mul(f_sql, f_id2), _exp_add(_exp_sqrt(f_vm_s), _exp_add(f_q1p, _exp_mul(f_sql, _exp_add(_exp_sqrt(f_vm_all), f_q1p)))))
    ms[2][2] = _exp_add(_exp_mul(f_l, f_id2), _exp_add(f_gsame, _exp_add(f_cdbl, _exp_add(_exp_sqrt(f_vm_s), _exp_add(f_q1p, _exp_mul(f_sql, _exp_add(f_grect, _exp_add(f_cdbl, _exp_add(_exp_sqrt(f_vm_all), f_q1p)))))))))
    ms[3][2] = _exp_add(_exp_mul(f_sql, f_id2), _exp_add(_exp_sqrt(f_vm_s), _exp_add(f_q1p, _exp_mul(f_sql, _exp_add(_exp_mul(f_sql, f_id2), _exp_add(_exp_sqrt(f_vm_all), f_q1p))))))
    ms[4][2] = _exp_mul(f_sql, _exp_add(_exp_sqrt(f_v0_s), f_q1p))
    ms[5][2] = _exp_mul(f_sql, _exp_add(f_grect, _exp_add(f_cdbl, _exp_add(_exp_sqrt(f_vm_s), f_q1p))))

    f_1sql = _exp_add(f_one, f_sql)
    ms[0][3] = _exp_mul(f_1sql, _exp_add(_exp_sqrt(f_v0_all), f_q2s))
    ms[1][3] = _exp_add(f_grect, _exp_mul(f_1sql, _exp_add(_exp_sqrt(f_vm_all), f_q2s)))
    ms[2][3] = _exp_add(_exp_mul(f_sql, f_id2), _exp_mul(f_1sql, _exp_add(_exp_sqrt(f_vm_all), f_q2s)))
    ms[3][3] = _exp_add(f_gall, _exp_add(_exp_mul(f_sql, f_id1), _exp_mul(f_1sql, _exp_add(_exp_sqrt(f_vm_all), f_q2s))))
    ms[4][3] = _exp_mul(f_sql, _exp_add(_exp_sqrt(f_v0_all), f_q2s))
    ms[5][3] = _exp_mul(f_sql, _exp_add(_exp_mul(f_sql, f_id2), _exp_add(_exp_sqrt(f_vm_all), f_q2s)))

    ms[0][4] = _exp_mul(f_1sql, _exp_add(f_grect, _exp_sqrt(f_v0_all)))
    ms[1][4] = _exp_mul(f_1sql, _exp_sqrt(f_vm_all))
    ms[2][4] = ms[1][4]
    ms[3][4] = ms[1][4]
    ms[4][4] = _exp_add(f_gall, _exp_sqrt(f_v0_all))
    ms[5][4] = _exp_sqrt(f_vm_all)

    ms[0][5] = _exp_mul(f_1sql, _exp_sqrt(f_v0_all))
    ms[1][5] = _exp_add(_exp_mul(f_sql, f_id2), _exp_mul(f_1sql, _exp_sqrt(f_vm_all)))
    ms[2][5] = _exp_add(_exp_mul(f_l, f_id2), _exp_mul(f_1sql, _exp_add(f_grect, _exp_add(f_cdbl, _exp_sqrt(f_vm_all)))))
    ms[3][5] = _exp_add(_exp_mul(f_sql, f_id2), _exp_mul(f_1sql, _exp_add(_exp_mul(f_sql, f_id2), _exp_sqrt(f_vm_all))))
    ms[4][5] = _exp_sqrt(f_v0_all)
    ms[5][5] = _exp_add(_exp_mul(f_l, f_id2), _exp_add(f_gall, _exp_add(f_cdbl, _exp_sqrt(f_vm_all))))

    for j in range(4):
        m4j = ms[4][j]
        m5j = ms[5][j]
        assert m4j is not None and m5j is not None
        ms[9][j] = (m4j[0] - Fraction(1, 2), m4j[1] - Fraction(1, 2))
        ms[10][j] = (m5j[0] - Fraction(1, 2), m5j[1] - Fraction(1, 2))
    ms[9][9], ms[9][10] = ms[4][4], ms[4][5]
    ms[10][9], ms[10][10] = ms[5][4], ms[5][5]

    # Repaired rows 6, 7, 8 (same-slot r = s split to x[9], x[10] + self_adj_vM)
    ms[6][0] = _exp_add(f_sadj_v, _exp_mul(f_sql, _exp_add(f_dir_up, _exp_mul(f_triv, _exp_sqrt(f_v0_all)))))
    ms[6][6] = _exp_add(f_gsame, _exp_mul(f_1sql, _exp_mul(f_triv, f_q0)))
    ms[6][1] = _exp_add(f_sadj_v, _exp_add(_exp_mul(f_1sql, _exp_mul(f_triv, f_q1s)), _exp_mul(f_sql, _exp_mul(f_triv, _exp_sqrt(f_v0_all)))))
    ms[6][2] = _exp_add(f_sadj_v, _exp_mul(f_sql, _exp_mul(f_triv, _exp_sqrt(f_v0_all))))
    ms[6][7] = _exp_mul(f_1sql, _exp_mul(f_triv, f_q1p))
    ms[6][3] = _exp_add(_exp_add(_exp_sqrt(f_v0_all), f_q2s), _exp_mul(f_sql, _exp_mul(f_triv, _exp_add(_exp_sqrt(f_v0_all), f_q2s))))
    ms[6][9] = _exp_add(f_grect, _exp_sqrt(f_v0_all))
    ms[6][4] = _exp_mul(f_sql, _exp_add(f_dir_up, _exp_mul(f_triv, _exp_sqrt(f_v0_all))))
    ms[6][10] = _exp_sqrt(f_v0_all)
    ms[6][5] = _exp_mul(f_sql, _exp_mul(f_triv, _exp_sqrt(f_v0_all)))

    ms[7][0] = _exp_add(f_sadj_vm, _exp_mul(f_sql, _exp_mul(f_triv, _exp_sqrt(f_vm_all))))
    ms[7][6] = _exp_mul(f_1sql, _exp_mul(f_triv, f_q0))
    ms[7][1] = _exp_add(_exp_mul(f_sql, f_id2), _exp_add(f_sadj_vm, _exp_add(_exp_mul(f_1sql, _exp_mul(f_triv, f_q1s)), _exp_mul(f_sql, _exp_add(f_dir_up, _exp_mul(f_triv, _exp_sqrt(f_vm_all)))))))
    ms[7][2] = _exp_add(f_sadj_vm, _exp_mul(f_sql, _exp_add(f_dir_up, _exp_add(f_cdbl, _exp_mul(f_triv, _exp_sqrt(f_vm_all))))))
    ms[7][7] = _exp_add(_exp_mul(f_l, f_id2), _exp_add(f_gsame, _exp_add(f_cdbl, _exp_mul(f_1sql, _exp_mul(f_triv, f_q1p)))))
    ms[7][3] = _exp_add(_exp_mul(f_sql, f_id2), _exp_add(_exp_add(_exp_sqrt(f_vm_all), f_q2s), _exp_mul(f_sql, _exp_mul(f_triv, _exp_add(_exp_sqrt(f_vm_all), f_q2s)))))
    ms[7][9] = _exp_sqrt(f_vm_all)
    ms[7][4] = _exp_mul(f_sql, _exp_mul(f_triv, _exp_sqrt(f_vm_all)))
    ms[7][10] = _exp_add(_exp_mul(f_l, f_id2), _exp_add(f_grect, _exp_add(f_cdbl, _exp_sqrt(f_vm_all))))
    ms[7][5] = _exp_mul(f_sql, _exp_add(f_dir_up, _exp_add(f_cdbl, _exp_mul(f_triv, _exp_sqrt(f_vm_all)))))

    ms[8][6] = f_q0
    ms[8][0] = _exp_add(f_grect, f_sadj_v)
    ms[8][1] = _exp_add(f_sadj_v, f_q1s)
    ms[8][2] = f_sadj_v
    ms[8][7] = f_q1p
    ms[8][3] = _exp_add(f_q2s, _exp_sqrt(f_v0_all))
    ms[8][8] = f_gall
    ms[8][9] = _exp_sqrt(f_v0_all)
    ms[8][10] = _exp_sqrt(f_v0_all)

    max_deg_e = max(ms[i][j][0] for i in range(6) for j in range(6))  # type: ignore[index]
    min_ck_e = min(ms[i][j][1] for i in range(6) for j in range(6) if ms[i][j][0] == max_deg_e)  # type: ignore[index]
    assert max_deg_e == Fraction(0) and min_ck_e == Fraction(1)

    bs = (
        [_exp_mul(f_sql, f_id1)] * 4
        + [_exp_mul(f_l, _exp_mul(f_sql, f_id2))] * 2
        + [_exp_mul(f_k, f_id2)] * 3
        + [_exp_mul(f_l, f_id2)] * 2
    )
    xs = list(bs)
    for _ in range(30):
        nxs = list(bs)
        for i in range(11):
            for j in range(11):
                if ms[i][j] is not None:
                    nxs[i] = _exp_add(nxs[i], _exp_mul(ms[i][j], xs[j]))
        if nxs == xs:
            break
        xs = nxs
    assert xs[6] == (Fraction(-1), Fraction(1)) and xs[8] == (Fraction(-1), Fraction(1))
    assert xs[7] == (Fraction(-1, 2), Fraction(3, 2))

    # All 12 terms of V_0 (6 Z_j Z_j^dag + 6 Z_j^dag Z_j) vs target K^2/d^4 = d^{-2} c_K^2
    f_kd3_da = _exp_add(_exp_mul(f_k, f_id3), f_id2)
    f_k_da = _exp_mul(f_k, f_id2)
    f_l_da = _exp_mul(f_l, f_id2)
    v0_12_exps = [
        _exp_mul(xs[6], xs[6]),                          # Z_0 Z_0^dag
        _exp_mul(xs[8], xs[8]),                          # Z_4 Z_4^dag
        _exp_mul(f_kd3_da, _exp_mul(xs[0], xs[0])),      # Z_0^dag Z_0
        _exp_mul(f_k_da, _exp_mul(xs[9], xs[9])),        # Z_4^dag Z_4
        _exp_mul(f_kd3_da, _exp_mul(xs[1], xs[1])),      # Z_1^dag Z_1
        _exp_mul(f_kd3_da, _exp_mul(xs[2], xs[2])),      # Z_2^dag Z_2
        _exp_mul(f_k_da, _exp_mul(xs[3], xs[3])),        # Z_3^dag Z_3
        _exp_mul(f_k_da, _exp_mul(xs[10], xs[10])),      # Z_5^dag Z_5
        _exp_mul(f_id2, _exp_mul(xs[1], xs[1])),         # Z_1 Z_1^dag
        _exp_mul(f_l_da, _exp_mul(xs[2], xs[2])),        # Z_2 Z_2^dag
        _exp_mul(f_id2, _exp_mul(xs[3], xs[3])),         # Z_3 Z_3^dag
        _exp_mul(f_l_da, _exp_mul(xs[10], xs[10])),      # Z_5 Z_5^dag
    ]
    for ex in v0_12_exps:
        assert ex is not None
        assert ex[0] <= Fraction(-2)
        if ex[0] == Fraction(-2):
            assert ex[1] >= Fraction(2)

    # 2b. Pure 80-digit Decimal solve of repaired 11x11 (I - M) x = b at d = 4e10, 10^40, 10^200
    def solve_t1_dec(df: Decimal, k_val: Decimal, strict_4: bool = True) -> tuple[Decimal, Decimal, Decimal]:
        d0 = Decimal(0)
        d1 = Decimal(1)
        d2 = Decimal(2)
        d4 = Decimal(4)
        inv_d = d1 / df
        da = df * df - d1
        inv_da = d1 / da
        d2_over_da = df * df * inv_da
        l_val = d2 * k_val
        sq_l = l_val.sqrt()
        rho_m = d2_over_da / d2 + df * l_val * inv_da / d2
        rho_s0_all = (df ** 3 * inv_da ** 2 / d2) * (d1 + k_val * inv_d) ** 2 + (k_val * inv_da) * (
            inv_d + k_val * inv_da
        )
        rho_pall = d2 * rho_s0_all * df
        trpt_all = d4 * (k_val * d2_over_da * inv_da) * (d1 + k_val * inv_d) + d4 * k_val * k_val * inv_da ** 2
        trpt_s = d2 * (d2_over_da * inv_da) * (d1 + k_val * inv_d) + d2 * k_val * inv_da ** 2
        v0_all = d4 * trpt_all
        v0_s = d4 * trpt_s
        vm_all = Decimal(16) * (trpt_all / d2 + k_val * inv_da / d2 + l_val * rho_pall * inv_da)
        vm_s = Decimal(16) * (trpt_s + k_val * inv_da / d2 + l_val * inv_da)
        g_same = d2 * k_val * d2_over_da * inv_da
        g_rect = d2 * ((k_val * k_val + l_val) * k_val).sqrt() * d2_over_da * inv_da
        g_all = d2 * k_val * k_val * d2_over_da * inv_da
        c_raw = (d1 + inv_da + g_all).sqrt()
        c_m = (d1 + l_val * inv_da).sqrt()
        r_q = k_val * ((inv_da / d2) * (d1 + k_val * inv_d) + k_val * inv_d * inv_da / d2)
        q0 = d2 * (d2 * r_q).sqrt()
        q1s = d2 * (d2 * k_val).sqrt() * inv_da
        q1p = d4 * (rho_m * r_q).sqrt()
        q2s = (
            d4 * ((df * inv_da / d2) * (d1 + k_val * inv_d) + k_val * inv_d * inv_da / d2).sqrt() * (rho_pall * inv_d).sqrt()
            + d4 / (d2 * da).sqrt() * (k_val * rho_pall).sqrt() * inv_d
        )
        c_dbl = (
            d4 * df * (l_val * inv_d * inv_da / d4 + l_val * l_val * inv_da ** 2 / d4).sqrt()
            * (rho_pall * (d1 + inv_da + g_all) * inv_d).sqrt()
        )
        fp = (d2 * rho_m).sqrt()
        triv_v_single = ((d2_over_da * inv_da) * (d1 + k_val * inv_d) + k_val * inv_d * inv_da ** 2).sqrt()
        triv_v = d2 * triv_v_single
        dir_up_v = (d2 * c_raw * triv_v) if strict_4 else (d2.sqrt() * c_raw * triv_v)
        sv0_all = v0_all.sqrt()
        sv0_s = v0_s.sqrt()
        svm_all = vm_all.sqrt()
        svm_s = vm_s.sqrt()
        self_adj_v = c_raw * sv0_s
        self_adj_vm = c_raw * svm_s

        m_mat = [[d0] * 11 for _ in range(11)]
        m_mat[0][0] = g_same + c_raw * sv0_s + d2 * c_raw * q0 + sq_l * (g_rect + c_raw * sv0_all + d2 * c_raw * q0)
        m_mat[1][0] = c_raw * svm_s + d2 * c_raw * q0 + sq_l * (c_raw * svm_all + d2 * c_raw * q0)
        m_mat[2][0] = c_raw * svm_s + d2 * c_m * c_raw * q0 + sq_l * (c_raw * svm_all + d2 * c_m * c_raw * q0)
        m_mat[3][0] = m_mat[1][0]
        m_mat[4][0] = sq_l * (g_rect + c_raw * sv0_s + d2 * c_raw * q0)
        m_mat[5][0] = sq_l * (c_raw * svm_s + d2 * c_m * c_raw * q0)

        m_mat[0][1] = c_raw * sv0_s + d2 * c_raw * q1s + sq_l * (c_raw * sv0_all + d2 * c_raw * q1s)
        m_mat[1][1] = g_same + c_raw * svm_s + d2 * c_raw * q1s + sq_l * (c_raw * svm_all + d2 * c_raw * q1s)
        m_mat[2][1] = sq_l * inv_da + c_raw * svm_s + d2 * c_m * c_raw * q1s + sq_l * (g_rect + c_raw * svm_all + d2 * c_m * c_raw * q1s)
        m_mat[3][1] = g_rect + c_raw * svm_s + d2 * c_raw * q1s + sq_l * (df * inv_da + c_raw * svm_all + d2 * c_raw * q1s)
        m_mat[4][1] = sq_l * (c_raw * sv0_s + d2 * c_raw * q1s)
        m_mat[5][1] = sq_l * (sq_l * inv_da + g_rect + c_raw * svm_s + d2 * c_m * c_raw * q1s)

        m_mat[0][2] = fp * c_raw * sv0_s + d2 * c_raw * q1p + sq_l * (fp * c_raw * sv0_all + d2 * c_raw * q1p)
        m_mat[1][2] = d2 * sq_l * inv_da + fp * c_raw * svm_s + d2 * c_raw * q1p + sq_l * (fp * c_raw * svm_all + d2 * c_raw * q1p)
        m_mat[2][2] = l_val * inv_da + g_same + c_dbl + fp * c_raw * svm_s + d2 * c_m * c_raw * q1p + sq_l * (g_rect + c_dbl + fp * c_raw * svm_all + d2 * c_m * c_raw * q1p)
        m_mat[3][2] = d2 * sq_l * inv_da + fp * c_raw * svm_s + d2 * c_raw * q1p + sq_l * (d2 * sq_l * inv_da + fp * c_raw * svm_all + d2 * c_m * c_raw * q1p)
        m_mat[4][2] = sq_l * (fp * c_raw * sv0_s + d2 * c_raw * q1p)
        m_mat[5][2] = sq_l * (g_rect + c_dbl + fp * c_raw * svm_s + d2 * c_m * c_raw * q1p)

        m_mat[0][3] = (d1 + sq_l) * (c_raw * sv0_all + d2 * c_raw * q2s)
        m_mat[1][3] = g_rect + (d1 + sq_l) * (c_raw * svm_all + d2 * c_raw * q2s)
        m_mat[2][3] = d2 * sq_l * inv_da + (d1 + sq_l) * (c_raw * svm_all + d2 * c_m * c_raw * q2s)
        m_mat[3][3] = g_all + sq_l * df * inv_da + (d1 + sq_l) * (c_raw * svm_all + d2 * c_raw * q2s)
        m_mat[4][3] = sq_l * (c_raw * sv0_all + d2 * c_raw * q2s)
        m_mat[5][3] = sq_l * (d2 * sq_l * inv_da + c_raw * svm_all + d2 * c_m * c_raw * q2s)

        m_mat[0][4] = (d1 + sq_l) * (g_rect + c_raw * sv0_all)
        m_mat[1][4] = (d1 + sq_l) * c_raw * svm_all
        m_mat[2][4] = m_mat[1][4]
        m_mat[3][4] = m_mat[1][4]
        m_mat[4][4] = g_all + c_raw * sv0_all
        m_mat[5][4] = c_raw * svm_all

        m_mat[0][5] = (d1 + sq_l) * fp * c_raw * sv0_all
        m_mat[1][5] = d2 * sq_l * inv_da + (d1 + sq_l) * fp * c_raw * svm_all
        m_mat[2][5] = l_val * inv_da + (d1 + sq_l) * (g_rect + c_dbl + fp * c_raw * svm_all)
        m_mat[3][5] = d2 * sq_l * inv_da + (d1 + sq_l) * (d2 * sq_l * inv_da + fp * c_raw * svm_all)
        m_mat[4][5] = fp * c_raw * sv0_all
        m_mat[5][5] = l_val * inv_da + g_all + c_dbl + fp * c_raw * svm_all

        for j in range(4):
            m_mat[9][j] = m_mat[4][j] / sq_l
            m_mat[10][j] = m_mat[5][j] / sq_l
        m_mat[9][9], m_mat[9][10] = m_mat[4][4], m_mat[4][5]
        m_mat[10][9], m_mat[10][10] = m_mat[5][4], m_mat[5][5]

        m_mat[6][0] = self_adj_v + sq_l * (dir_up_v + triv_v * c_raw * sv0_all)
        m_mat[6][6] = g_same + (d1 + sq_l) * d2 * triv_v * q0
        m_mat[6][1] = self_adj_v + (d1 + sq_l) * d2 * triv_v * q1s + sq_l * triv_v * c_raw * sv0_all
        m_mat[6][2] = fp * self_adj_v + sq_l * fp * triv_v * c_raw * sv0_all
        m_mat[6][7] = (d1 + sq_l) * d2 * triv_v * q1p
        m_mat[6][3] = (c_raw * sv0_all + d2 * c_raw * q2s) + sq_l * (triv_v * c_raw * sv0_all + d2 * triv_v * q2s)
        m_mat[6][9] = g_rect + c_raw * sv0_all
        m_mat[6][4] = sq_l * (dir_up_v + triv_v * c_raw * sv0_all)
        m_mat[6][10] = fp * c_raw * sv0_all
        m_mat[6][5] = sq_l * fp * triv_v * c_raw * sv0_all

        m_mat[7][0] = self_adj_vm + sq_l * triv_v * c_raw * svm_all
        m_mat[7][6] = (d1 + sq_l) * d2 * c_m * triv_v * q0
        m_mat[7][1] = sq_l * inv_da + self_adj_vm + (d1 + sq_l) * d2 * c_m * triv_v * q1s + sq_l * (dir_up_v + triv_v * c_raw * svm_all)
        m_mat[7][2] = fp * self_adj_vm + sq_l * (dir_up_v + c_dbl + fp * triv_v * c_raw * svm_all)
        m_mat[7][7] = l_val * inv_da + g_same + c_dbl + (d1 + sq_l) * d2 * c_m * triv_v * q1p
        m_mat[7][3] = d2 * sq_l * inv_da + (c_raw * svm_all + d2 * c_m * c_raw * q2s) + sq_l * (triv_v * c_raw * svm_all + d2 * c_m * triv_v * q2s)
        m_mat[7][9] = c_raw * svm_all
        m_mat[7][4] = sq_l * triv_v * c_raw * svm_all
        m_mat[7][10] = l_val * inv_da + g_rect + c_dbl + fp * c_raw * svm_all
        m_mat[7][5] = sq_l * (dir_up_v + c_dbl + fp * triv_v * c_raw * svm_all)

        m_mat[8][6] = d2 * c_raw * q0
        m_mat[8][0] = g_rect + self_adj_v
        m_mat[8][1] = self_adj_v + d2 * c_raw * q1s
        m_mat[8][2] = fp * self_adj_v
        m_mat[8][7] = d2 * c_raw * q1p
        m_mat[8][3] = d2 * c_raw * q2s + c_raw * sv0_all
        m_mat[8][8] = g_all
        m_mat[8][9] = c_raw * sv0_all
        m_mat[8][10] = fp * c_raw * sv0_all

        d8 = Decimal(8)
        b_cs = d8 * sq_l * inv_d ** 2
        b_vec = [d8 * sq_l * inv_d] * 4 + [l_val * b_cs] * 2 + [d8 * k_val * inv_d ** 2] * 3 + [sq_l * b_cs] * 2
        a_sys = [[(d1 if i == j else d0) - m_mat[i][j] for j in range(11)] for i in range(11)]
        x_sol = _dec_solve(a_sys, b_vec)
        assert all(v > d0 for v in x_sol)
        e_norm_1 = max(sum((m_mat[i][j] for i in range(6)), d0) for j in range(6))
        tgt = k_val * k_val * inv_d ** 4
        v0_6 = (
            x_sol[6] ** 2
            + x_sol[8] ** 2
            + (d2 * inv_da) * (x_sol[1] ** 2 + x_sol[2] ** 2 + x_sol[3] ** 2 + x_sol[5] ** 2)
        ) / tgt
        v0_12 = (
            d4 * (x_sol[6] ** 2 + x_sol[8] ** 2)
            + d4 * (k_val * inv_d ** 3 + inv_da) * x_sol[0] ** 2
            + d4 * (k_val * inv_da) * x_sol[9] ** 2
            + d4 * rho_m * (k_val * inv_d ** 3 + inv_da) * (x_sol[1] ** 2 + x_sol[2] ** 2)
            + d4 * rho_m * (k_val * inv_da) * (x_sol[3] ** 2 + x_sol[10] ** 2)
            + d4 * rho_m * inv_da * (x_sol[1] ** 2 + l_val * x_sol[2] ** 2 + x_sol[3] ** 2 + l_val * x_sol[10] ** 2)
        ) / tgt
        return e_norm_1, v0_6, v0_12

    thm1_summary = {}
    with localcontext() as ctx:
        ctx.prec = 80
        ck_hi = Decimal(1) / Decimal(400)
        ck_gm = Decimal("6.99048e-6")
        d_grid = [
            ("4e10", Decimal(4 * 10**10)),
            ("1e40", Decimal(10) ** 40),
            ("1e200", Decimal(10) ** 200),
        ]
        for lbl, df in d_grid:
            k_hi = Decimal(_dec_floor(ck_hi * df)) if lbl == "4e10" else ck_hi * df
            k_gm = Decimal(_dec_floor(ck_gm * df)) if lbl == "4e10" else ck_gm * df
            e_hi, v0_hi, v0f_hi = solve_t1_dec(df, k_hi, strict_4=True)
            e_gm, v0_gm, v0f_gm = solve_t1_dec(df, k_gm, strict_4=True)
            _, v0_k1, v0f_k1 = solve_t1_dec(df, Decimal(1), strict_4=True)

            assert e_hi <= Decimal("0.2325")
            assert e_gm <= Decimal("6.475e-4")
            if lbl == "4e10":
                assert v0_hi <= Decimal("22224.0")
                assert v0_gm <= Decimal("16701.0")
                assert v0_k1 <= Decimal("123116.0")
                assert v0f_hi <= Decimal("89984.0")
                assert v0f_gm <= Decimal("67571.0")
                assert v0f_k1 <= Decimal("491696.0")
                # Exact dir_up_v = 2*sqrt(2)*c_raw*triv_v_single is strictly tighter
                _, v0_hi_t, _ = solve_t1_dec(df, k_hi, strict_4=False)
                _, v0_gm_t, _ = solve_t1_dec(df, k_gm, strict_4=False)
                assert v0_hi_t < v0_hi and v0_gm_t < v0_gm
            else:
                assert e_gm <= Decimal("6.471e-4")
                assert v0_hi <= Decimal("22215.0")
                assert v0_gm <= Decimal("16597.0")
                assert v0_k1 <= Decimal("123116.0")
                assert v0f_hi <= Decimal("89984.0")
                assert v0f_gm <= Decimal("67571.0")
                assert v0f_k1 <= Decimal("491696.0")
            thm1_summary[lbl] = {
                "E1_1_400": float(f"{e_hi:.9f}"),
                "E1_gm": float(f"{e_gm:.7e}"),
                "V0_1_400": round(float(v0_hi), 3),
                "V0_gm": round(float(v0_gm), 3),
                "V0_K1": round(float(v0_k1), 3),
                "V0_full12_gm": round(float(v0f_gm), 2),
                "V0_full12_K1": round(float(v0f_k1), 2),
            }

    # 2c. Finite-d (d = 2, 3) normalization, P_adj-sandwiched jeq0 = jeq1 = 0, and U_2=...=I_d collapse
    rng = np.random.default_rng(8182)
    max_norm_err = 0.0
    max_jeq_err = 0.0
    max_collapse_err = 0.0
    for d in (2, 3):
        da = d * d - 1
        pi_b = bell_proj(d)
        s0, s1, va, p_adj = _build_ss_ops(d)
        d00 = float(np.real(np.einsum("fpxyab,fpxyab->", s0.conj(), s0)))
        d11 = float(np.real(np.einsum("fpxyab,fpxyab->", s1.conj(), s1)))
        d01 = float(np.real(np.einsum("fpxyab,fpxyab->", s0.conj(), s1)))
        kappa = 4.0 * da / d
        max_norm_err = max(
            max_norm_err,
            abs(d00 - 0.5),
            abs(d11 - 0.5),
            abs(d01 + 1.0 / (2.0 * da)),
            abs((kappa / (2.0 * d)) * (d00 - d01) - 1.0),
        )
        # Tr_{AO}[rho_S0] Loewner bound and exact Tr_{AO}[rho_VA]
        s0_m = s0.transpose(1, 2, 4, 5, 0, 3).reshape(d ** 4, d * d)
        rhs_s0 = (1.0 / (2.0 * da)) * np.kron(pi_b, np.eye(d * d)) + (1.0 / (2.0 * d * da)) * np.eye(d ** 4)
        diff_s0 = rhs_s0 - s0_m @ s0_m.conj().T
        assert float(np.linalg.eigvalsh(0.5 * (diff_s0 + diff_s0.conj().T))[0]) >= -1e-13
        va_m = va.transpose(1, 2, 0, 3).reshape(d * d, d * d)
        va_exact = (da / (2.0 * d * d)) * pi_b + (1.0 / (2.0 * d * d * da)) * p_adj
        max_norm_err = max(max_norm_err, op_norm(va_m @ va_m.conj().T - va_exact))

        # P_adj^{B_j}-sandwiched base witness X^{(i,j)}: Tr_{AO} = 0, jeq0 = jeq1 = 0
        e_raw = np.einsum(
            "abuv,cw->abcuvw",
            (pi_b - np.eye(d * d) / (d * d)).reshape(d, d, d, d),
            np.eye(d),
        ).reshape(d, d * d, d, d * d)
        e_adj = np.einsum("xy,aybz,zw->axbw", p_adj, e_raw, p_adj).reshape(d, d, d, d, d, d)
        err_tr = float(np.linalg.norm(np.einsum("abcauw->bcuw", e_adj)))
        va_pi = np.einsum("fpxy,pxqr->fqry", va.conj(), pi_b.reshape(d, d, d, d))
        err_jeq0 = float(np.linalg.norm(np.einsum("fqry,ybczuv,fqrzuv->bc", va_pi, e_adj, s0)))
        err_jeq1 = float(np.linalg.norm(np.einsum("fqry,ybczuv,fqrzuv->bc", va_pi, e_adj, s1)))
        max_jeq_err = max(max_jeq_err, err_tr, err_jeq0, err_jeq1)

        sig0 = float(np.real(np.einsum("fpxybc,pxqr,ybczuv,fqrzuv->", s0.conj(), pi_b.reshape(d, d, d, d), e_adj, s0)))
        sig1 = float(np.real(np.einsum("fpxybc,pxqr,ybczuv,fqrzuv->", s1.conj(), pi_b.reshape(d, d, d, d), e_adj, s1)))
        sig_expected = ((d * d - 2) ** 2) / (d * d * da)
        max_norm_err = max(max_norm_err, abs(2.0 * (sig0 - sig1) - sig_expected))

        k_mat = s0.transpose(0, 2, 3, 4, 5, 1).reshape(d ** 5, d) / (d * math.sqrt(2.0 * d))
        k_ratio = float(np.linalg.eigvalsh(k_mat.conj().T @ k_mat)[-1]) * (4.0 * d ** 4)
        max_norm_err = max(max_norm_err, abs(k_ratio - 1.0))

        # Exact small-d target collapse U_2=...=U_K=I_d, V_2=...=V_K=I_d -> R_{lam,mu}[U_1, V_1]
        k_slots = 3
        lam, mu = 0.19, 0.27  # both in (0, 1/K)
        u1 = haar_su(rng, d)
        v1 = haar_su(rng, d)
        eye_d = np.eye(d, dtype=complex)
        us = [u1] + [eye_d] * (k_slots - 1)
        vs = [v1] + [eye_d] * (k_slots - 1)
        ka_multi = [math.sqrt(1.0 - k_slots * lam) * eye_d] + [math.sqrt(lam) * u for u in us]
        kb_multi = [math.sqrt(1.0 - k_slots * mu) * eye_d] + [math.sqrt(mu) * v for v in vs]
        ka_single = [math.sqrt(1.0 - lam) * eye_d, math.sqrt(lam) * u1]
        kb_single = [math.sqrt(1.0 - mu) * eye_d, math.sqrt(mu) * v1]
        j_multi = choi_state_id_chan(full_switch_kraus(ka_multi, kb_multi, ctrl0_order="BA"), 2 * d)
        j_single = choi_state_id_chan(full_switch_kraus(ka_single, kb_single, ctrl0_order="BA"), 2 * d)
        max_collapse_err = max(max_collapse_err, trace_dist(j_multi, j_single))

    assert max_norm_err < 1e-13
    assert max_jeq_err < 1e-14
    assert max_collapse_err < 1e-14

    return {
        "pass": True,
        "lem31_c1": c1_str,
        "lem31_c0_gram": c0g_str,
        "lem31_d0_gram": d0_gram,
        "lem31_cK_safe": "6.99048e-6",
        "lem31_d_HV64": dhv_str,
        "lem31_max_5x5_row_sum": round(max_row_sum_f, 6),
        "thm1_sym_E_max_deg_d": str(max_deg_e),
        "thm1_sym_E_min_deg_cK": str(min_ck_e),
        "thm1_dec80": thm1_summary,
        "thm1_max_norm_err": max_norm_err,
        "thm1_max_jeq_err": max_jeq_err,
        "thm1_small_d_collapse_err": max_collapse_err,
    }


def check_10_asb83_unrestricted_d2318() -> dict:
    """Proofs/21 Lem. 5.1, Thm. 2, Cor. 2A (ASB-83) at b=5/9 (d^{23/18} eps^{-1/4}) & proofs/20 r(d)."""
    # 1. Lemma 5.1 exact 80-digit Decimal check
    with localcontext() as ctx:
        ctx.prec = 80
        c_1, _, c_0_gram, d0_gram = _lem31_constants_dec()
        c_0 = Decimal("0.05")
        c_k = Decimal("1.56116e-6")
        c_k_over = Decimal("1.56117e-6")
        slack_401 = Decimal(401) * c_k ** 2 * c_0 - c_0_gram
        assert slack_401 < Decimal(0)
        assert Decimal(401) * c_k_over ** 2 * c_0 > c_0_gram

        def bernstein_c3(lam: Decimal) -> Decimal:
            total = Decimal(0)
            fact = 1
            for m_idx in range(2, 65):
                fact *= m_idx
                m_dec = Decimal(m_idx)
                total += (lam ** (m_idx - 2)) * Decimal(6) * (m_dec * m_dec.sqrt()) / Decimal(fact)
            return total

        c3_400 = bernstein_c3(Decimal(1) / Decimal(400))
        c3_4 = bernstein_c3(Decimal(1) / Decimal(4))
        assert c3_400 < Decimal("8.5") and c3_400 / Decimal(400) < Decimal("0.025")
        assert c3_4 < Decimal(10) and Decimal(2) * c3_4 / Decimal(200) < Decimal("0.10")

        phi_rate = c_1 / Decimal(2) - c_1 / Decimal(8) - Decimal(8) * c_k * Decimal(3).ln()
        assert Decimal("10.1188") < phi_rate < Decimal("10.1189")

        # Exact E_{S,R} threshold k >= 79,800 (||M_tot|| <= 7 => C' = 7 + 8*49 = 399)
        c_prime = 7 + 8 * (7 ** 2)
        assert c_prime == 399
        k_need = _dec_ceil(Decimal(16 * c_prime * 25) / Decimal(2))
        assert k_need == 79_800

        # Minimal K >= 4 threshold at b = 5/9
        d_k4 = _dec_ceil(((Decimal(4) / c_k).ln() * (Decimal(9) / Decimal(5))).exp())
        assert d_k4 == 343_164_723_383 > d0_gram
        assert _dec_floor(c_k * ((Decimal(5) / Decimal(9)) * Decimal(d_k4).ln()).exp()) == 4
        assert _dec_floor(c_k * ((Decimal(5) / Decimal(9)) * Decimal(d_k4 - 1).ln()).exp()) == 3

        # Verify all Lemma 5.1 & subset-T inequalities at d0 = 2e44 (k = floor(d^{1/9}))
        # and d0_alt = 3e29 (k = floor(d^{1/6}))
        d0_ninth = 2 * 10**44
        k_ninth = _int_nth_root_floor(d0_ninth, 9)
        d0_sixth = 3 * 10**29
        k_sixth = _int_nth_root_floor(d0_sixth, 6)
        assert k_ninth >= k_need and k_sixth >= k_need
        for d_int, k_int in ((d0_ninth, k_ninth), (d0_sixth, k_sixth)):
            dm = Decimal(d_int)
            k_cap = _dec_floor(c_k * ((Decimal(5) / Decimal(9)) * dm.ln()).exp())
            r_a = 400 * k_cap * k_cap
            r_b = _dec_floor(c_0 * ((Decimal(8) / Decimal(9)) * dm.ln()).exp())
            m_t = r_b // (k_int * k_int)
            assert k_cap >= 4
            assert Decimal(r_a) * Decimal(r_b) <= c_0_gram * dm * dm
            assert Decimal(r_b) <= c_0 * dm
            assert m_t >= 16 * k_cap
            assert Decimal(k_int * k_cap) / Decimal(r_b) <= Decimal("0.25")
            assert Decimal(r_a * m_t) / (dm * dm - Decimal(1)) <= Decimal(1) / Decimal(k_int)
            assert Fraction(c_prime * 25, 2 * k_int) <= Fraction(1, 16)

        c3_400_f = round(float(c3_400), 6)
        c3_4_f = round(float(c3_4), 6)
        phi_rate_f = round(float(phi_rate), 6)
        slack_str = f"{slack_401:.4e}"

    # 2. Finite-d (d = 2, 3): exact zero-M_1 identity & M=0/N=0 traceless SU(d) TD >= 1/2
    rng = np.random.default_rng(8310)
    max_zm1_err = 0.0
    max_m0_err = 0.0
    for d in (2, 3):
        m_cnt = d
        u_list = [haar_su(rng, d) for _ in range(m_cnt)]
        u_circ = [u - (np.trace(u) / d) * np.eye(d, dtype=complex) for u in u_list]
        for v_fam in ([np.eye(d, dtype=complex)] + u_list, [np.eye(d, dtype=complex)] + u_circ):
            m1_dim = len(v_fam)
            # V_c(f) = (1/sqrt(2d)) v_c^T |f>_{PT}
            v_ops = np.array([v.T / math.sqrt(2.0 * d) for v in v_fam])  # (M1, pt, f)
            lhs_g = np.einsum("cpf,epf->ce", v_ops.conj(), v_ops)
            rhs_g = np.zeros((m1_dim, m1_dim), dtype=complex)
            for c_i in range(m1_dim):
                for c_j in range(m1_dim):
                    rhs_g[c_i, c_j] = 0.5 * np.trace(v_fam[c_i].conj().T @ v_fam[c_j]) / d
            max_zm1_err = max(max_zm1_err, op_norm(lhs_g - rhs_g))

        # Traceless SU(d) U_2 gives orthogonal Choi outputs => max TD >= 1/2 for M=0 or N=0
        phase = np.exp(1j * math.pi / d) if d % 2 == 0 else 1.0 + 0.0j
        ks = np.arange(d)
        u2 = phase * np.diag(np.exp(2j * math.pi * ks / d))
        assert abs(np.trace(u2)) < 1e-14
        assert abs(np.linalg.det(u2) - 1.0) < 1e-14
        assert op_norm(u2.conj().T @ u2 - np.eye(d)) < 1e-14
        eye_d = np.eye(d, dtype=complex)
        j_ii = choi_state_id_chan(full_switch_kraus([eye_d], [eye_d], "BA"), 2 * d)
        j_ui = choi_state_id_chan(full_switch_kraus([u2], [eye_d], "BA"), 2 * d)
        j_iu = choi_state_id_chan(full_switch_kraus([eye_d], [u2], "BA"), 2 * d)
        td_m0 = trace_dist(j_ii, j_ui)
        td_n0 = trace_dist(j_ii, j_iu)
        max_m0_err = max(max_m0_err, abs(td_m0 - 1.0), abs(td_n0 - 1.0))
        # Direct triangle-inequality check against random output state sigma
        z_rnd = rng.normal(size=(4 * d * d, 4 * d * d)) + 1j * rng.normal(size=(4 * d * d, 4 * d * d))
        sig_rnd = z_rnd @ z_rnd.conj().T
        sig_rnd /= np.trace(sig_rnd)
        assert max(trace_dist(sig_rnd, j_ii), trace_dist(sig_rnd, j_ui)) >= 0.5 - 1e-14
        assert max(trace_dist(sig_rnd, j_ii), trace_dist(sig_rnd, j_iu)) >= 0.5 - 1e-14
    assert max_zm1_err < 1e-14 and max_m0_err < 1e-14

    # 3a. Exact Fraction symbolic exponent audit of 17x17 E_17 and all-c 4x4 W at b = 5/9
    b_frac = Fraction(5, 9)
    f_one = (Fraction(0), Fraction(0))
    f_id1 = (Fraction(-1), Fraction(0))
    f_id2 = (Fraction(-2), Fraction(0))
    f_k = (b_frac, Fraction(1))
    f_ka = f_kb = f_l = f_kmax = f_k
    f_m = (4 * b_frac - 2, Fraction(2))
    f_m1 = f_m
    f_psum = _exp_add(f_one, _exp_mul(f_ka, _exp_mul(f_m, f_id1)))
    assert f_psum == f_one

    z_sum_s = [
        _exp_sqrt(f_m1), f_one, f_one, f_one, _exp_sqrt(f_m1), f_one,
        _exp_sqrt(_exp_mul(f_m1, f_psum)), _exp_sqrt(f_psum), _exp_sqrt(f_psum),
        _exp_sqrt(_exp_mul(f_m1, f_psum)), _exp_sqrt(f_psum), _exp_sqrt(f_psum),
    ]
    f_gsame = _exp_mul(f_kmax, f_id2)
    f_grect = _exp_mul(_exp_sqrt(_exp_mul(f_ka, _exp_mul(f_kb, f_kmax))), f_id2)
    f_gall = _exp_mul(_exp_mul(f_ka, f_kb), f_id2)
    f_grs = _exp_sqrt(_exp_mul(_exp_add(f_m, f_kb), f_id2))
    q_s_sym: list[tuple[Fraction, Fraction] | None] = [
        _exp_mul(_exp_sqrt(_exp_mul(f_m, _exp_mul(f_m1, f_kmax))), f_id1),
        _exp_mul(_exp_sqrt(_exp_mul(f_m, f_kmax)), f_id1),
        _exp_mul(_exp_sqrt(_exp_mul(f_m, f_kmax)), f_id1),
        _exp_mul(f_m, f_id1),
        None, None,
        _exp_mul(_exp_mul(_exp_sqrt(_exp_mul(f_m1, f_psum)), f_m), f_id1),
        _exp_mul(_exp_mul(_exp_sqrt(f_psum), f_m), f_id1),
        _exp_mul(_exp_mul(_exp_sqrt(f_psum), f_m), f_id1),
        None, None, None,
    ]
    q_u_sym = list(q_s_sym)
    q_u_sym[3] = _exp_mul(_exp_sqrt(f_ka), q_s_sym[3])
    q_u_sym[8] = _exp_mul(_exp_sqrt(f_ka), q_s_sym[8])
    trpt_s_sym = [
        _exp_mul(_exp_sqrt(f_m1), f_id1), f_id1, f_id1,
        _exp_mul(_exp_sqrt(f_kmax), f_id1), _exp_mul(_exp_sqrt(_exp_mul(f_m1, f_kmax)), f_id1), _exp_mul(_exp_sqrt(f_kmax), f_id1),
        _exp_mul(_exp_sqrt(_exp_mul(f_m1, f_m)), f_id1), _exp_mul(_exp_sqrt(f_m), f_id1), _exp_mul(_exp_sqrt(_exp_mul(f_ka, f_m)), f_id1),
        _exp_mul(_exp_sqrt(_exp_mul(f_m1, _exp_mul(f_ka, f_m))), f_id1), _exp_mul(_exp_sqrt(_exp_mul(f_ka, f_m)), f_id1), _exp_mul(_exp_sqrt(_exp_mul(f_ka, f_m)), f_id1),
    ]
    trpt_u_sym = list(trpt_s_sym)
    for j in (0, 1, 2):
        trpt_u_sym[j] = _exp_mul(_exp_sqrt(f_l), trpt_s_sym[j])
    for j in (6, 7):
        trpt_u_sym[j] = _exp_mul(_exp_sqrt(f_ka), trpt_s_sym[j])
    f_fp = _exp_sqrt(f_m)
    ppt_s_sym = [_exp_mul(f_fp, v) for v in trpt_s_sym]
    ppt_u_sym = [_exp_mul(f_fp, v) for v in trpt_u_sym]
    pcomp_s_sym: list[tuple[Fraction, Fraction] | None] = [
        _exp_mul(_exp_mul(f_m, _exp_sqrt(_exp_mul(f_m1, f_kmax))), f_id2),
        _exp_mul(_exp_mul(f_m, _exp_sqrt(f_kmax)), f_id2),
        _exp_mul(_exp_mul(f_m, _exp_sqrt(f_kmax)), f_id2),
        _exp_mul(f_fp, q_s_sym[3]), None, None,
        _exp_mul(_exp_mul(_exp_mul(f_m, f_m), _exp_sqrt(f_m1)), f_id2),
        _exp_mul(_exp_mul(f_m, f_m), f_id2),
        _exp_mul(f_fp, q_s_sym[8]), None, None, None,
    ]
    pcomp_u_sym = [_exp_mul(_exp_sqrt(f_ka), v) for v in pcomp_s_sym]
    qs_t_sym = [_exp_add(q_s_sym[j], _exp_add(ppt_s_sym[j], pcomp_s_sym[j])) for j in range(12)]
    qu_t_sym = [_exp_add(q_u_sym[j], _exp_add(ppt_u_sym[j], pcomp_u_sym[j])) for j in range(12)]
    n_slot_sym = [f_l, f_l, f_l, f_l, f_one, f_one, f_ka, f_ka, f_l, f_one, f_one, f_one]
    is_b = (0, 1, 2, 3, 6, 7, 8)
    is_c = (4, 5, 9, 10, 11)
    c_to_i = {ci: 12 + ri for ri, ci in enumerate(is_c)}
    a_triv_sym = {3: f_id1, 6: _exp_mul(_exp_sqrt(f_m1), f_id1), 7: f_id1, 8: f_id1}
    f_v0rab = _exp_mul(_exp_sqrt(_exp_mul(f_m1, f_ka)), f_id1)

    e17_sym: list[list[tuple[Fraction, Fraction] | None]] = [[None] * 17 for _ in range(17)]
    for j in range(12):
        j_0r = j in (0, 4, 6, 9)
        j_sr = j in (6, 7, 8, 9, 10, 11)
        for i in is_b:
            i_0r = i in (0, 6)
            i_sr = i in (6, 7, 8)
            if i in a_triv_sym:
                up_slot = _exp_mul(a_triv_sym[i], _exp_add(z_sum_s[j], qu_t_sym[j]))
            else:
                mi = _exp_sqrt(f_m1) if i == 0 else f_one
                up_pt = _exp_mul(
                    _exp_mul(mi, _exp_mul(f_fp, f_id1)),
                    _exp_add(trpt_u_sym[j], _exp_add(z_sum_s[j], q_u_sym[j])),
                )
                if not j_sr:
                    up_dir = _exp_add(f_grect, _exp_mul(_exp_sqrt(f_l), f_id2))
                    if i == 2 and j in (2, 5):
                        up_dir = _exp_add(up_dir, _exp_mul(_exp_sqrt(f_l), f_id1))
                    if i_0r != j_0r:
                        up_dir = _exp_add(up_dir, f_v0rab)
                    up_adj = _exp_add(_exp_mul(mi, trpt_u_sym[j]), _exp_mul(_exp_mul(_exp_sqrt(f_l), f_id1), z_sum_s[j]))
                else:
                    mj = _exp_sqrt(f_m1) if j_0r else f_one
                    up_dir = _exp_mul(_exp_mul(mj, _exp_add(_exp_sqrt(_exp_mul(f_ka, f_m)), _exp_sqrt(f_kb))), f_id1)
                    if i == 2:
                        up_adj = _exp_mul(_exp_mul(_exp_sqrt(f_l), f_m1 if j_0r else f_one), f_id1)
                    elif i == 0:
                        up_adj = _exp_mul(_exp_mul(f_m1, _exp_sqrt(f_m1)) if j_0r else f_m1, f_id1)
                    else:
                        up_adj = _exp_mul(f_m1 if j_0r else f_one, f_id1)
                up_slot = _exp_add(_exp_add(q_u_sym[j], up_pt), _exp_add(up_dir, up_adj))
            up = _exp_mul(_exp_sqrt(n_slot_sym[i]), up_slot)
            mf = _exp_mul(_exp_sqrt(f_m1) if i_0r else f_one, _exp_sqrt(f_m1) if j_0r else f_one)
            if j == 11 and i_0r:
                mf = _exp_sqrt(_exp_mul(f_m1, f_m))
            sadj = _exp_mul(mf, f_id1)
            if i_sr == j_sr:
                if not i_sr:
                    sdir: tuple[Fraction, Fraction] | None = (
                        _exp_add(f_gsame, _exp_mul(f_l, f_id2))
                        if (i == j and i < 3)
                        else (f_gall if i == j else _exp_add(f_grect, _exp_mul(_exp_sqrt(f_l), f_id2)))
                    )
                    if i == 2 and j in (2, 5):
                        sdir = _exp_add(sdir, _exp_mul(_exp_sqrt(f_l), f_id1))
                else:
                    sdir = (
                        _exp_mul(f_l, f_id2)
                        if (i == j and i == 7)
                        else (None if i == j else _exp_mul(_exp_add(_exp_sqrt(f_l), _exp_sqrt(_exp_mul(f_ka, f_m))), f_id2))
                    )
                    if j == 11 and i == 6:
                        sdir = _exp_add(sdir, _exp_mul(_exp_sqrt(f_m1), f_id1))
                if i_0r != j_0r:
                    sdir = _exp_add(sdir, f_v0rab)
            else:
                sdir = f_grs
            same = _exp_add(qs_t_sym[j], _exp_add(sadj, sdir))
            e17_sym[i][j] = _exp_add(e17_sym[i][j], up)
            cj = c_to_i[j] if j in is_c else j
            e17_sym[i][cj] = _exp_add(e17_sym[i][cj], same)
        for i in is_c:
            i_0r = i in (4, 9)
            i_sr = i in (9, 10, 11)
            fl1 = _exp_sqrt(n_slot_sym[j]) if j in is_b else f_one
            mf = _exp_mul(_exp_sqrt(f_m1) if i_0r else f_one, _exp_sqrt(f_m1) if j_0r else f_one)
            if (i == 11 and j_0r) or (j == 11 and i_0r):
                mf = _exp_sqrt(_exp_mul(f_m1, f_m))
            sadj = _exp_mul(mf, f_id1)
            if i_sr == j_sr:
                if not i_sr:
                    sdir = _exp_add(f_grect, _exp_mul(_exp_sqrt(f_l), f_id2)) if j in is_b else _exp_add(f_gall, _exp_mul(f_l, f_id2))
                else:
                    sdir = _exp_mul(_exp_add(_exp_sqrt(f_l), _exp_sqrt(_exp_mul(f_ka, f_m))), f_id2)
                    if (i == 11 and j in (6, 9)) or (j == 11 and i == 9):
                        sdir = _exp_add(sdir, _exp_mul(_exp_sqrt(f_m1), f_id1))
                    if i == 11 and j == 11:
                        sdir = _exp_add(sdir, _exp_mul(_exp_add(_exp_mul(f_ka, f_m), _exp_sqrt(f_ka)), f_id2))
                if i_0r != j_0r:
                    sdir = _exp_add(sdir, f_v0rab)
            else:
                sdir = f_grs
            same = _exp_add(qs_t_sym[j], _exp_add(sadj, sdir))
            e17_sym[i][j] = _exp_add(e17_sym[i][j], _exp_mul(fl1, same))
            cj = c_to_i[j] if j in is_c else j
            e17_sym[c_to_i[i]][cj] = _exp_add(e17_sym[c_to_i[i]][cj], same)

    max_d_e17 = max(e17_sym[i][j][0] for i in range(17) for j in range(17) if e17_sym[i][j] is not None)
    assert max_d_e17 == Fraction(-2, 9)
    b12_s = [
        _exp_mul(_exp_sqrt(_exp_mul(f_l, f_m1)), f_id1),
        _exp_mul(_exp_sqrt(f_l), f_id1),
        _exp_mul(_exp_sqrt(f_l), f_id1),
        _exp_mul(_exp_sqrt(f_l), f_id1),
        _exp_mul(_exp_mul(f_l, _exp_sqrt(_exp_mul(f_l, f_m1))), f_id2),
        _exp_mul(_exp_mul(f_l, _exp_sqrt(f_l)), f_id2),
        _exp_mul(_exp_sqrt(_exp_mul(f_ka, f_m1)), f_id1),
        _exp_mul(_exp_sqrt(f_ka), f_id1),
        _exp_mul(_exp_sqrt(_exp_mul(f_ka, _exp_mul(f_kb, f_m))), f_id2),
        _exp_mul(_exp_mul(f_l, _exp_sqrt(_exp_mul(f_ka, _exp_mul(f_m1, f_m)))), f_id2),
        _exp_mul(_exp_mul(f_l, _exp_sqrt(_exp_mul(f_ka, f_m))), f_id2),
        _exp_mul(_exp_mul(f_l, _exp_sqrt(_exp_mul(f_ka, f_m))), f_id2),
    ]
    b17_s = b12_s + [(b12_s[ci][0] - f_l[0] / 2, b12_s[ci][1] - f_l[1] / 2) for ci in is_c]  # type: ignore[index]
    xs_17 = list(b17_s)
    for _ in range(40):
        nxs_17 = list(b17_s)
        for i in range(17):
            for j in range(17):
                if e17_sym[i][j] is not None:
                    nxs_17[i] = _exp_add(nxs_17[i], _exp_mul(e17_sym[i][j], xs_17[j]))
        if nxs_17 == xs_17:
            break
        xs_17 = nxs_17
    for idx in (0, 6):
        assert xs_17[idx] == (Fraction(-11, 18), Fraction(3, 2))
    for idx in (1, 2, 3, 7):
        assert xs_17[idx] == (Fraction(-13, 18), Fraction(1, 2))
    for idx in (4, 5, 9, 10, 11):
        assert xs_17[idx] == (Fraction(-5, 6), Fraction(9, 2))
    for idx in (8, 12, 13, 14, 15, 16):
        assert xs_17[idx] == (Fraction(-10, 9), Fraction(4))

    # Symbolic all-c 4x4 W exponent audit
    fac_row_s = [f_one, f_one, _exp_sqrt(f_m1), _exp_sqrt(f_m1)]
    m1_sq = _exp_mul(f_m1, f_m1)
    q_col_s = [
        _exp_sqrt(_exp_mul(m1_sq, _exp_mul(f_m, _exp_mul(f_kmax, f_id2)))),
        _exp_sqrt(_exp_mul(m1_sq, _exp_mul(f_m, _exp_mul(f_ka, _exp_mul(f_kb, f_id2))))),
        _exp_sqrt(_exp_mul(m1_sq, _exp_mul(f_m, _exp_mul(f_m, f_id2)))),
        _exp_sqrt(_exp_mul(m1_sq, _exp_mul(f_m, _exp_mul(f_m, _exp_mul(f_ka, f_id2))))),
    ]
    dir_g_s: list[list[tuple[Fraction, Fraction] | None]] = [
        [f_gsame, f_grect, f_grs, f_grs],
        [f_grect, f_gall, f_grs, f_grs],
        [f_grs, f_grs, None, _exp_mul(_exp_sqrt(_exp_mul(f_ka, f_m)), f_id2)],
        [f_grs, f_grs, _exp_mul(_exp_sqrt(_exp_mul(f_ka, f_m)), f_id2), _exp_mul(_exp_mul(f_ka, f_m), f_id2)],
    ]
    w_sym = [[_exp_add(dir_g_s[ri][cj], _exp_mul(fac_row_s[ri], q_col_s[cj])) for cj in range(4)] for ri in range(4)]
    max_d_w = max(w_sym[ri][cj][0] for ri in range(4) for cj in range(4) if w_sym[ri][cj] is not None)
    w_d0_entries = [(ri, cj, w_sym[ri][cj][1]) for ri in range(4) for cj in range(4) if w_sym[ri][cj][0] == max_d_w]  # type: ignore[index]
    assert max_d_w == Fraction(0)
    assert w_d0_entries == [(2, 1, Fraction(5)), (3, 1, Fraction(5))]

    # 3b. Pure 80-digit Decimal full coupled 17x17 (I - E_17) & 4x4 (I - W) solve
    def solve_thm2_b59_dec(df: Decimal, use_floor: bool = False) -> tuple[Decimal, Decimal, Decimal, Decimal, Decimal]:
        d0 = Decimal(0)
        d1 = Decimal(1)
        d2 = Decimal(2)
        d4 = Decimal(4)
        d8 = Decimal(8)
        d12 = Decimal(12)
        d16 = Decimal(16)
        c_0 = Decimal("0.05")
        c_r = Decimal(200)
        c_k = Decimal("1.56116e-6")
        g0 = d4 / Decimal(3)
        gr = d4 / Decimal(3)
        gk = d16 / Decimal(9)
        f54 = Decimal(5) / d4
        f2516 = Decimal(25) / d16
        inv_d = d1 / df
        da = df * df - d1
        inv_da = d1 / da
        ln_d = df.ln()
        k_raw = c_k * ((Decimal(5) / Decimal(9)) * ln_d).exp()
        rb_raw = c_0 * ((Decimal(8) / Decimal(9)) * ln_d).exp()
        k_val = Decimal(_dec_floor(k_raw)) if use_floor else k_raw
        r_b = Decimal(_dec_floor(rb_raw)) if use_floor else rb_raw
        m_raw = c_r * k_val * k_val / r_b
        m_val = max(d1, Decimal(_dec_floor(m_raw))) if use_floor else max(d1, m_raw)
        m1 = d1 + m_val
        ka = kb = kmax = d8 * k_val
        l_val = ka + kb
        p_sum = d1 + f2516 * ka * m_val * inv_d
        p_sum_m1 = d1 + f2516 * ka * m1 * inv_d
        bell_a = d1 + d2 * ka * inv_d
        bell_b = d1 + d2 * kb * inv_d
        bell_l = d1 + d2 * l_val * inv_d
        rho_m = df * df / (d2 * da) + df * l_val * inv_da / d2
        rho_s0_all = (df ** 3 * inv_da ** 2 / d2) * (d1 + kmax * inv_d) ** 2 + (kmax * inv_da) * (inv_d + kmax * inv_da)
        rho_pall = d2 * rho_s0_all * df

        z_sum = [
            d4 * g0 * (Decimal(3) * m1 * rho_pall).sqrt(),
            d4 * (d2 * bell_l * rho_pall).sqrt(),
            d4 * (d2 * rho_m * rho_pall).sqrt(),
            d4 * (d2 * bell_l * rho_pall).sqrt(),
            d4 * g0 * (Decimal(3) * m1 * rho_pall).sqrt(),
            d4 * (d2 * rho_m * rho_pall).sqrt(),
            d4 * gk * (Decimal(3) * m1 * p_sum).sqrt(),
            d4 * gr * (d2 * rho_m * p_sum).sqrt(),
            d4 * gr * (d2 * bell_l * p_sum).sqrt(),
            d4 * gk * (Decimal(3) * m1 * p_sum).sqrt(),
            d4 * gr * (d2 * rho_m * p_sum).sqrt(),
            d2 * gr * (f54 * bell_a * p_sum).sqrt(),
        ]
        sc = (df * df / da) ** 2
        g_same = d2 * sc * kmax * inv_da
        g_rect = d2 * sc * (ka * kb * kmax).sqrt() * inv_da
        g_all = d2 * sc * ka * kb * inv_da
        g_rs = d4 * gk * ((m_val + kb) * inv_da).sqrt()
        r_q = kmax * ((inv_da / d2) * (d1 + kmax * inv_d) + kmax * inv_d * inv_da / d2)
        q_s = [
            d4 * g0 * (m1 * r_q).sqrt() + d4 * g0 * (Decimal(6) * m_val * m1 * kmax * bell_a).sqrt() * inv_d,
            d4 * (d2 * kmax).sqrt() * inv_da + d4 * (Decimal(6) * m_val * kmax * bell_a).sqrt() * inv_d,
            d4 * (rho_m * r_q).sqrt() + d4 * (Decimal(6) * rho_m * m_val * kmax * bell_a).sqrt() * inv_d,
            d4 * (d2 * rho_pall).sqrt() * inv_d + Decimal(24) * (d2 * rho_pall).sqrt() * m_val * inv_d,
            d0, d0,
            d4 * gk * (d2 * m1 * m_val).sqrt() * inv_d + d12 * Decimal(10).sqrt() * gk * (m1 * p_sum).sqrt() * m_val * inv_d,
            d4 * gr * (d2 * rho_m * m_val).sqrt() * inv_d + d12 * Decimal(10).sqrt() * gr * (rho_m * p_sum).sqrt() * m_val * inv_d,
            d4 * gr * (d2 * p_sum).sqrt() * inv_d + Decimal(24) * (d2 * p_sum).sqrt() * m_val * inv_d,
            d0, d0, d0,
        ]
        sq_ka = ka.sqrt()
        sq_l = l_val.sqrt()
        sq_m1 = m1.sqrt()
        q_u = list(q_s)
        q_u[3] *= sq_ka
        q_u[8] *= sq_ka
        f_p = (d12 * m_val).sqrt()
        trpt_s = [
            d4 * g0 * (Decimal(3) * m1 * inv_da).sqrt(),
            d4 * (d2 * inv_da).sqrt(),
            d4 * (d2 * rho_m * inv_da).sqrt(),
            d4 * (d2 * kmax * inv_da).sqrt(),
            d4 * g0 * (Decimal(3) * m1 * kmax * inv_da).sqrt(),
            d4 * (d2 * rho_m * kmax * inv_da).sqrt(),
            d4 * gk * (d2 * m1 * m_val).sqrt() * inv_d,
            d4 * gr * (d2 * rho_m * m_val).sqrt() * inv_d,
            d4 * gr * (d2 * ka * m_val).sqrt() * inv_d,
            d4 * gk * (d2 * m1 * ka * m_val).sqrt() * inv_d,
            d4 * gr * (d2 * rho_m * ka * m_val).sqrt() * inv_d,
            d2 * gr * (d2 * ka * m_val).sqrt() * inv_d,
        ]
        trpt_u = list(trpt_s)
        for j in (0, 1, 2):
            trpt_u[j] *= sq_l
        for j in (6, 7):
            trpt_u[j] *= sq_ka
        ppt_s = [f_p * v for v in trpt_s]
        ppt_u = [f_p * v for v in trpt_u]
        pcomp_s = [
            d4 * g0 * d12 * m_val * (d2 * m1 * kmax).sqrt() * inv_da,
            d4 * d12 * m_val * (d2 * kmax).sqrt() * inv_da,
            d4 * d12 * m_val * (d2 * rho_m * kmax).sqrt() * inv_da,
            f_p * q_s[3], d0, d0,
            d4 * gk * d12 * m_val * m_val * (d2 * m1).sqrt() * inv_da,
            d4 * gr * d12 * m_val * m_val * (d2 * rho_m).sqrt() * inv_da,
            f_p * q_s[8], d0, d0, d0,
        ]
        pcomp_u = [sq_ka * v for v in pcomp_s]
        qs_t = [q_s[j] + d2 * ppt_s[j] + pcomp_s[j] for j in range(12)]
        qu_t = [q_u[j] + d2 * ppt_u[j] + pcomp_u[j] for j in range(12)]
        n_slot = [l_val, l_val, l_val, l_val, d1, d1, ka, ka, l_val, d1, d1, d1]
        a_triv = {
            3: (d2 * rho_pall).sqrt() * inv_d,
            6: d2 * (d2 * f54 * m1).sqrt() * inv_d,
            7: d2 * (d2 * rho_m).sqrt() * inv_d,
            8: d2 * (d2 * p_sum).sqrt() * inv_d,
        }
        v_0r_ab = f54 * (m1 * ka).sqrt() * inv_d
        c_pt3 = d4 * f_p * inv_d
        sq5 = Decimal(5).sqrt()
        c_dir_sr = d4 * gk * f2516 * sq5
        c_adj_sr = d2 * gk * (f2516 ** 2) * sq5 * (df * inv_da)

        e17 = [[d0] * 17 for _ in range(17)]
        for j in range(12):
            j_0r = j in (0, 4, 6, 9)
            j_sr = j in (6, 7, 8, 9, 10, 11)
            for i in is_b:
                i_0r = i in (0, 6)
                i_sr = i in (6, 7, 8)
                if i in a_triv:
                    up_slot = d2 * a_triv[i] * (z_sum[j] + qu_t[j])
                else:
                    a_same_i = (d2 * bell_b * (f54 if i == 0 else rho_m)).sqrt()
                    up_q = d2 * a_same_i * q_u[j]
                    m_i = sq_m1 if i == 0 else d1
                    up_pt = d4 * c_pt3 * m_i * (trpt_u[j] + z_sum[j] + q_u[j])
                    if not j_sr:
                        up_dir = d2 * (g_rect + sq_l * inv_da)
                        if i == 2 and j in (2, 5):
                            up_dir += d2 * rho_m * sq_l * inv_d
                        if i_0r != j_0r:
                            up_dir += d2 * v_0r_ab
                        up_adj = d2 * (m_i * trpt_u[j] + (d2 * l_val * inv_da).sqrt() * z_sum[j])
                    else:
                        m_j = sq_m1 if j_0r else d1
                        up_dir = c_dir_sr * m_j * ((ka * m_val).sqrt() + (kb * bell_b).sqrt()) * inv_d
                        if i == 2:
                            up_adj = c_adj_sr * sq_l * (m1 if j_0r else d1) * (p_sum_m1 * bell_b).sqrt()
                        elif i == 0:
                            up_adj = c_adj_sr * (m1 * sq_m1 if j_0r else m1) * (p_sum_m1 * bell_b).sqrt()
                        else:
                            up_adj = c_adj_sr * (m1 if j_0r else d1) * (p_sum_m1 * bell_b).sqrt()
                    up_slot = up_q + up_pt + up_dir + up_adj
                up = n_slot[i].sqrt() * up_slot
                a_same_i = (d2 * (rho_pall if i == 3 else (p_sum if i == 8 else bell_b)) * (f54 if i_0r else rho_m)).sqrt()
                sq_t = d2 * a_same_i * qs_t[j]
                mf = (sq_m1 if i_0r else d1) * (sq_m1 if j_0r else d1)
                if j == 11 and i_0r:
                    mf = (m1 * m_val).sqrt()
                sadj = d4 * gk * mf * inv_d
                if i_sr == j_sr:
                    if not i_sr:
                        sdir = (
                            (g_same + d2 * l_val * inv_da)
                            if (i == j and i < 3)
                            else (g_all if i == j else (g_rect + d2 * sq_l * inv_da))
                        )
                        if i == 2 and j in (2, 5):
                            sdir += d2 * rho_m * sq_l * inv_d
                    else:
                        sdir = (
                            (d2 * l_val * inv_da)
                            if (i == j and i == 7)
                            else (d0 if i == j else d2 * (sq_l + (ka * m_val).sqrt()) * inv_da)
                        )
                        if j == 11 and i == 6:
                            sdir += d4 * gk * sq_m1 * inv_d
                    if i_0r != j_0r:
                        sdir += d2 * v_0r_ab
                else:
                    sdir = g_rs
                e17[i][j] += up
                e17[i][c_to_i[j] if j in is_c else j] += sq_t + sadj + sdir
            for i in is_c:
                i_0r = i in (4, 9)
                i_sr = i in (9, 10, 11)
                fl1 = n_slot[j].sqrt() if j in is_b else d1
                extra_i = (rho_pall if not i_sr else (bell_a * p_sum if i == 11 else p_sum)).sqrt()
                sq_t_s = d2 * qs_t[j] * extra_i * (d2 * (f54 if i_0r else rho_m)).sqrt()
                mf = (sq_m1 if i_0r else d1) * (sq_m1 if j_0r else d1)
                if (i == 11 and j_0r) or (j == 11 and i_0r):
                    mf = (m1 * m_val).sqrt()
                sadj_s = d4 * gk * mf * inv_d
                if i_sr == j_sr:
                    if not i_sr:
                        sdir_s = (g_rect + d2 * sq_l * inv_da) if j in is_b else (g_all + d2 * l_val * inv_da)
                    else:
                        sdir_s = d2 * (sq_l + (ka * m_val).sqrt()) * inv_da
                        if (i == 11 and j in (6, 9)) or (j == 11 and i == 9):
                            sdir_s += d4 * gk * sq_m1 * inv_d
                        if i == 11 and j == 11:
                            sdir_s += d2 * (ka * m_val + sq_ka) * inv_da
                    if i_0r != j_0r:
                        sdir_s += d2 * v_0r_ab
                else:
                    sdir_s = g_rs
                same_slot = sq_t_s + sadj_s + sdir_s
                e17[i][j] += fl1 * same_slot
                e17[c_to_i[i]][c_to_i[j] if j in is_c else j] += same_slot

        b12 = [
            d8 * (l_val * m1).sqrt() * inv_d,
            d8 * sq_l * inv_d,
            d8 * sq_l * inv_d,
            d8 * sq_l * inv_d,
            d8 * l_val * (l_val * m1).sqrt() * inv_da,
            d8 * l_val * sq_l * inv_da,
            d8 * (ka * m1).sqrt() * inv_d,
            d8 * sq_ka * inv_d,
            d8 * (ka * kb * m_val).sqrt() * inv_da,
            d8 * l_val * (ka * m1 * m_val).sqrt() * inv_da,
            d8 * l_val * (ka * m_val).sqrt() * inv_da,
            d8 * l_val * (ka * m_val).sqrt() * inv_da,
        ]
        b17 = b12 + [b12[ci] / sq_l for ci in is_c]
        e17_norm = max(sum((e17[i][j] for i in range(17)), d0) for j in range(17))
        a17 = [[(d1 if i == j else d0) - e17[i][j] for j in range(17)] for i in range(17)]
        x = _dec_solve(a17, b17)
        assert all(v >= d0 for v in x)
        x_sl = [x[c_to_i[j]] if j in is_c else x[j] for j in range(12)]

        # Full all-c 4x4 (w_0, w_4, w_6, w_9) linear system (I - W) w = bw
        tgt_v0 = ka * kb * inv_d ** 4
        tgt_vm = kb * inv_d ** 2
        f0 = g0 * f54
        f6 = gk * f54
        fac_row = [
            (f2516 * rho_pall).sqrt(),
            (f2516 * rho_pall).sqrt(),
            (f2516 * m1 * p_sum).sqrt(),
            (f2516 * m1 * p_sum).sqrt(),
        ]
        d48 = Decimal(48)
        q_col = [
            d2 * (d48 * m1 * m1 * (m_val + d1) * kmax * inv_da).sqrt() * f0,
            d2 * (d48 * m1 * m1 * m_val * ka * kb * inv_da).sqrt() * f0,
            d2 * (d48 * m1 * m1 * (m_val + d1) ** 2 * inv_da).sqrt() * f6,
            d2 * (d48 * m1 * m1 * m_val * m_val * ka * inv_da).sqrt() * f6,
        ]
        dir_g = [
            [g_same * f0, g_rect * f0, g_rs * f6, g_rs * f6],
            [g_rect * f0, g_all * f0, g_rs * f6, g_rs * f6],
            [g_rs * f0, g_rs * f0, d0, d2 * (ka * m_val).sqrt() * inv_da * f6],
            [g_rs * f0, g_rs * f0, d2 * (ka * m_val).sqrt() * inv_da * f6, d2 * ka * m_val * inv_da * f6],
        ]
        w_mat = [[dir_g[ri][cj] + fac_row[ri] * q_col[cj] for cj in range(4)] for ri in range(4)]
        w_norm = max(sum((w_mat[ri][cj] for ri in range(4)), d0) for cj in range(4))

        bw = [
            d12 * tgt_v0.sqrt(),
            d12 * (l_val * ka * kb).sqrt() * inv_d ** 3,
            d12 * (ka * kb * kb * m1 * m_val * inv_d ** 5).sqrt(),
            d12 * (l_val * ka * kb * m1 * m_val).sqrt() * inv_d ** 3,
        ]
        f_ab_d1 = d4 * f54.sqrt() * inv_d
        f_ab_dk = d4 * gr * (f54 * ka).sqrt() * inv_d
        bw[0] += f_ab_d1 * x_sl[1] + f_ab_dk * x_sl[2]
        bw[0] += sq_m1 * v_0r_ab * (
            g_same * (x_sl[1] + x_sl[2])
            + g_rect * (x_sl[3] + x_sl[5])
            + g_rs * (x_sl[7] + x_sl[8] + x_sl[10] + x_sl[11])
        )
        bw[1] += f_ab_d1 * x_sl[3] + f_ab_dk * x_sl[5]
        bw[1] += sq_m1 * v_0r_ab * (
            g_rect * (x_sl[1] + x_sl[2])
            + g_all * (x_sl[3] + x_sl[5])
            + g_rs * (x_sl[7] + x_sl[8] + x_sl[10] + x_sl[11])
        )
        bw[2] += f_ab_dk * x_sl[7]
        bw[2] += sq_m1 * v_0r_ab * (
            g_rs * (x_sl[1] + x_sl[2] + x_sl[3] + x_sl[5])
            + d2 * (ka * m_val).sqrt() * inv_da * (x_sl[8] + x_sl[10] + x_sl[11])
        )
        bw[3] += f_ab_d1 * x_sl[8] + f_ab_dk * (x_sl[10] + x_sl[11])
        bw[3] += sq_m1 * v_0r_ab * (
            g_rs * (x_sl[1] + x_sl[2] + x_sl[3] + x_sl[5])
            + d2 * ka * m_val * inv_da * (x_sl[7] + x_sl[8] + x_sl[10] + x_sl[11])
        )

        sq_rhom = rho_m.sqrt()
        for ri in range(4):
            for j in (1, 2, 3, 5, 7, 8, 10, 11):
                mf = (m1 * m_val).sqrt() if j == 11 else sq_m1
                bw[ri] += sq_m1 * (d4 * gk * mf * inv_d) * x_sl[j]
            if ri in (0, 1):
                n_ss_p = kb if ri == 0 else ka * kb
                bw[ri] += d8 * g0 * (n_ss_p * m1 * m1 * kb * inv_da ** 2).sqrt() * x_sl[0]
                bw[ri] += d8 * gk * (n_ss_p * m1 * m1 * m_val * m_val * inv_da ** 2).sqrt() * x_sl[6]
            else:
                n_sr_i = d1 if ri == 2 else ka
                bw[ri] += d8 * g0 * (n_sr_i * m1 * m1 * m_val * kb * inv_da ** 2).sqrt() * x_sl[0]
                bw[ri] += d8 * gk * (n_sr_i * m1 * m1 * m_val ** 3 * inv_da ** 2).sqrt() * x_sl[6]
            bw[ri] += sq_m1 * (d4 * gk * m1 * inv_d) * (x_sl[4] + x_sl[9])

            fr = fac_row[ri]
            bw[ri] += d2 * fr * sq_m1 * d4 * g0 * (m1 * kb * df * inv_da ** 2).sqrt() * x_sl[0]
            bw[ri] += d2 * fr * sq_m1 * d16 * gk * (m1 * m_val ** 3 * inv_da ** 2).sqrt() * x_sl[6]
            fr_in = (f2516 * (rho_pall if ri in (0, 1) else max(bell_a, p_sum))).sqrt()
            bw[ri] += d2 * fr_in * sq_m1 * d4 * g0 * (ka * m1 * inv_da).sqrt() * x_sl[4]
            bw[ri] += d2 * fr_in * sq_m1 * d4 * gk * (ka * m1 * m_val * inv_da).sqrt() * x_sl[9]

            bw[ri] += d4 * fr * sq_m1 * d4 * sq_rhom * (inv_da + kb * inv_d ** 3).sqrt() * x_sl[1]
            bw[ri] += d4 * fr * sq_m1 * d4 * gr * sq_rhom * (ka * m_val * inv_da + inv_da).sqrt() * x_sl[8]
            bw[ri] += d4 * fr * sq_m1 * d4 * sq_rhom * (l_val * inv_da + ka * inv_da).sqrt() * x_sl[5]
            bw[ri] += d4 * fr * sq_m1 * d4 * gr * sq_rhom * (l_val * inv_da + ka * m_val * inv_da).sqrt() * x_sl[10]
            bw[ri] += d4 * fr * sq_m1 * d4 * gr * sq_rhom * (ka * inv_da + ka * m_val * inv_da).sqrt() * x_sl[11]
            bw[ri] += d4 * fr * sq_m1 * d16 * sq_rhom * (
                (l_val * inv_da * d48 * m_val * kb * inv_da).sqrt() + (kb * inv_d ** 3 + inv_da).sqrt()
            ) * x_sl[2]
            bw[ri] += d4 * fr * sq_m1 * d16 * sq_rhom * (
                inv_da.sqrt() + (ka * (m_val + d1) ** 2 * inv_da ** 2).sqrt()
            ) * x_sl[3]
            bw[ri] += d4 * fr * sq_m1 * d16 * gr * sq_rhom * (
                (l_val * inv_da * d48 * m1 * m_val * inv_da).sqrt() + ((m_val + d1) ** 3 * inv_da ** 2).sqrt()
            ) * x_sl[7]

        triv_w0 = (l_val * f2516 * m1 * d4 * bell_b * inv_da).sqrt()
        triv_w6 = (ka * f2516 * m1 * f2516 * m1 * d4 * inv_da).sqrt()
        for j in range(12):
            y_up = d2 * q_u[j] + (d2 + f_p) * trpt_u[j] + d2 * pcomp_u[j]
            bw[0] += triv_w0 * y_up * x[j]
            bw[2] += triv_w6 * y_up * x[j]
            if j in (1, 3, 8):
                zz_u = d4 * sq_rhom * (l_val * inv_da).sqrt()
            elif j == 11:
                zz_u = d4 * gr * sq_rhom * (ka * inv_da).sqrt()
            elif j in (2, 7):
                zz_u = d4 * gr * sq_rhom * (l_val * l_val * inv_da).sqrt()
            elif j in (5, 10):
                zz_u = d4 * gr * sq_rhom * (l_val * inv_da).sqrt()
            else:
                zz_u = None
            if zz_u is not None:
                bw[0] += triv_w0 * zz_u * x[j]
                bw[2] += triv_w6 * zz_u * x[j]

        bw[0] += d8 * g0 * (l_val * ka * kb * m1 * m1 * inv_da ** 2).sqrt() * (x[0] + x[4])
        bw[0] += d8 * gk * (l_val * ka * kb * m1 * m1 * m_val * inv_da ** 2).sqrt() * (x[6] + x[9])
        bw[2] += d8 * g0 * (ka * l_val * kmax * m1 * m1 * m_val * inv_da ** 2).sqrt() * x[0]
        bw[2] += d8 * g0 * (ka * ka * kb * m1 * m1 * m_val * inv_da ** 2).sqrt() * x[4]
        bw[2] += d8 * gk * (ka * ka * m1 * m1 * m_val * m_val * inv_da ** 2).sqrt() * (x[6] + x[9])

        a4 = [[(d1 if i == j else d0) - w_mat[i][j] for j in range(4)] for i in range(4)]
        w_sol = _dec_solve(a4, bw)
        assert all(v >= d0 for v in w_sol)
        w0_sq, w4_sq, w6_sq, w9_sq = (v * v for v in w_sol)

        off_0 = d1 + f2516 * m1 * kmax * inv_da
        off_4 = d1 + f2516 * m1 * ka * kb * inv_da
        off_9 = d1 + f2516 * m1 * ka * m_val * inv_da
        v0_zzh_0r = Decimal(5) * g0 * g0 * (off_0 * w0_sq + off_4 * w4_sq) + Decimal(5) * gk * gk * (w6_sq + off_9 * w9_sq)
        v0_zhz = (
            d4 * g0 * g0 * (m1 * kb * inv_d ** 3 + inv_da) * x_sl[0] ** 2
            + d4 * g0 * g0 * (ka * m1 * inv_da) * x_sl[4] ** 2
            + d4 * gk * gk * (m_val * inv_da) * x_sl[6] ** 2
            + d4 * gk * gk * (ka * m1 * m_val * inv_da) * x_sl[9] ** 2
            + d4 * rho_m * (kb * inv_d ** 3 + inv_da) * (x_sl[1] ** 2 + x_sl[2] ** 2)
            + d4 * rho_m * (ka * inv_da) * (x_sl[3] ** 2 + x_sl[5] ** 2)
            + d4 * gr * gr * rho_m * (m_val * inv_da) * x_sl[7] ** 2
            + d4 * gr * gr * rho_m * (ka * m_val * inv_da) * (x_sl[8] ** 2 + x_sl[10] ** 2 + x_sl[11] ** 2)
        )
        v0_zzh_ms = d4 * rho_m * inv_da * (
            x_sl[1] ** 2 + l_val * x_sl[2] ** 2 + x_sl[3] ** 2 + l_val * x_sl[5] ** 2
            + l_val * gr * gr * x_sl[7] ** 2 + gr * gr * x_sl[8] ** 2 + l_val * gr * gr * x_sl[10] ** 2
            + ka * gr * gr * p_sum * x_sl[11] ** 2
        )
        v0_tot = Decimal(25) * (d8 * tgt_v0 + v0_zzh_0r + v0_zhz + v0_zzh_ms)

        vm_zzh_0r = d16 * l_val * m1 * (g0 * g0 * (off_0 * w0_sq + off_4 * w4_sq) + gk * gk * (w6_sq + off_9 * w9_sq))
        vm_zhz_04 = Decimal(10) * g0 * g0 * (
            (ka * kb * inv_da + inv_d) * x_sl[0] ** 2 + m1 * ka * (ka * kb * inv_da + inv_d) * x_sl[4] ** 2
        )
        vm_z69_zhz = Decimal(20) * gk * gk * (m1 * m_val * l_val * inv_da) * (x_sl[6] ** 2 + ka * x_sl[9] ** 2)
        vm_ms_raw = d16 * rho_m * (
            x_sl[1] ** 2 + x_sl[2] ** 2 + x_sl[3] ** 2 + x_sl[5] ** 2
            + gr * gr * (x_sl[7] ** 2 + x_sl[8] ** 2 + x_sl[10] ** 2 + bell_a * p_sum * x_sl[11] ** 2)
        )
        vm_proj = d4 * sum(((qs_t[j] ** 2) * (x_sl[j] ** 2) for j in range(12)), d0)
        vm_tot = Decimal(50) * (d8 * tgt_vm + d8 * m_val * tgt_v0 + vm_zzh_0r + vm_zhz_04 + vm_z69_zhz + vm_ms_raw + vm_proj)

        vbr_zzh_0r = d16 * m1 * (g0 * g0 * (off_0 * w0_sq + off_4 * w4_sq) + gk * gk * (w6_sq + off_9 * w9_sq))
        vbr_zhz_04 = Decimal(10) * g0 * g0 * m1 * (
            (m1 * kb * inv_d ** 3 + inv_da) * x_sl[0] ** 2 + ka * m1 * inv_da * x_sl[4] ** 2
        )
        vbr_z69_zhz = Decimal(20) * gk * gk * (m1 * m1 * m_val * inv_da) * (x_sl[6] ** 2 + ka * x_sl[9] ** 2)
        vbr_tot = Decimal(50) * (d8 * m_val * tgt_v0 + vbr_zzh_0r + vbr_zhz_04 + vbr_z69_zhz + vm_ms_raw + vm_proj)
        return e17_norm, w_norm, v0_tot / tgt_v0, vm_tot / tgt_vm, vbr_tot / tgt_vm

    thm2_summary = {}
    with localcontext() as ctx:
        ctx.prec = 80
        for lbl, df, flr in (
            ("2e44", Decimal(2 * 10**44), True),
            ("1e100", Decimal(10) ** 100, False),
            ("1e300", Decimal(10) ** 300, False),
        ):
            e17n, wn, v0r, vmr, vbrr = solve_thm2_b59_dec(df, use_floor=flr)
            assert e17n < Decimal("1e-18")
            assert wn < Decimal("1e-15")
            assert v0r <= Decimal("2332920")
            assert vmr <= Decimal("199512")
            assert vbrr <= Decimal("199112")
            thm2_summary[lbl] = {
                "E17_1": float(f"{e17n:.4e}"),
                "W_1": float(f"{wn:.4e}"),
                "V0_over_t": round(float(v0r), 2),
                "VM_over_t": round(float(vmr), 2),
                "VBR_over_t": round(float(vbrr), 2),
            }
        # Confirm continuous relaxation at 2e44 matches floored ceiling too
        _, wn_c, v0r_c, vmr_c, vbrr_c = solve_thm2_b59_dec(Decimal(2 * 10**44), use_floor=False)
        assert wn_c < Decimal("1e-15") and v0r_c <= Decimal("2332920")
        assert vmr_c <= Decimal("199512") and vbrr_c <= Decimal("199112")
        assert abs(thm2_summary["1e100"]["V0_over_t"] - thm2_summary["1e300"]["V0_over_t"]) < 1e-6

    # 4. Cor. 2A exact Fraction exponent check (eps = d^{-a})
    def f_new(a: Fraction) -> Fraction:
        return min(a, Fraction(5, 9) + a / 2, Fraction(23, 18) + a / 4)

    def f_old(a: Fraction) -> Fraction:
        return min(a, Fraction(1, 2) + a / 2, Fraction(5, 4) + a / 4)

    bp1, bp2, bp_asb13 = Fraction(10, 9), Fraction(26, 9), Fraction(46, 9)
    assert bp1 == Fraction(5, 9) + bp1 / 2
    assert Fraction(5, 9) + bp2 / 2 == Fraction(23, 18) + bp2 / 4
    assert Fraction(23, 18) + bp_asb13 / 4 == bp_asb13 / 2
    # Eliminated geometric mean (d^{5/9} eps^{-1/2})^{1/3} (d^{23/18} eps^{-1/4})^{2/3} = d^{28/27} eps^{-1/3}
    for a_t in (Fraction(0), Fraction(1), bp1, bp2, Fraction(4)):
        gm = Fraction(1, 3) * (Fraction(5, 9) + a_t / 2) + Fraction(2, 3) * (Fraction(23, 18) + a_t / 4)
        assert gm == Fraction(28, 27) + a_t / 3
    # Piecewise-linear strict gap check over all a > 1 (all knot intervals + tail slope)
    knots_2a = [Fraction(0), Fraction(1), bp1, Fraction(2), bp2, Fraction(3), bp_asb13, Fraction(10)]
    for a_t in knots_2a:
        if a_t <= 1:
            assert f_new(a_t) == f_old(a_t) == a_t
        else:
            gap = f_new(a_t) - f_old(a_t)
            assert gap > 0
            if bp1 <= a_t <= bp2:
                assert gap == Fraction(1, 18)
            elif bp2 < a_t < Fraction(3):
                assert gap == Fraction(7, 9) - a_t / 4 > Fraction(1, 36)
            elif a_t >= Fraction(3):
                assert gap == Fraction(1, 36)
    # Interior check on (1, 10/9) and tail slope equality for a >= 3
    a_mid1 = Fraction(19, 18)
    assert f_new(a_mid1) - f_old(a_mid1) == (a_mid1 - 1) / 2 == Fraction(1, 36)
    assert (f_new(Fraction(20)) - f_old(Fraction(20))) == Fraction(1, 36)
    # Padding check at a = 5/9
    assert f_old(Fraction(5, 9)) == Fraction(5, 9)

    # 5. Exact closed form r(d) in proofs/20:L144 for AD_{all->0}(3/4) vs AD_{0->1}(q -> 0+)
    with localcontext() as ctx:
        ctx.prec = 80

        def r_closed_dec(d_val: Decimal) -> Decimal:
            inner = (
                Decimal(10) * d_val * d_val
                + Decimal(18) * d_val
                + Decimal(9)
                + Decimal(6) * d_val * ((d_val + Decimal(2)) * (d_val - Decimal(1))).sqrt()
            )
            return (Decimal(5) * d_val - Decimal(3) + inner.sqrt()) / (Decimal(8) * d_val)

        r2_exact = (Decimal(7) + Decimal(109).sqrt()) / Decimal(16)
        assert abs(r_closed_dec(Decimal(2)) - r2_exact) < Decimal("1e-75")
        assert Decimal("1.090019156806") < r2_exact < Decimal("1.090019156807")
        d_asym = Decimal(10) ** 20
        asym_coeff = d_asym * (r_closed_dec(d_asym) - Decimal(9) / Decimal(8))
        assert abs(asym_coeff + Decimal(3) / Decimal(64)) < Decimal("1e-18")
        r_vals_f = {d: float(r_closed_dec(Decimal(d))) for d in (2, 3, 5)}

    max_r_lim_err = 0.0
    max_r_q_err = 0.0
    for d in (2, 3, 5):
        a_ks = _ad_all_to_0_kraus(d, 0.75)
        # Exact q -> 0+ limit operator: K_0 = I_d, K_1 = sqrt(d) |1><0|
        k0_lim = np.eye(d, dtype=complex)
        k1_lim = np.zeros((d, d), dtype=complex)
        k1_lim[1, 0] = math.sqrt(d)
        m_lim = np.zeros((d * d, d * d), dtype=complex)
        for k_op in (k0_lim, k1_lim):
            for a_op in a_ks:
                m_lim += np.outer((k_op @ a_op).reshape(-1), (a_op @ k_op).reshape(-1).conj()) / d
        rat_lim = 0.5 * trace_norm(m_lim)
        max_r_lim_err = max(max_r_lim_err, abs(rat_lim - r_vals_f[d]))

        # Literal finite q = 1e-8 ratio (and direct Choi cross-check at d = 2, 3)
        q_val = 1e-8
        l0 = np.diag([math.sqrt(1.0 - q_val)] + [1.0] * (d - 1)).astype(complex)
        l1 = np.zeros((d, d), dtype=complex)
        l1[1, 0] = math.sqrt(q_val)
        lam0, lam1 = (d - q_val) / d, q_val / d
        gamma_b = 1.0 - lam0 * lam0 - lam1 * lam1
        d01 = np.zeros((d * d, d * d), dtype=complex)
        for lam_a, l_op in ((lam0, l0), (lam1, l1)):
            k_can = l_op / math.sqrt(lam_a)
            for a_op in a_ks:
                d01 -= lam_a * (1.0 - lam_a) * np.outer((k_can @ a_op).reshape(-1), (a_op @ k_can).reshape(-1).conj()) / d
        rat_q = (0.5 * trace_norm(d01)) / (0.5 * gamma_b)
        max_r_q_err = max(max_r_q_err, abs(rat_q - r_vals_f[d]))

        if d in (2, 3):
            q_c = 1e-4
            l0_c = np.diag([math.sqrt(1.0 - q_c)] + [1.0] * (d - 1)).astype(complex)
            l1_c = np.zeros((d, d), dtype=complex)
            l1_c[1, 0] = math.sqrt(q_c)
            kb_c = [l0_c, l1_c]
            gb_c = 2.0 * (q_c / d) * (1.0 - q_c / d)
            rat_choi = trace_dist(
                _cu3_phi_b_choi(a_ks, kb_c, d),
                choi_state_id_chan(full_switch_kraus(a_ks, kb_c, ctrl0_order="BA"), 2 * d),
            ) / (0.5 * gb_c)
            assert abs(rat_choi - r_vals_f[d]) < 5e-4
            if d == 2:
                assert abs(rat_choi - 1.0900146664) < 1e-8

    assert max_r_lim_err < 1e-14 and max_r_q_err < 1e-7

    return {
        "pass": True,
        "lem51_cK": "1.56116e-6",
        "lem51_slack_401": slack_str,
        "lem51_C3_1_400": c3_400_f,
        "lem51_C3_1_4": c3_4_f,
        "lem51_phi_rate": phi_rate_f,
        "lem51_k_need": k_need,
        "lem51_k_at_2e44": k_ninth,
        "lem51_k_at_3e29": k_sixth,
        "lem51_d_K4": d_k4,
        "zero_M1_max_err": max_zm1_err,
        "M0_N0_orth_err": max_m0_err,
        "sym_E17_max_deg_d": str(max_d_e17),
        "sym_W_max_deg_d": str(max_d_w),
        "thm2_dec80": thm2_summary,
        "cor2a_breakpoints": [str(bp1), str(bp2), str(bp_asb13)],
        "p20_r_d2_d3_d5": {str(d): round(r_vals_f[d], 12) for d in (2, 3, 5)},
        "p20_r_lim_err": max_r_lim_err,
        "p20_r_q1e8_err": max_r_q_err,
    }


CHECKS = {
    "check_1_asb62_berezin_toeplitz": check_1_asb62_berezin_toeplitz,
    "check_2_asb63_65_swap_contraction_and_phase": check_2_asb63_65_swap_contraction_and_phase,
    "check_3_asb66_67_weak_sar_and_depth2": check_3_asb66_67_weak_sar_and_depth2,
    "check_4_asb68_71_linear_depth2_ub1_ub2_ub4": check_4_asb68_71_linear_depth2_ub1_ub2_ub4,
    "check_5_asb72_73_wh_online_and_switch": check_5_asb72_73_wh_online_and_switch,
    "check_6_asb75_hodge_sym_pbt_and_nogo": check_6_asb75_hodge_sym_pbt_and_nogo,
    "check_7_asb76_77_all_d_eu_and_separation": check_7_asb76_77_all_d_eu_and_separation,
    "check_8_asb78_80_corner_cusp_and_3way": check_8_asb78_80_corner_cusp_and_3way,
    "check_9_asb81_82_gram_and_koracle": check_9_asb81_82_gram_and_koracle,
    "check_10_asb83_unrestricted_d2318": check_10_asb83_unrestricted_d2318,
}


def main() -> None:
    t0 = time.perf_counter()
    results = {}
    for name, fn in CHECKS.items():
        ts = time.perf_counter()
        res = fn()
        res["elapsed_s"] = round(time.perf_counter() - ts, 3)
        results[name] = res
        print(f"[PASS] {name} ({res['elapsed_s']:.3f}s)")
    total_s = round(time.perf_counter() - t0, 3)
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_bytes((json.dumps(results, indent=2) + "\n").encode("utf-8"))
    print(f"All {len(CHECKS)}/{len(CHECKS)} Milestone 4 checks PASSED in {total_s:.3f}s -> {EVIDENCE_PATH.name}")


if __name__ == "__main__":
    main()
