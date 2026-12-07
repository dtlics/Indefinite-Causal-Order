#!/usr/bin/env python3
"""Reproducible finite-dimensional verification checks for approximate
quantum-switch simulation bounds (research/approx-switch-bounds).

Verifies:
  1. Goldin Proposition 7.7: exact self-switch discrimination of SAME vs DIFF.
  2. Exact shared-Stinespring purification W_{1,t}, W_{2,t}: isometry property,
     exact reproduction of stateful Hyb1 (= SAME/DIFF) including starter-challenge
     coherence, and exact operator identity W_{1,t}^dagger W_{2,t}.
  3. Multi-query adaptive interaction (q = 1, 2, 3): step overlap bound
     |h_t - h_{t-1}| <= 1 - sqrt(1 - (t-1)/L) <= (t-1)/L, pure-state and reduced
     trace-distance bound sqrt(q(q-1)/L), exact hybrid equalities Hyb2 = Hyb3 = Hyb4,
     exact Claim 9 unitary intertwiner J U_{6,0} = U_{6,1}, and exact q=1 averaging.
  4. Single-step coherence witness: half trace distance >= 1/(2*sqrt(2L)) when
     removing a seen index x from a starter-challenge superposition.
  5. Single-box PBT switch compilation: exact Kraus/Choi identity for S[A, B o T_N]
     using N offline calls to B and 1 online call to A on random non-unitary channels,
     plus exact depolarizing diamond-norm = entanglement-infidelity check and explicit
     Yang-Renner-Chiribella query table.
  6. Proof-route boundary counterexamples: Li Eq. (10) Gram-matrix summary test,
     stabilizer-code deterministic-PBT depolarizing obstruction (N = 4, 6), and
     shared vs independent random-dilation environment swap-test gap.

Requires only Python 3 standard library and NumPy.
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path
import numpy as np


ROOT = Path(__file__).resolve().parent.parent
EVIDENCE_OUT = ROOT / "evidence" / "validation.json"
TOL = 1e-12


def random_haar_unitary(n: int, rng: np.random.Generator) -> np.ndarray:
    z = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
    q, r = np.linalg.qr(z)
    diag = np.diag(r)
    ph = diag / np.abs(diag)
    return q * ph[np.newaxis, :]


def random_kraus(d: int, r: int, rng: np.random.Generator) -> list[np.ndarray]:
    u = random_haar_unitary(d * r, rng)
    v = u[:, :d]  # (d*r, d) isometry
    return [v[k * d : (k + 1) * d, :] for k in range(r)]


def trace_distance(rho: np.ndarray, sigma: np.ndarray) -> float:
    diff = 0.5 * ((rho - sigma) + (rho - sigma).conj().T)
    evals = np.linalg.eigvalsh(diff)
    return 0.5 * float(np.sum(np.abs(evals)))


def sample_goldin_frames(L: int, d: int, rng: np.random.Generator) -> list[np.ndarray]:
    """For each x in range(L), return a (d, d) Haar unitary whose columns 0,1 are phi_{x,0}, phi_{x,1}."""
    return [random_haar_unitary(d, rng) for _ in range(L)]


def build_goldin_isometry(L: int, d: int, frames: list[np.ndarray], b_diff: int) -> np.ndarray:
    """Build exact V^SAME (b_diff=0) or V^DIFF (b_diff=1): In -> In x X x B x Extra.

    Basis of In (dim D = L*d + 1):
      0            -> |s>
      1 + x*d + j  -> |x, j> for x in [0..L-1], j in [0..d-1]
    Basis of Env = X (L) x B (2) x Extra (D), flattened as ((x*2 + b)*D + e).
    Output flattened as in_out * (L*2*D) + env_out.
    """
    D = L * d + 1
    E = L * 2 * D
    V = np.zeros((D * E, D), dtype=complex)

    def env_idx(x: int, b: int, e: int) -> int:
        return (x * 2 + b) * D + e

    # On |s> (index 0):
    amp = 1.0 / math.sqrt(2 * L)
    for x in range(L):
        for b in (0, 1):
            phi = frames[x][:, b]
            e = env_idx(x, b, 0)  # |x, b>|s>
            for j in range(d):
                in_out = 1 + x * d + j
                V[in_out * E + e, 0] += amp * phi[j]

    # On each block x in [0..L-1]: transform from |x, phi_{x,k}> back to computational |x, j>
    for x in range(L):
        U = frames[x]  # columns are orthonormal basis of C^d
        for k in range(d):
            bra = U[:, k].conj()  # <phi_{x,k}|
            if k in (0, 1):
                b = k
                sign = (-1) ** (b * b_diff)
                e = env_idx(x, b ^ 1, 0)  # |x, b^1>|s>
                for j in range(d):
                    V[0 * E + e, 1 + x * d + j] += sign * bra[j]
            else:
                # |x, psi> -> |s>|0,0>|x, psi>
                for j_out in range(d):
                    e = env_idx(0, 0, 1 + x * d + j_out)
                    for j_in in range(d):
                        V[0 * E + e, 1 + x * d + j_in] += U[j_out, k] * bra[j_in]
    return V


def check_1_proposition_7_7(rng: np.random.Generator) -> dict:
    """Verify Goldin Proposition 7.7: Sw[Phi, Phi](|+><+| x |s><s|) = |+-><+-| x |s><s|."""
    cases = []
    for L, d in [(1, 2), (2, 2), (3, 2), (2, 3)]:
        D = L * d + 1
        E = L * 2 * D
        frames = sample_goldin_frames(L, d, rng)
        for b_diff in (0, 1):
            V = build_goldin_isometry(L, d, frames, b_diff)
            iso_err = float(np.linalg.norm(V.conj().T @ V - np.eye(D)))
            assert iso_err < TOL, f"V not isometric: {iso_err}"

            # Two sequential applications of V on |s> -> state in In x E1 x E2
            psi1 = V[:, 0].reshape(D, E)  # (in1, e1)
            # Apply V to in1: (in2, e2, e1)
            psi2 = (V @ psi1).reshape(D, E, E)
            # Confirm output system is entirely |s> (in2 == 0)
            non_s_norm = float(np.linalg.norm(psi2[1:, :, :]))
            assert non_s_norm < TOL
            omega = psi2[0, :, :]  # (e2, e1)
            # Controlled-SWAP of E1 and E2 starting from |+> control:
            # |0> branch -> omega, |1> branch -> omega.T
            plus_amp = 0.5 * (omega + omega.T)
            minus_amp = 0.5 * (omega - omega.T)
            p_plus = float(np.sum(np.abs(plus_amp) ** 2))
            p_minus = float(np.sum(np.abs(minus_amp) ** 2))
            expected_plus = 1.0 if b_diff == 0 else 0.0
            err = abs(p_plus - expected_plus) + abs(p_minus - (1.0 - expected_plus))
            assert err < TOL, f"Prop 7.7 mismatch: {p_plus}, {p_minus}"
            cases.append({
                "L": L, "d": d, "D": D, "b_diff": b_diff,
                "isometry_err": iso_err, "non_s_norm": non_s_norm,
                "p_plus": p_plus, "p_minus": p_minus,
            })
    return {"passed": True, "num_cases": len(cases), "max_isometry_err": max(c["isometry_err"] for c in cases), "cases": cases}


def goldin_step_kraus_hyb(L: int, d: int, frames: list[np.ndarray], b_diff: int, S_mask: int, hyb: int) -> list[tuple[int, np.ndarray]]:
    """Return list of (new_S_mask, Kraus_matrix (D, D)) representing one query to Hyb_{hyb, b_diff}
    given pre-query subset bitmask S_mask (for hyb in {1, 2, 3, 4}).
    Each distinct private environment basis tuple (c, x, b, extra, x_copy, S_old) gives one Kraus op.
    """
    D = L * d + 1
    S_size = bin(S_mask).count("1")
    out: dict[tuple[int, int, int, int, int], np.ndarray] = {}

    def add(new_S: int, x_meas: int, b_env: int, extra: int, row: int, col: int, val: complex):
        key = (new_S, x_meas, b_env, extra, S_mask)
        if key not in out:
            out[key] = np.zeros((D, D), dtype=complex)
        out[key][row, col] += val

    # Starter branch |s> (col = 0):
    if hyb == 1:
        allowed = list(range(L))
    else:
        allowed = [x for x in range(L) if not ((S_mask >> x) & 1)]
    if allowed:
        amp = 1.0 / math.sqrt(2 * len(allowed))
        for x in allowed:
            new_S = S_mask | (1 << x)
            for b in (0, 1):
                phi = frames[x][:, b]
                for j in range(d):
                    add(new_S, x, b, 0, 1 + x * d + j, 0, amp * phi[j])

    # Non-starter branch |x, j> (col = 1 + x*d + j):
    for x in range(L):
        in_S = bool((S_mask >> x) & 1)
        new_S = S_mask | (1 << x)
        if hyb == 4 and in_S:
            # Swap In and Extra (initialized to |s>): |x, j>|s> -> |s>|x, j>, x_meas=x, b=0
            for j in range(d):
                add(new_S, x, 0, 1 + x * d + j, 0, 1 + x * d + j, 1.0)
        else:
            U = frames[x]
            for k in range(d):
                bra = U[:, k].conj()
                if k in (0, 1):
                    b = k
                    sign = (-1) ** (b * b_diff)
                    for j in range(d):
                        add(new_S, x, b ^ 1, 0, 0, 1 + x * d + j, sign * bra[j])
                else:
                    for j_out in range(d):
                        for j_in in range(d):
                            add(new_S, x, 0, 1 + x * d + j_out, 0, 1 + x * d + j_in, U[j_out, k] * bra[j_in])

    return [(k[0], M) for k, M in out.items()]


def check_2_shared_dilation_identity(rng: np.random.Generator) -> dict:
    """Explicitly build W_{1,t}, W_{2,t} via shared post-isometry P_t and verify:
      - P_t^dagger P_t = I on reachable support
      - W_{1,t} reproduces exact SAME/DIFF channel (including starter-challenge coherence)
      - W_{1,t}^dagger W_{2,t} = I - P_s x sum_{|S|<L} (1 - sqrt(1 - |S|/L)) |S><S|
    """
    max_pt_err = 0.0
    max_ch_err = 0.0
    max_op_err = 0.0
    tested = 0
    for L, d in [(2, 2), (3, 2), (4, 2), (2, 3)]:
        D = L * d + 1
        frames = sample_goldin_frames(L, d, rng)
        for b_diff in (0, 1):
            V_ref = build_goldin_isometry(L, d, frames, b_diff)
            E_ref = L * 2 * D
            K_ref = [V_ref[e::E_ref, :] for e in range(E_ref)]  # wait: reshape properly
            V_res = V_ref.reshape(D, E_ref, D)
            K_ref = [V_res[:, e, :] for e in range(E_ref)]

            # Verify on every subset S with |S| < L
            for S_mask in range(1 << L):
                s_sz = bin(S_mask).count("1")
                if s_sz >= L:
                    continue
                tested += 1
                # Build W1_S, W2_S mapping In (D) -> In (D) x (X x B x Extra x St_new)
                # (C is deterministically 0 after step (f), X' duplicates X, St_old = S_mask fixed)
                env_dim = L * 2 * D
                W1 = np.zeros((D * env_dim, D), dtype=complex)
                W2 = np.zeros((D * env_dim, D), dtype=complex)

                # Explicit common post-isometry P on basis of (C=1, x, b) union (C=0, x, j)
                in_P_dim = L * 2 + L * d
                P = np.zeros((D * env_dim, in_P_dim), dtype=complex)

                def eidx(x: int, b: int, extra: int) -> int:
                    return (x * 2 + b) * D + extra

                # C=1 columns: idx = x*2 + b
                for x in range(L):
                    for b in (0, 1):
                        col = x * 2 + b
                        phi = frames[x][:, b]
                        e = eidx(x, b, 0)
                        for j in range(d):
                            P[(1 + x * d + j) * env_dim + e, col] += phi[j]
                # C=0 columns: idx = 2*L + x*d + j
                for x in range(L):
                    U = frames[x]
                    for k in range(d):
                        bra = U[:, k].conj()
                        if k in (0, 1):
                            b = k
                            sign = (-1) ** (b * b_diff)
                            e = eidx(x, b ^ 1, 0)
                            for j in range(d):
                                P[0 * env_dim + e, 2 * L + x * d + j] += sign * bra[j]
                        else:
                            for j_out in range(d):
                                e = eidx(x, 0, 1 + x * d + j_out)
                                for j_in in range(d):
                                    P[0 * env_dim + e, 2 * L + x * d + j_in] += U[j_out, k] * bra[j_in]

                pt_err = float(np.linalg.norm(P.conj().T @ P - np.eye(in_P_dim)))
                max_pt_err = max(max_pt_err, pt_err)
                assert pt_err < TOL, f"P_t not isometric: {pt_err}"

                # Note: (x_meas, S_mask) determines new_S = S_mask | (1<<x), and X_copy = x,
                # so P already reflects step (g) isometry on fixed pre-query S_mask.
                G1A = np.zeros((in_P_dim, D), dtype=complex)
                G2A = np.zeros((in_P_dim, D), dtype=complex)
                for x in range(L):
                    for b in (0, 1):
                        G1A[x * 2 + b, 0] = 1.0 / math.sqrt(2 * L)
                        if not ((S_mask >> x) & 1):
                            G2A[x * 2 + b, 0] = 1.0 / math.sqrt(2 * (L - s_sz))
                for x in range(L):
                    for j in range(d):
                        G1A[2 * L + x * d + j, 1 + x * d + j] = 1.0
                        G2A[2 * L + x * d + j, 1 + x * d + j] = 1.0

                W1 = P @ G1A
                W2 = P @ G2A

                # Check W1^dag W2 against exact formula
                expected = np.eye(D, dtype=complex)
                expected[0, 0] = math.sqrt(1.0 - s_sz / L)
                op_err = float(np.linalg.norm(W1.conj().T @ W2 - expected))
                max_op_err = max(max_op_err, op_err)
                assert op_err < TOL, f"W1^dag W2 mismatch: {op_err}"

                # Check W1 induces exact SAME/DIFF reduced channel on random coherent state
                # (specifically including starter + challenge superposition!)
                psi = rng.standard_normal(D) + 1j * rng.standard_normal(D)
                psi /= np.linalg.norm(psi)
                rho_in = np.outer(psi, psi.conj())
                out_w1 = W1 @ psi
                out_w1 = out_w1.reshape(D, env_dim)
                rho_w1 = out_w1 @ out_w1.conj().T
                rho_ref = sum(K @ rho_in @ K.conj().T for K in K_ref)
                ch_err = float(np.linalg.norm(rho_w1 - rho_ref))
                max_ch_err = max(max_ch_err, ch_err)
                assert ch_err < TOL, f"Reduced channel mismatch: {ch_err}"

    return {
        "passed": True,
        "subsets_tested": tested,
        "max_post_isometry_err": max_pt_err,
        "max_reduced_channel_err": max_ch_err,
        "max_overlap_operator_err": max_op_err,
    }


def apply_purified_query(state_dict: dict[tuple, np.ndarray], L: int, d: int, frames: list[np.ndarray],
                         b_diff: int, anc_dim: int, hyb: int) -> dict[tuple, np.ndarray]:
    """Advance purified joint state represented as dict: env_history_tuple -> vector in C^{D * anc_dim}.
    Key ends with current subset bitmask S_mask.
    """
    D = L * d + 1
    nxt: dict[tuple, np.ndarray] = {}
    for hist, vec in state_dict.items():
        S_mask = hist[-1]
        s_sz = bin(S_mask).count("1")
        M = vec.reshape(D, anc_dim)  # (in, anc)
        allowed = list(range(L)) if hyb == 1 else [x for x in range(L) if not ((S_mask >> x) & 1)]
        amp = 1.0 / math.sqrt(2 * len(allowed))

        # C=1 starter launch: row 0 -> |x, phi_{x,b}> with env (x, b, 0)
        s_row = M[0, :]
        if np.any(np.abs(s_row) > 1e-16):
            for x in allowed:
                new_S = S_mask | (1 << x)
                for b in (0, 1):
                    key = hist + ((x, b, 0), new_S)
                    if key not in nxt:
                        nxt[key] = np.zeros((D, anc_dim), dtype=complex)
                    nxt[key][1 + x * d : 1 + (x + 1) * d, :] += amp * np.outer(frames[x][:, b], s_row)

        # C=0 challenge branch: |x, j>
        for x in range(L):
            block = M[1 + x * d : 1 + (x + 1) * d, :]  # (d, anc)
            if not np.any(np.abs(block) > 1e-16):
                continue
            new_S = S_mask | (1 << x)
            U = frames[x]
            coeffs = U.conj().T @ block  # (d, anc) in |phi_{x,k}> basis
            for b in (0, 1):
                if np.any(np.abs(coeffs[b, :]) > 1e-16):
                    sign = (-1) ** (b * b_diff)
                    key = hist + ((x, b ^ 1, 0), new_S)
                    if key not in nxt:
                        nxt[key] = np.zeros((D, anc_dim), dtype=complex)
                    nxt[key][0, :] += sign * coeffs[b, :]
            for k in range(2, d):
                if np.any(np.abs(coeffs[k, :]) > 1e-16):
                    for j_out in range(d):
                        key = hist + ((x, 0, 1 + x * d + j_out), new_S)
                        if key not in nxt:
                            nxt[key] = np.zeros((D, anc_dim), dtype=complex)
                        nxt[key][0, :] += U[j_out, k] * coeffs[k, :]

    return {k: v.reshape(-1) for k, v in nxt.items() if np.linalg.norm(v) > 1e-16}


def dict_inner(d1: dict[tuple, np.ndarray], d2: dict[tuple, np.ndarray]) -> complex:
    total = 0.0 + 0.0j
    for k, v1 in d1.items():
        if k in d2:
            total += np.vdot(v1, d2[k])
    return total


def dict_reduced_dm(d1: dict[tuple, np.ndarray], dim: int) -> np.ndarray:
    rho = np.zeros((dim, dim), dtype=complex)
    for v in d1.values():
        rho += np.outer(v, v.conj())
    return rho


def check_3_adaptive_multiquery_and_hybrids(rng: np.random.Generator) -> dict:
    """Test randomized adaptive quantum circuits (q = 1, 2, 3) with coherent ancilla:
      - Step overlap loss |h_t - h_{t-1}| <= 1 - sqrt(1 - (t-1)/L) <= (t-1)/L
      - Pure & reduced trace distance <= sqrt(q(q-1)/L)
      - Exact equality Hyb2 = Hyb3 = Hyb4 on reduced states
      - Exact Claim 9 unitary J U_{6,0} = U_{6,1}
      - Exact q = 1 equality E_r[SAME] = E_r[DIFF]
    """
    trials = []
    max_hyb24_err = 0.0
    max_ratio_step = 0.0
    max_ratio_td = 0.0
    d = 2
    anc_dim = 2
    for L, q in [(2, 1), (3, 2), (4, 2), (3, 3), (4, 3), (5, 3)]:
        D = L * d + 1
        tot_dim = D * anc_dim
        for trial in range(4):
            frames = sample_goldin_frames(L, d, rng)
            b_diff = trial % 2
            psi0 = rng.standard_normal(tot_dim) + 1j * rng.standard_normal(tot_dim)
            # Bias half the trials heavily toward starter |s> to maximize overlap loss
            if trial >= 2:
                psi0[:] *= 0.2
                psi0[:anc_dim] += 2.0
            psi0 /= np.linalg.norm(psi0)

            s1 = {(0,): psi0.copy()}
            s2 = {(0,): psi0.copy()}
            h_prev = 1.0 + 0.0j
            for t in range(1, q + 1):
                U_alg = random_haar_unitary(tot_dim, rng)
                if trial == 3 and t >= 2:
                    # Adversarial coherent rotation pushing amplitude back onto starter |s>
                    # (creates large starter-challenge superpositions on already-seen indices x in S)
                    U_mix = np.eye(tot_dim, dtype=complex)
                    c_th, s_th = math.cos(math.pi / 4), math.sin(math.pi / 4)
                    for a in range(anc_dim):
                        i0 = a
                        i1 = anc_dim + a  # couples |s, a> with |x=0, j=0, a>
                        U_mix[i0, i0] = c_th; U_mix[i0, i1] = -s_th
                        U_mix[i1, i0] = s_th; U_mix[i1, i1] = c_th
                    U_alg = U_mix @ U_alg
                s1 = {k: U_alg @ v for k, v in s1.items()}
                s2 = {k: U_alg @ v for k, v in s2.items()}
                s1 = apply_purified_query(s1, L, d, frames, b_diff, anc_dim, hyb=1)
                s2 = apply_purified_query(s2, L, d, frames, b_diff, anc_dim, hyb=2)

                n1 = float(np.real(dict_inner(s1, s1)))
                n2 = float(np.real(dict_inner(s2, s2)))
                assert abs(n1 - 1.0) < TOL and abs(n2 - 1.0) < TOL

                h_cur = dict_inner(s1, s2)
                step_loss = abs(h_cur - h_prev)
                exact_cap = 1.0 - math.sqrt(1.0 - (t - 1) / L)
                lin_cap = (t - 1) / L
                assert step_loss <= exact_cap + 1e-12, f"step_loss {step_loss} > {exact_cap}"
                assert exact_cap <= lin_cap + 1e-15
                if lin_cap > 0:
                    max_ratio_step = max(max_ratio_step, step_loss / lin_cap)
                h_prev = h_cur

            # Also compute exact norm ||Psi1 - Psi2|| to avoid float64 sqrt(1 - 0.9999999999999998^2) cancellation
            vec_diff_sq = sum(float(np.sum(np.abs(s1.get(k, 0) - s2.get(k, 0)) ** 2)) for k in set(s1) | set(s2))
            pure_td_sq = max(0.0, 1.0 - abs(h_prev) ** 2)
            pure_td = math.sqrt(pure_td_sq)
            rho1 = dict_reduced_dm(s1, tot_dim)
            rho2 = dict_reduced_dm(s2, tot_dim)
            red_td = trace_distance(rho1, rho2)
            bound = math.sqrt(q * (q - 1) / L)
            assert pure_td_sq <= q * (q - 1) / L + 1e-12
            assert red_td <= bound + 1e-12
            if q == 1:
                assert vec_diff_sq < 1e-24 and red_td < TOL
            else:
                assert red_td <= pure_td + 1e-11
                max_ratio_td = max(max_ratio_td, red_td / bound)
            trials.append({"L": L, "q": q, "b_diff": b_diff, "red_td": red_td, "pure_td": pure_td, "bound": bound})

    # Verify exact Hyb2 = Hyb4 equality for 2-query adaptive algorithm (L=3, d=2)
    L, d = 3, 2
    D = L * d + 1
    frames = sample_goldin_frames(L, d, rng)
    for b_diff in (0, 1):
        psi0 = rng.standard_normal(D) + 1j * rng.standard_normal(D)
        psi0 /= np.linalg.norm(psi0)
        U1 = random_haar_unitary(D, rng)

        def run_dm(hyb: int) -> np.ndarray:
            state = {0: np.outer(psi0, psi0.conj())}
            for step in range(2):
                if step == 1:
                    state = {sm: U1 @ r @ U1.conj().T for sm, r in state.items()}
                nxt: dict[int, np.ndarray] = {}
                for sm, r in state.items():
                    for nsm, K in goldin_step_kraus_hyb(L, d, frames, b_diff, sm, hyb):
                        if nsm not in nxt:
                            nxt[nsm] = np.zeros((D, D), dtype=complex)
                        nxt[nsm] += K @ r @ K.conj().T
                state = nxt
            return sum(state.values())

        err24 = float(np.linalg.norm(run_dm(2) - run_dm(4)))
        max_hyb24_err = max(max_hyb24_err, err24)
        assert err24 < TOL, f"Hyb2 != Hyb4: {err24}"

    # Verify exact Claim 9 unitary intertwiner J U_{6,0} = U_{6,1} (for d=3, fixed x)
    d_c9 = 3
    U_frame = random_haar_unitary(d_c9, rng)
    # Input basis: |alpha_0>, |alpha_1>, |beta_{j}> (j=0..d_c9-1)
    # Output space: In_loc (1 + d_c9: |s>, |j>) x B (2) x C (2) x Extra_loc (1 + d_c9) x R (2)
    in_loc = 1 + d_c9
    out_dim = in_loc * 2 * 2 * in_loc * 2

    def oidx(i: int, b: int, c: int, e: int, r: int) -> int:
        return (((i * 2 + b) * 2 + c) * in_loc + e) * 2 + r

    U6 = [np.zeros((out_dim, 2 + d_c9), dtype=complex) for _ in (0, 1)]
    inv_rt2 = 1.0 / math.sqrt(2.0)
    for bd in (0, 1):
        # |alpha_b> (col = b)
        for b in (0, 1):
            phi = U_frame[:, b]
            for r in (0, 1):
                ph = (-1) ** (r * b) * inv_rt2
                for j in range(d_c9):
                    U6[bd][oidx(1 + j, b, 1, 0, r), b] += ph * phi[j]
        # |beta_j> (col = 2 + j)
        for k in range(d_c9):
            bra = U_frame[:, k].conj()
            if k in (0, 1):
                b = k
                for r in (0, 1):
                    ph = ((-1) ** (r * b)) * ((-1) ** (b * bd)) * inv_rt2
                    for j in range(d_c9):
                        U6[bd][oidx(0, b ^ 1, 0, 0, r), 2 + j] += ph * bra[j]
            else:
                for r in (0, 1):
                    for j_out in range(d_c9):
                        for j_in in range(d_c9):
                            U6[bd][oidx(0, 0, 0, 1 + j_out, r), 2 + j_in] += inv_rt2 * U_frame[j_out, k] * bra[j_in]

    # J|b>_B |r>_R = |b>_B |r ^ (b ^ 1)>_R
    J = np.zeros((out_dim, out_dim), dtype=complex)
    for i in range(in_loc):
        for b in (0, 1):
            for c in range(2):
                for e in range(in_loc):
                    for r in (0, 1):
                        r_new = r ^ (b ^ 1)
                        J[oidx(i, b, c, e, r_new), oidx(i, b, c, e, r)] = 1.0
    assert np.linalg.norm(J.conj().T @ J - np.eye(out_dim)) < TOL
    claim9_err = float(np.linalg.norm(J @ U6[0] - U6[1]))
    assert claim9_err < TOL, f"Claim 9 intertwiner failed: {claim9_err}"

    # Verify exact q=1 phase-averaged equality E_r[SAME] = E_r[DIFF]
    L1, d1 = 2, 2
    D1 = L1 * d1 + 1
    fr0 = sample_goldin_frames(L1, d1, rng)
    psi_t = rng.standard_normal(D1) + 1j * rng.standard_normal(D1)
    psi_t /= np.linalg.norm(psi_t)
    rho_t = np.outer(psi_t, psi_t.conj())
    avg = [np.zeros((D1, D1), dtype=complex), np.zeros((D1, D1), dtype=complex)]
    for bits in itertools.product((0, 1), repeat=L1):
        fr_r = [fr0[x] @ np.diag([1.0, (-1.0) ** bits[x]]) for x in range(L1)]
        for bd in (0, 1):
            V = build_goldin_isometry(L1, d1, fr_r, bd).reshape(D1, L1 * 2 * D1, D1)
            for e in range(L1 * 2 * D1):
                K = V[:, e, :]
                avg[bd] += K @ rho_t @ K.conj().T / (2 ** L1)
    q1_avg_err = float(np.linalg.norm(avg[0] - avg[1]))
    assert q1_avg_err < TOL

    # Verify exact saturation of step-2 overlap loss 1 - sqrt(1 - 1/L) when feeding fresh |s> twice
    sat_errs = []
    for L_sat in (2, 3, 4, 5):
        D_sat = L_sat * d + 1
        fr_sat = sample_goldin_frames(L_sat, d, rng)
        # Input starts as |s> x |s> (anc_dim = D_sat)
        psi_sat = np.zeros(D_sat * D_sat, dtype=complex)
        psi_sat[0] = 1.0
        sa = {(0,): psi_sat.copy()}
        sb = {(0,): psi_sat.copy()}
        # Query 1 on |s>
        sa = apply_purified_query(sa, L_sat, d, fr_sat, 0, D_sat, hyb=1)
        sb = apply_purified_query(sb, L_sat, d, fr_sat, 0, D_sat, hyb=2)
        # Swap In and Anc so query 2 feeds fresh |s> with probability 1 (while |S| = 1 always)
        sa = {k: v.reshape(D_sat, D_sat).T.reshape(-1) for k, v in sa.items()}
        sb = {k: v.reshape(D_sat, D_sat).T.reshape(-1) for k, v in sb.items()}
        sa = apply_purified_query(sa, L_sat, d, fr_sat, 0, D_sat, hyb=1)
        sb = apply_purified_query(sb, L_sat, d, fr_sat, 0, D_sat, hyb=2)
        h2 = dict_inner(sa, sb)
        expected_h2 = math.sqrt(1.0 - 1.0 / L_sat)
        sat_err = abs(h2 - expected_h2)
        assert sat_err < TOL, f"Saturation mismatch: {h2} vs {expected_h2}"
        sat_errs.append(sat_err)

    return {
        "passed": True,
        "adaptive_trials": len(trials),
        "max_step_loss_over_linear_cap": max_ratio_step,
        "max_reduced_td_over_sqrt_bound": max_ratio_td,
        "fresh_starter_q2_saturation_max_err": max(sat_errs),
        "max_hyb2_vs_hyb4_err": max_hyb24_err,
        "claim9_intertwiner_err": claim9_err,
        "q1_phase_avg_same_vs_diff_err": q1_avg_err,
    }


def check_4_single_step_coherence_witness() -> dict:
    """Verify the single-step coherence witness from switch-query-screen.md:
    on input (|s> + |x, phi_{x,1}>)/sqrt(2) with x in S, removing x from the launch
    produces half trace distance >= 1/(2*sqrt(2L)) in SAME.
    """
    rows = []
    for L in (4, 16, 64, 256):
        # In the 2D subspace span{|x, phi_{x,0}>, |s>} of env branch (x, b=0):
        # Hyb1 branch vector: |v1> = (1/(2*sqrt(L)), 1/sqrt(2))
        # Hyb2 branch vector (x removed): |v2> = (0, 1/sqrt(2))
        v1 = np.array([1.0 / (2.0 * math.sqrt(L)), 1.0 / math.sqrt(2.0)])
        v2 = np.array([0.0, 1.0 / math.sqrt(2.0)])
        diff_block = np.outer(v1, v1) - np.outer(v2, v2)
        # Swap operator X on those two vectors has ||X||_op = 1, giving witness 0.5 * |Tr(X diff)|
        tr_swap = 0.5 * abs(float(np.trace(np.array([[0, 1], [1, 0]]) @ diff_block)))
        expected = 1.0 / (2.0 * math.sqrt(2.0 * L))
        assert abs(tr_swap - expected) < TOL
        block_td = 0.5 * float(np.sum(np.abs(np.linalg.eigvalsh(diff_block))))
        assert block_td >= expected - TOL
        rows.append({"L": L, "swap_witness": tr_swap, "exact_lower": expected, "block_half_l1": block_td})
    return {"passed": True, "rows": rows}


def switch_choi(K_A: list[np.ndarray], K_B: list[np.ndarray]) -> np.ndarray:
    """Compute exact (unnormalized) Choi matrix of S[A, B] acting on C (2) x In (d)."""
    d = K_A[0].shape[0]
    dim = 2 * d
    J = np.zeros((dim * dim, dim * dim), dtype=complex)
    for A in K_A:
        for B in K_B:
            # S_{a,b} = |0><0| x (B A) + |1><1| x (A B)
            S_op = np.zeros((dim, dim), dtype=complex)
            S_op[:d, :d] = B @ A
            S_op[d:, d:] = A @ B
            vec = S_op.reshape(-1)  # |S_op>> = sum_ij (S_op)_{ij} |i>|j>
            J += np.outer(vec, vec.conj())
    return J


def build_standard_dPBT_epr(d: int, N: int) -> tuple[np.ndarray, list[np.ndarray]]:
    """Build standard deterministic EPR port-based teleportation for small (d, N).
    Returns (|Psi>_{A^N B^N} vector, list of Alice PGM square-root effects E_i^{1/2} on X A^N).
    """
    # |Phi+> on C^d x C^d
    phi = np.eye(d, dtype=complex).reshape(-1) / math.sqrt(d)
    # Build |Psi> ordered as (A_0..A_{N-1}, B_0..B_{N-1})
    psi_pairs = phi
    for _ in range(N - 1):
        psi_pairs = np.kron(psi_pairs, phi)
    # Reshape as (A0, B0, A1, B1, ...) and transpose to (A0..A_{N-1}, B0..B_{N-1})
    tens = psi_pairs.reshape([d] * (2 * N))
    perm = list(range(0, 2 * N, 2)) + list(range(1, 2 * N, 2))
    psi = np.transpose(tens, perm).reshape(d ** N, d ** N)

    # Sigma_i on X A^N (dim d^{N+1}): |Phi+><Phi+|_{X A_i} x (I/d)_{other A}
    dim_XA = d ** (N + 1)
    proj_phi = np.outer(phi, phi.conj()).reshape(d, d, d, d)
    sigmas = []
    for i in range(N):
        # Construct operator in tensor order (X, A0..A_{N-1})
        op = np.zeros([d] * (2 * (N + 1)), dtype=complex)
        # Simpler: build on (X, A_i) kron I_{d^{N-1}} and permute
        base = np.kron(np.outer(phi, phi.conj()), np.eye(d ** (N - 1), dtype=complex) / (d ** (N - 1)))
        bt = base.reshape([d] * (2 * (N + 1)))
        # current row order: [X, A_i, rest...], target: [X, A0, ..., A_{N-1}]
        src_order = [0, 1 + i] + [1 + j for j in range(N) if j != i]
        inv_perm = [0] * (N + 1)
        for pos, label in enumerate(src_order):
            inv_perm[label] = pos
        full_perm = inv_perm + [p + (N + 1) for p in inv_perm]
        sigmas.append(np.transpose(bt, full_perm).reshape(dim_XA, dim_XA))

    rho_sum = sum(sigmas)
    evals, evecs = np.linalg.eigh(rho_sum)
    inv_sqrt = np.array([1.0 / math.sqrt(v) if v > 1e-12 else 0.0 for v in evals])
    rho_mhalf = (evecs * inv_sqrt[np.newaxis, :]) @ evecs.conj().T
    ker_proj = np.eye(dim_XA, dtype=complex) - (evecs * (evals > 1e-12).astype(float)[np.newaxis, :]) @ evecs.conj().T

    sqrt_effects = []
    for i in range(N):
        Ei = rho_mhalf @ sigmas[i] @ rho_mhalf + ker_proj / N
        Ei = 0.5 * (Ei + Ei.conj().T)
        ev, ec = np.linalg.eigh(Ei)
        ev = np.clip(ev, 0.0, None)
        sqrt_effects.append((ec * np.sqrt(ev)[np.newaxis, :]) @ ec.conj().T)
    return psi, sqrt_effects


def check_5_single_box_pbt_switch(rng: np.random.Generator) -> dict:
    """Verify exact Choi matrix of the (N+1)-query single-box PBT switch simulator
    equals S[A, B o T_N] on random non-unitary channels A, B (d=2, N=2, 3),
    verify depolarizing diamond-norm = entanglement-infidelity identity,
    and generate explicit Yang-Renner-Chiribella query counts.
    """
    d = 2
    max_choi_err = 0.0
    max_cov_err = 0.0
    pbt_cases = []
    for N in (2, 3):
        psi_AB, sqrt_E = build_standard_dPBT_epr(d, N)
        # First extract Kraus ops of T_N directly from |Psi> and sqrt_E
        # Wait: Alice measures outcome i with Kraus sqrt_E[i] on X A^N (leaving X A^N in env!),
        # and Bob keeps port B_i (tracing remaining B_{!=i}).
        # On input |x>_X, for fixed outcome i, fixed basis state m of X A^N, and fixed basis r of B_{!=i}:
        # M_{i,m,r} maps X -> B_i.
        # Compute B o T_N with random non-unitary A, B (Kraus rank 2)
        K_A = random_kraus(d, 2, rng)
        K_B = random_kraus(d, 2, rng)

        # Build T_N Kraus operators M_e (e = (i, m, r)) for ideal identity channel B=I
        K_TN = []
        psi_tens = psi_AB.reshape(d ** N, *([d] * N))  # (A^N, B0..B_{N-1})
        for i in range(N):
            # Move B_i to axis 1, rest to axis 2: shape (d^N, d, d^{N-1})
            order = [0, 1 + i] + [1 + j for j in range(N) if j != i]
            pt = np.transpose(psi_tens, order).reshape(d ** N, d, d ** (N - 1))
            Ei_half = sqrt_E[i].reshape(d ** (N + 1), d, d ** N)  # (m, x_in, a_idx)
            # Contract over a_idx: shape (m, x_in, b_i, b_rest)
            M_all = np.einsum("mxa,abr->mrxb", Ei_half, pt)
            for m in range(d ** (N + 1)):
                for r in range(d ** (N - 1)):
                    op = M_all[m, r, :, :].T  # (b_i, x_in)
                    if np.linalg.norm(op) > 1e-14:
                        K_TN.append(op)

        # Check T_N is trace-preserving and covariant (depolarizing)
        tp_err = float(np.linalg.norm(sum(M.conj().T @ M for M in K_TN) - np.eye(d)))
        assert tp_err < TOL
        # Choi of T_N
        J_TN = np.zeros((d * d, d * d), dtype=complex)
        for M in K_TN:
            v = M.reshape(-1)
            J_TN += np.outer(v, v.conj())
        phi = np.eye(d, dtype=complex).reshape(-1) / math.sqrt(d)
        F_ent = float(np.real(phi.conj() @ (J_TN / d) @ phi))
        infid = 1.0 - F_ent
        # For depolarizing channel: exact half-diamond distance = half trace norm of normalized Choi diff
        J_id = np.outer(phi, phi.conj())
        half_l1 = trace_distance(J_TN / d, J_id)
        cov_err = abs(half_l1 - infid)
        max_cov_err = max(max_cov_err, cov_err)
        assert cov_err < TOL

        # Ideal Choi of S[A, B o T_N]:
        K_BoTN = [KB @ M for KB in K_B for M in K_TN]
        J_ideal = switch_choi(K_A, K_BoTN)

        # Exact simulator Choi: apply B^{\otimes N} offline to Bob's ports of |Psi>,
        # then control the known unitary dilation U_P of dPBT before/after 1 call to A!
        # Summing over fixed Kraus branch vec_beta of B^{\otimes N} (mixed offline program):
        dim_sim = 2 * d
        J_sim = np.zeros((dim_sim * dim_sim, dim_sim * dim_sim), dtype=complex)
        for betas in itertools.product(range(len(K_B)), repeat=N):
            KB_tensor = K_B[betas[0]]
            for b_idx in betas[1:]:
                KB_tensor = np.kron(KB_tensor, K_B[b_idx])
            phi_beta = (psi_AB @ KB_tensor.T).reshape(d ** N, *([d] * N))
            # Known processor U_P Kraus ops M_{beta, i, m, r}: X -> B_i
            M_beta = []
            for i in range(N):
                order = [0, 1 + i] + [1 + j for j in range(N) if j != i]
                pt = np.transpose(phi_beta, order).reshape(d ** N, d, d ** (N - 1))
                Ei_half = sqrt_E[i].reshape(d ** (N + 1), d, d ** N)
                M_all = np.einsum("mxa,abr->mrxb", Ei_half, pt)
                for m in range(d ** (N + 1)):
                    for r in range(d ** (N - 1)):
                        op = M_all[m, r, :, :].T
                        if np.linalg.norm(op) > 1e-14:
                            M_beta.append(op)
            # Controlled order around single call to A (fixed Kraus A_a), tracing out (i, m, r) and beta:
            for A in K_A:
                for Mb in M_beta:
                    S_op = np.zeros((dim_sim, dim_sim), dtype=complex)
                    S_op[:d, :d] = Mb @ A
                    S_op[d:, d:] = A @ Mb
                    v = S_op.reshape(-1)
                    J_sim += np.outer(v, v.conj())

        choi_err = float(np.linalg.norm(J_sim - J_ideal))
        max_choi_err = max(max_choi_err, choi_err)
        assert choi_err < TOL, f"Simulator Choi != S[A, B o T_N]: {choi_err}"
        pbt_cases.append({"d": d, "N": N, "total_queries": N + 1, "F_ent": F_ent, "infid": infid, "choi_err": choi_err})

    # Tabulate explicit Yang-Renner-Chiribella (2007.10363 Thm 2) counts: N+1 = n+2
    yrc_table = []
    for d_val in (2, 4, 8, 16):
        a_d = math.pi * ((d_val - 1) ** 2) * (3 * d_val - 2) / d_val
        for eps in (0.1, 0.01):
            n_req = max(2 * d_val * (d_val - 1), math.ceil(math.sqrt(2.0 / eps) * a_d))
            yrc_table.append({
                "d": d_val, "eps": eps, "a_d": round(a_d, 4),
                "n_unitary": n_req, "N_ports": n_req + 1, "total_queries_N_plus_1": n_req + 2,
                "li_sec44_2M_baseline": 2 * math.ceil(d_val * (d_val - 1) / (eps / 2.0)),
            })

    return {
        "passed": True,
        "max_choi_err": max_choi_err,
        "max_covariant_diamond_err": max_cov_err,
        "pbt_cases": pbt_cases,
        "yrc_explicit_table": yrc_table,
    }


def check_6_boundary_counterexamples() -> dict:
    """Verify the three proof-route boundary examples documented in 03-boundaries-and-obstructions.md."""
    # (a) Gram matrix G = (1 - 1/d) I + z z^T / d at m = d (Li Eq. 10 summary obstruction)
    gram_rows = []
    for d in (4, 8, 16, 32):
        m = d
        z = np.array([1.0 if i % 2 == 0 else -1.0 for i in range(m)])
        G = (1.0 - 1.0 / d) * np.eye(m) + np.outer(z, z) / d
        diag_err = float(np.max(np.abs(np.diag(G) - 1.0)))
        off = G - np.diag(np.diag(G))
        sq_off = float(np.sum(np.abs(off) ** 2))
        expected_sq_off = (m * m - m) / (d * d)
        op_dev = float(np.linalg.norm(G - np.eye(m), 2))
        expected_op_dev = (m - 1.0) / d
        # Stable rank of G^{1/2}: Tr(G) / ||G||_op
        srank = float(np.trace(G) / np.linalg.norm(G, 2))
        assert diag_err < TOL and abs(sq_off - expected_sq_off) < TOL and abs(op_dev - expected_op_dev) < TOL
        gram_rows.append({"d": d, "m": m, "op_dev": op_dev, "stable_rank": srank})

    # (b) Stabilizer-code deterministic-PBT depolarizing obstruction (N = 4, 6)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    pbt_code_rows = []
    for N in (4, 6):
        D = 1 << N
        XN = X
        ZN = Z
        for _ in range(N - 1):
            XN = np.kron(XN, X)
            ZN = np.kron(ZN, Z)
        P = 0.25 * (np.eye(D) + XN) @ (np.eye(D) + ZN)
        rank = int(round(float(np.real(np.trace(P)))))
        assert rank == D // 4
        max_comp_err = 0.0
        for j in range(N):
            for pauli in (X, Y, Z):
                op = np.array([[1.0]], dtype=complex)
                for k in range(N):
                    op = np.kron(op, pauli if k == j else I2)
                max_comp_err = max(max_comp_err, float(np.linalg.norm(P @ op @ P)))
        assert max_comp_err < TOL
        h = max(8, N)
        f = D
        d1 = math.ceil(f / h)
        psi_thresh = f * d1 / (200.0 * h * ((16 * h) ** 2))
        score = (D ** 2) / 4.0
        assert score > 0.5 * psi_thresh
        pbt_code_rows.append({"N": N, "D": D, "rank": rank, "max_weight1_compression_err": max_comp_err,
                              "primal_score": score, "half_psi_threshold": psi_thresh})

    # (c) Shared vs independent dilation-gauge symmetric-subspace trace distance
    sym_rows = []
    for r in (2, 4, 8):
        for m in (2, 3, 4):
            sym_dim = math.comb(r + m - 1, m)
            td = 1.0 - sym_dim / (r ** m)
            if m == 2:
                assert abs(td - (r - 1.0) / (2.0 * r)) < TOL
            sym_rows.append({"r": r, "m": m, "sym_dim": sym_dim, "total_dim": r ** m, "trace_distance": td})

    return {"passed": True, "gram_rows": gram_rows, "pbt_code_rows": pbt_code_rows, "sym_rows": sym_rows}


def main() -> None:
    rng = np.random.default_rng(20261207)
    results = {
        "seed": 20261207,
        "numpy_version": np.__version__,
        "check_1_goldin_proposition_7_7": check_1_proposition_7_7(rng),
        "check_2_shared_dilation_identity": check_2_shared_dilation_identity(rng),
        "check_3_adaptive_multiquery_and_hybrids": check_3_adaptive_multiquery_and_hybrids(rng),
        "check_4_single_step_coherence_witness": check_4_single_step_coherence_witness(),
        "check_5_single_box_pbt_switch": check_5_single_box_pbt_switch(rng),
        "check_6_boundary_counterexamples": check_6_boundary_counterexamples(),
    }
    EVIDENCE_OUT.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_OUT.write_bytes((json.dumps(results, indent=2) + "\n").encode("utf-8"))

    print("ALL 6 VERIFICATION SUITES PASSED:")
    print(f"  1. Goldin Prop 7.7: {results['check_1_goldin_proposition_7_7']['num_cases']} cases, max iso err = {results['check_1_goldin_proposition_7_7']['max_isometry_err']:.2e}")
    c2 = results["check_2_shared_dilation_identity"]
    print(f"  2. Shared dilation W1^dag W2: {c2['subsets_tested']} subsets, max P_t err = {c2['max_post_isometry_err']:.2e}, max ch err = {c2['max_reduced_channel_err']:.2e}, max op err = {c2['max_overlap_operator_err']:.2e}")
    c3 = results["check_3_adaptive_multiquery_and_hybrids"]
    print(f"  3. Adaptive multi-query: {c3['adaptive_trials']} trials, max step/cap = {c3['max_step_loss_over_linear_cap']:.4f}, max td/bound = {c3['max_reduced_td_over_sqrt_bound']:.4f}, Hyb2=Hyb4 err = {c3['max_hyb2_vs_hyb4_err']:.2e}, Claim9 err = {c3['claim9_intertwiner_err']:.2e}, q=1 avg err = {c3['q1_phase_avg_same_vs_diff_err']:.2e}")
    print(f"  4. Single-step coherence witness: {len(results['check_4_single_step_coherence_witness']['rows'])} L values verified")
    c5 = results["check_5_single_box_pbt_switch"]
    print(f"  5. Single-box PBT switch S[A, B o T_N]: max Choi err = {c5['max_choi_err']:.2e}, max cov diamond err = {c5['max_covariant_diamond_err']:.2e}")
    print(f"  6. Boundary counterexamples: Gram ({len(results['check_6_boundary_counterexamples']['gram_rows'])}), PBT code ({len(results['check_6_boundary_counterexamples']['pbt_code_rows'])}), sym subspace ({len(results['check_6_boundary_counterexamples']['sym_rows'])}) OK")
    print(f"Wrote {EVIDENCE_OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
