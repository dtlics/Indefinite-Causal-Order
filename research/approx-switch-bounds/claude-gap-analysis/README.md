# Claude gap analysis: the d²/√ε gap (handoff)

Work from Dec 10–12, 2026 on closing
`Ω(max{δ^{3/2}d, min(ε^{-1}, d^{5/9}ε^{-1/2}, d^{23/18}ε^{-1/4})}) ≤ Q_ε(S_d) ≤ O(d²/√ε)`.
**The gap is not closed.** No bound on the branch has moved. The full write-up is `ANALYSIS.md`; every
claim there is tagged PROVED / NUMERICAL / CONJECTURE. Section numbers below refer to it.

## Results in one screen

### Proved
- At fixed d, `min MN = Θ_d(ε^{-1/2})`. The ε-gap is exactly a balancing question (M ≈ N). (§3)
- Bounded-Bernstein Markov lemma: `|p'(0)| ≤ 25 n η max(2, log(K/η))` instead of `2n²η`. (§4)
- The binding loss in the ε^{-1/4} proofs is the leakage Cauchy–Schwarz step, not Markov. (§5)
- Three-protocol PBT identity, giving a *quasi*-comb (weights +1, +1, −1) with error O(d²ε^{-1/4}).
  So no lower-bound method that uses only linearity and boundedness of the comb can beat d²ε^{-1/4}:
  an ε^{-1/2} lower bound must use comb positivity. (§10.3)
- Werner–Holevo switch instance `A = Ad_W∘Ψ`, `B = Ad_{W^T}∘Ψ`: the switch target is covariant, and
  the exact SDP reduces to a typed walled-Brauer algebra on two control objects. (§10.17a, §10.19h)
  Covariant reduction: `ε ≥ p₋/2 − h_q/d`, with `p₋/2 → 1/4`.
- Only alternating call orders matter: every order with q calls is a subsequence of (AB)^q, and an
  unused call leaves the coherence h unchanged, so `h_σ ≤ h_{(AB)^q}`. (§10.19n)
- One-sided Cauchy–Schwarz `h ≤ 2√v_P` is exact for one call. For AB it has the closed form
  `64 v_P = d³(d−1)(3d+4)/(d+1)⁵ → 3`, which is tight to about 0.65/d² against the exact h.
  The bound is trivial for B,A and for alternating orders. (§10.19n)

### Numerical (exact SDPs; reliable ranges in "Scripts")
- Exact witness values `h_q(d)`, table in §10.17b. Infinite-d extrapolation gives `R_q = 16 h_q(∞)²`:
  R₁ = 1, R_AB ≈ 3, R_AAB ≈ 4, R_ABA ≈ 3.8.
- **New (§10.19o): 4-call one-sided tests.** In the one-sided bound, an extra A call (a "port" before
  B) adds one unit, and an extra B adds none:
  - A,A,B,B vs A,A,B: ratio 1.18 (d=6), 1.15 (7), 1.13 (8). Extrapolates to 0.99. The same fit
    recovers 4/3 for A,A,B vs A,B.
  - A,A,A,B → about 5 = q+1.
  - Pairwise-additive "reversed pairs" would give 6 for A,A,B,B, and that is not what happens.
- **New: two-sided certified upper bounds** with testers that touch at most two calls (`dual4.py`,
  `SUPPORT=2`):
  - A,B: exact at d = 6, 7, 8.
  - A,A,B: equals the exact value within solver accuracy.
  - A,B,A: 0.3559 / 0.3714 / 0.3839 (d = 6/7/8) against the exact 0.3431 / 0.3610 at d = 6/7.
  - A,B,A,B: building the matrices works, but the solve runs out of memory at 16 GB.
- **New (Dec 13, §10.19q): exact two-sided A,B,B.** h = .304507 / .318737 / .330124 at d = 6/7/8, against
  A,B = .2922 / .3093 / .3227. The difference is ≈ 0.46/d² → 0, so a second B adds nothing at d = ∞
  (R_ABB = R_AB = 3), while a second A before B adds a full unit (R_AAB = 4). Output `outputs/q3_ABB.out`.

### Conjecture (the route to Ω(d²) at constant ε)
- **Conjecture 15.2:** `h_q ≤ C√(q+1)` (data suggest C ≈ 1/4), uniformly for q up to about d².
  Since `ε ≥ 1/4 − h_q/d − o(1)`, this gives `Q_ε ≥ c·d²` at every constant ε < 1/4, which matches
  dPBT in d.
  - The bound must hold uniformly in q. Fixed-q, d→∞ asymptotics are not enough.
  - `C(1 + q/d)` is already false.
- **Mechanism:** each call is entanglement-breaking, of the form "measure ω, prepare W|ω̄⟩". Coherence
  between the two orders needs the measurement records to match. In a definite-order comb that means
  a reversed wire, which costs port-teleportation / storage-and-retrieval probability ~ (#ports)/d².
  The scale (q+1)/d² is exactly Thm 3.6 of arXiv 2507.05736 (stair operators).
- **Unit formula (Dec 13, §10.19p–q), fits every exact and one-sided value so far:**
  `R(order) = 2 + max_k #{A before B_k} + max_j #{B before A_j}` (R = 1 with one call type).
  A 1, AB 3, AAB 4, ABB 3, BAA 3, ABA 4 (data 3.8–4.0), AAAB ≈ 5, AABB ≈ 4. Only one B can receive the
  input and only one A can deliver the output; earlier calls of the other type add like teleportation ports.
  It gives `R ≤ q+1` for every order, with equality exactly on (AB)^m (2 + m + (m−1)), i.e. Conjecture 15.3.
  Needed lemmas: (L1) receiver/deliverer can be taken classical (monogamy); (L2) port additivity
  ≤ n/(n+d²−1) for Werner–Holevo ports (the transposed analogue of PBT / Thm 3.6 of 2507.05736).
- **Exact certificate shape:** on each branch, noise plus loops `Φ(A_j i, B_k o) ⊗ Φ(P, B_k i)` on the
  reversed pairs. A loop costs 1/d and noise costs 1.

### Refuted or dead routes (do not retry)
- **Correlation testing against an independent pair.** The W-average kills the cross term. (§10.19a)
- **Reduction to clean W, W† queries.** With unitary queries, two queries simulate the switch
  exactly, so the bound must use entanglement breaking. Transposition-type reductions give only Ω(d).
  (§10.19c, §10.17e)
- **Fixed-projector or diagonal-block Cauchy–Schwarz.** Diagonal blocks are W-independent, and the
  ideal switch meets any bound that uses only them. (§10.18, §10.19g–h)
- **Restricted dual with control-block-diagonal slack.** Gives nothing new. (§10.19f)
- **`rgroup.py` single-comb routing test.** In the typed frame, the "reversed routing" is just the
  invariant pairing, so the test cannot detect monogamy. (§10.19o)
- **Parallel calls.** They add almost nothing beyond one call; adaptivity is essential. (§10.17c)
- **Time split by "first reversed wire" with one unit per call.** Gives R ≤ q, already false for A,B
  (R = 3). Replaced by the receiver/deliverer split above. (§10.19p)
- **A-side/B-side AM–GM split on alternating orders.** Both sides grow like m, so h ~ m. (§10.19p)

## Open next steps (most promising first)
1. **Prove (L1) and (L2) of §10.19p.** (L1) is the new obstacle specific to alternating orders: show a
   coherent superposition over which B receives the input (or which A delivers the output) does not help.
   A,B,B ≈ A,B exactly is the evidence. (L2) is item 2's operator inequality.
2. **Prove Conjecture 15.2 with a stair-operator / Thm-3.6-type operator inequality** for combs whose
   calls are `Ad_W∘Ψ` and `Ad_{W^T}∘Ψ`.
   - `Choi(A) = (I + |W⟩⟩⟨⟨W|^{T_in})/(d+1)`.
   - The witness is a degree-(q+1, q+1) Haar moment, the same degree as time reversal with q queries
     plus one check copy.
   - The two-sided AM–GM split `h ≤ 2√(V₀V₁)` needs testers on both branches. The data say B calls
     compete, so `V₀` should count A-ports only and `V₁` B-ports only.
   - Watch out: if both V₀ and V₁ grow like m for (AB)^m, the product split gives only h ~ m. The
     split must be unbalanced, or use something sharper than AM–GM.
3. **A,B,A,B two-sided.** Either the exact SDP (63,360 diagrams; a dense positivity map is out of
   reach, so it needs a Fourier-domain formulation) or `dual4.py SUPPORT=2` on a machine with more
   than 16 GB. This decides linear versus quadratic growth on alternating orders.
4. **The d→∞ limit of the typed walled-Brauer SDP for all q.** Diagrams become orthogonal at leading
   order. This would give R_q combinatorially. It is still not uniform in q.
5. **The ε-direction** (§6, §10.5): make the three-protocol quasi-comb physical (M ≈ N, error
   O(1/(MN)²)), or prove the Balancing Conjecture.

## Scripts (`scripts/`; Python 3, numpy, scipy, cvxpy with Clarabel/SCS)
All Werner–Holevo SDPs import `sw_sdp3.py` (typed walled-Brauer diagrams, irreps, comb constraints).
Use distinct call labels (`A1,A2,B1`). Positivity via irreps needs d at least the number of
same-group strands (d ≥ 6 for 3–4 calls).

| Script | What it computes | Reliable range |
|---|---|---|
| `sw_sdp2.py`, `sw_sdp3.py` (`DIAGOBJ=1`) | Exact max witness `h_q(d)` over covariant combs (primal) | q=2: d ≤ 16; q=3: d ≤ 7 (fails at d ≥ 8) |
| `dual_sdp.py` (`ANSATZ`, `SPARSE`, `PKL`) | Exact two-sided dual and certificates, q ≤ 3 | d ≤ 8 |
| `dual4.py` (`SUPPORT=k` or `ANS0`/`ANS1`) | Certified upper bound on h with restricted top testers; factored, so 4 calls build | 4 calls: building works, the solve needs > 16 GB |
| `cs2.py` | One-sided CS bound `h ≤ 2√v_P` (`LEADREL`, `CONTRIB`) | ≤ 3 calls |
| `cs4.py` | Same bound, factored X⊗Y (low memory) | 4 calls at d = 6–8; Clarabel fails at d ≥ 10 |
| `ans1.py`, `sdual.py` | Single-comb tester ansatz / exact single-comb dual | ≤ 3 calls |
| `rgroup.py` | Single-comb routing test | Not meaningful (see refuted) |
| `lp_bernstein_markov.py`, `lp_bivariate.py` | LP checks of the Markov lemma | as in §9 |
| `comb_sdp*.py`, `run_*.py`, `gen_corner.py`, `corner_scan.py`, … | Qubit/general comb SDPs of §10.1–10.12 | see §9 |

Example: `python3 scripts/cs4.py A1,A2,B1,B2 8` prints `vP` (multiply by 64 for "units").
`SUPPORT=2 python3 scripts/dual4.py A1,B1,A2 6` prints a certified bound `h <=`.
"optimal_inaccurate" results agree with exact ones to about 1e-4 where both exist.

`outputs/` holds the logs referenced in `ANALYSIS.md`. Files ending in an error are failed runs, kept as
evidence of where the solver breaks. `data/` holds saved combs/grids (`W_*.npy`, `Wgrid_*.npy`) used by
the §10.8–10.10 probes.
