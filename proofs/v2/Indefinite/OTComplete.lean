import Indefinite.OTCollision
import Indefinite.OTCount
import Indefinite.OTParams

/-!
# Proposition 13 blueprint: completeness of one run

If both boxes are `(1-p) id + p Δ_W` (equivalently the averaged channel is), then one run accepts
with probability at least `59λ/64`.

The list states `w_j = ⊗_e |w_{j_e}⟩⟨w_{j_e}|` (`otWProj`) are eigenvectors of every call:
`otListCross N c c' w_j = (1 - p + p [j_c = j_{c'}]) w_j`, and `Σ_j w_j = 1`.  Hence the address
state is `d^{-r} Σ_j ρ_j^{⊗t}` (`otAddrState_dephasing`), each `ρ_j^{⊗t}` is handled by
`otCollision_term`, and the birthday bound `otCount_bound` averages over `j`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT ICO.SwitchObservable

namespace Indefinite
namespace OrdTest

noncomputable section

/-- The basis state `⊗_e |w_{j_e}⟩⟨w_{j_e}|` of the list register in the basis of `W`. -/
def otWProj {d r : ℕ} (W : Matrix (Fin d) (Fin d) ℂ) (j : Fin r → Fin d) : OTListM d r :=
  fun m m' => ∏ e, basisProjection W (j e) (m e) (m' e)

variable {d r : ℕ}

/-! ### Private helpers -/

/-- The entries of one call, unfolded. -/
private lemma otc_listCross_apply (N : MatrixMap (Fin d) (Fin d)) (c c' : Fin r)
    (Y : OTListM d r) (m m' : Fin r → Fin d) :
    otListCross N c c' Y m m' = ∑ y, ∑ y', N (Matrix.single y y' 1) (m c) (m' c') *
      Y (Function.update m c y) (Function.update m' c' y') := rfl

/-- `(A |a⟩⟨b| B)_{xy} = A_{xa} B_{by}`. -/
private lemma otc_mul_single_mul_apply (A B : Matrix (Fin d) (Fin d) ℂ) (a b x y : Fin d) :
    (A * Matrix.single a b (1 : ℂ) * B) x y = A x a * B b y := by
  have h1 : ∀ k, (A * Matrix.single a b (1 : ℂ)) x k = if b = k then A x a else 0 := by
    intro k
    by_cases hk : b = k
    · subst hk
      rw [Matrix.mul_single_apply_same, mul_one, if_pos rfl]
    · rw [if_neg hk]
      exact Matrix.mul_single_apply_of_ne (1 : ℂ) a b x k (Ne.symm hk) A
  rw [Matrix.mul_apply]
  simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- `Δ_U(|y⟩⟨y'|)_{ab} = Σ_i U_{ai} conj(U_{yi}) U_{y'i} conj(U_{bi})`. -/
private lemma otc_deph_single_apply (U : Matrix (Fin d) (Fin d) ℂ) (y y' a b : Fin d) :
    dephasing U (Matrix.single y y' 1) a b =
      ∑ i, U a i * star (U y i) * (U y' i * star (U b i)) := by
  have h : dephasing U (Matrix.single y y' 1) =
      ∑ i, basisProjection U i * Matrix.single y y' 1 * basisProjection U i := by
    change ∑ i, basisProjection U i * Matrix.single y y' 1 * (basisProjection U i)ᴴ = _
    simp only [basisProjection_hermitian]
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [otc_mul_single_mul_apply, ICO.LudersPromise.basisProjection_rankOne,
    rankOneMatrix_apply]

/-- `w_k = |ψ_k⟩⟨ψ_k|` with the product vector `ψ_k(m) = Π_e U_{m_e k_e}`. -/
private lemma otc_wProj_apply (U : Matrix (Fin d) (Fin d) ℂ) (k m m' : Fin r → Fin d) :
    otWProj U k m m' = (∏ e, U (m e) (k e)) * star (∏ e, U (m' e) (k e)) := by
  simp only [otWProj, ICO.LudersPromise.basisProjection_rankOne, rankOneMatrix_apply, star_prod,
    Finset.prod_mul_distrib]

/-- Split off the factor of the entry `c`. -/
private lemma otc_prod_split (U : Matrix (Fin d) (Fin d) ℂ) (k m : Fin r → Fin d) (c : Fin r) :
    ∏ e, U (m e) (k e) = U (m c) (k c) * ∏ e ∈ Finset.univ.erase c, U (m e) (k e) :=
  (Finset.mul_prod_erase Finset.univ (fun e => U (m e) (k e)) (Finset.mem_univ c)).symm

/-- The product vector at a list with the entry `c` replaced by `y`. -/
private lemma otc_prod_update (U : Matrix (Fin d) (Fin d) ℂ) (k m : Fin r → Fin d) (c : Fin r)
    (y : Fin d) :
    ∏ e, U (Function.update m c y e) (k e) =
      U y (k c) * ∏ e ∈ Finset.univ.erase c, U (m e) (k e) := by
  rw [otc_prod_split U k (Function.update m c y) c, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun e he => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]

/-- The columns of a matrix with `U† U = 1` are orthonormal. -/
private lemma otc_col_orth (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) (i l : Fin d) :
    ∑ y, star (U y i) * U y l = if i = l then (1 : ℂ) else 0 := by
  have h := congrFun (congrFun hU i) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa only [Matrix.conjTranspose_apply] using h

/-- Entrywise form of `otListCross_dephasing_wProj`. -/
private lemma otc_deph_wProj_entry (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1)
    (c c' : Fin r) (k m m' : Fin r → Fin d) :
    otListCross (dephasing U) c c' (otWProj U k) m m' =
      (if k c = k c' then (1 : ℂ) else 0) * otWProj U k m m' := by
  obtain ⟨R, hR⟩ : ∃ R, ∏ e ∈ Finset.univ.erase c, U (m e) (k e) = R := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', ∏ e ∈ Finset.univ.erase c', U (m' e) (k e) = R' := ⟨_, rfl⟩
  rw [otc_listCross_apply, otc_wProj_apply, otc_prod_split U k m c, otc_prod_split U k m' c',
    hR, hR']
  simp only [otc_deph_single_apply, otc_wProj_apply, otc_prod_update U k m c,
    otc_prod_update U k m' c', hR, hR']
  calc ∑ y, ∑ y', (∑ i, U (m c) i * star (U y i) * (U y' i * star (U (m' c') i))) *
        (U y (k c) * R * star (U y' (k c') * R'))
      = ∑ y, ∑ y', ∑ i, U (m c) i * star (U (m' c') i) * R * star R' *
          ((star (U y i) * U y (k c)) * (star (U y' (k c')) * U y' i)) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul']
        ring
    _ = ∑ y, ∑ i, ∑ y', U (m c) i * star (U (m' c') i) * R * star R' *
          ((star (U y i) * U y (k c)) * (star (U y' (k c')) * U y' i)) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ i, ∑ y, ∑ y', U (m c) i * star (U (m' c') i) * R * star R' *
          ((star (U y i) * U y (k c)) * (star (U y' (k c')) * U y' i)) := Finset.sum_comm
    _ = ∑ i, U (m c) i * star (U (m' c') i) * R * star R' *
          ((∑ y, star (U y i) * U y (k c)) * (∑ y', star (U y' (k c')) * U y' i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ i, U (m c) i * star (U (m' c') i) * R * star R' *
          ((if i = k c then (1 : ℂ) else 0) * (if k c' = i then (1 : ℂ) else 0)) := by
        simp only [otc_col_orth U hU]
    _ = (if k c = k c' then (1 : ℂ) else 0) *
          (U (m c) (k c) * R * star (U (m' c') (k c') * R')) := by
        rw [Finset.sum_eq_single (k c)]
        · by_cases h : k c = k c'
          · rw [if_pos (rfl : k c = k c), if_pos h.symm, if_pos h, ← h, star_mul']
            ring
          · rw [if_pos (rfl : k c = k c), if_neg (Ne.symm h), if_neg h]
            ring
        · intro i _ hi
          rw [if_neg hi]
          ring
        · intro h
          exact absurd (Finset.mem_univ _) h

/-- `(1-p) Y + p (b Y) = ((1-p) + p b) Y` for `b ∈ {0, 1}`. -/
private lemma otc_comb_smul (p : ℝ) (P : Prop) [Decidable P] (Y : OTListM d r) :
    (1 - p) • Y + p • ((if P then (1 : ℂ) else 0) • Y) =
      ((((1 - p) + p * (if P then 1 else 0) : ℝ)) : ℂ) • Y := by
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  split_ifs <;> push_cast <;> ring

/-- `Π_s` over `Fin t` as a list product along `List.finRange t`. -/
private lemma otc_chain_coeff (p : ℝ) (j : Fin r → Fin d) (t : ℕ) (α α' : Fin t → Fin r) :
    (((List.finRange t).map fun s => (α s, α' s)).map fun cc =>
        ((((1 - p) + p * (if j cc.1 = j cc.2 then 1 else 0) : ℝ)) : ℂ)).prod =
      ∏ s : Fin t, ((((1 - p) + p * (if j (α s) = j (α' s) then 1 else 0) : ℝ)) : ℂ) := by
  rewrite [Fin.prod_univ_def, List.map_map]
  rfl

/-- The states `w_j` resolve the identity and have unit trace. -/
theorem otWProj_sum_trace (W : Matrix.unitaryGroup (Fin d) ℂ) :
    ∑ j : Fin r → Fin d, otWProj (W : Matrix (Fin d) (Fin d) ℂ) j = 1 ∧
      ∀ j : Fin r → Fin d, trace (otWProj (W : Matrix (Fin d) (Fin d) ℂ) j) = 1 := by
  have hWW : (W : Matrix (Fin d) (Fin d) ℂ)ᴴ * (W : Matrix (Fin d) (Fin d) ℂ) = 1 := W.2.1
  have hWW' : (W : Matrix (Fin d) (Fin d) ℂ) * (W : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := W.2.2
  constructor
  · ext m m'
    have h := Fintype.prod_sum
      (fun (e : Fin r) (i : Fin d) => basisProjection (W : Matrix (Fin d) (Fin d) ℂ) i (m e) (m' e))
    have h1 : ∀ e, ∑ i, basisProjection (W : Matrix (Fin d) (Fin d) ℂ) i (m e) (m' e) =
        (1 : Matrix (Fin d) (Fin d) ℂ) (m e) (m' e) := by
      intro e
      have h2 := congrFun (congrFun (basisProjection_complete _ hWW') (m e)) (m' e)
      rwa [Matrix.sum_apply] at h2
    rw [Matrix.sum_apply]
    simp only [otWProj]
    rw [← h]
    simp only [h1]
    by_cases hm : m = m'
    · subst hm
      simp only [Matrix.one_apply_eq, Finset.prod_const_one]
    · obtain ⟨e, he⟩ := Function.ne_iff.mp hm
      rw [Matrix.one_apply_ne hm]
      exact Finset.prod_eq_zero (Finset.mem_univ e) (Matrix.one_apply_ne he)
  · intro j
    have htrP : ∀ i, trace (basisProjection (W : Matrix (Fin d) (Fin d) ℂ) i) = 1 := by
      intro i
      rw [basisProjection, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul,
        Matrix.trace_single_eq_same]
    have h := Fintype.prod_sum
      (fun (e : Fin r) (x : Fin d) => basisProjection (W : Matrix (Fin d) (Fin d) ℂ) (j e) x x)
    simp only [Matrix.trace, Matrix.diag_apply, otWProj]
    rw [← h]
    exact Finset.prod_eq_one fun e _ => htrP (j e)

/-- A call of `Δ_W` keeps `w_j` if `j_c = j_{c'}` and kills it otherwise. -/
theorem otListCross_dephasing_wProj (W : Matrix.unitaryGroup (Fin d) ℂ) (c c' : Fin r)
    (j : Fin r → Fin d) :
    otListCross (dephasing (W : Matrix (Fin d) (Fin d) ℂ)) c c'
        (otWProj (W : Matrix (Fin d) (Fin d) ℂ) j) =
      (if j c = j c' then (1 : ℂ) else 0) • otWProj (W : Matrix (Fin d) (Fin d) ℂ) j := by
  have hWW : (W : Matrix (Fin d) (Fin d) ℂ)ᴴ * (W : Matrix (Fin d) (Fin d) ℂ) = 1 := W.2.1
  ext m m'
  rw [Matrix.smul_apply, smul_eq_mul]
  exact otc_deph_wProj_entry (W : Matrix (Fin d) (Fin d) ℂ) hWW c c' j m m'

/-- Along a list of calls of `(1-p) id + p Δ_W`, `w_j` picks up the product of the factors
`1 - p + p [j_c = j_{c'}]`. -/
theorem otChainCross_wProj (p : ℝ) (W : Matrix.unitaryGroup (Fin d) ℂ)
    (l : List (Fin r × Fin r)) (j : Fin r → Fin d) :
    otChainCross ((1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ)) l
        (otWProj (W : Matrix (Fin d) (Fin d) ℂ) j) =
      (l.map fun cc => ((((1 - p) + p * (if j cc.1 = j cc.2 then 1 else 0) : ℝ)) : ℂ)).prod •
        otWProj (W : Matrix (Fin d) (Fin d) ℂ) j := by
  induction l with
  | nil =>
    simp only [otChainCross, List.map_nil, List.prod_nil, one_smul, Module.End.one_apply]
  | cons cc l ih =>
    have h1 : otListCross ((1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ))
        cc.1 cc.2 (otWProj (W : Matrix (Fin d) (Fin d) ℂ) j) =
        ((((1 - p) + p * (if j cc.1 = j cc.2 then 1 else 0) : ℝ)) : ℂ) •
          otWProj (W : Matrix (Fin d) (Fin d) ℂ) j := by
      rw [otListCross_comb, otListCross_dephasing_wProj, otc_comb_smul]
    have h2 : otChainCross ((1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ))
        (cc :: l) (otWProj (W : Matrix (Fin d) (Fin d) ℂ) j) =
        otChainCross ((1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ)) l
          (otListCross ((1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ))
            cc.1 cc.2 (otWProj (W : Matrix (Fin d) (Fin d) ℂ) j)) := rfl
    rw [h2, h1, map_smul, ih, smul_smul, List.map_cons, List.prod_cons]

/-- In the complete case the address state is the average of the product states
`ρ_j^{⊗t}` over the `d^r` lists. -/
theorem otAddrState_dephasing (hd : 0 < d) (hr : 0 < r) (p : ℝ)
    (W : Matrix.unitaryGroup (Fin d) ℂ) (t : ℕ) :
    otAddrState d r t ((1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ)) =
      ((d : ℂ) ^ r)⁻¹ • ∑ j : Fin r → Fin d, otPiPow t (otRhoJ r p j) := by
  -- the identity holds for all `d`, `r` (both sides are computed with `0⁻¹ = 0`)
  clear hd hr
  obtain ⟨hsum, htr⟩ := otWProj_sum_trace (r := r) W
  ext α α'
  have hL : otAddrState d r t
      ((1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ)) α α' =
      ((r : ℂ) ^ t * (d : ℂ) ^ r)⁻¹ * ∑ j : Fin r → Fin d, ∏ s : Fin t,
        ((((1 - p) + p * (if j (α s) = j (α' s) then 1 else 0) : ℝ)) : ℂ) := by
    simp only [otAddrState]
    congr 1
    rw [← hsum, map_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [otChainCross_wProj, Matrix.trace_smul, htr j, smul_eq_mul, mul_one, otc_chain_coeff]
  have hR : (((d : ℂ) ^ r)⁻¹ • ∑ j : Fin r → Fin d, otPiPow t (otRhoJ r p j)) α α' =
      ((d : ℂ) ^ r)⁻¹ * ∑ j : Fin r → Fin d, (∏ s : Fin t,
        ((((1 - p) + p * (if j (α s) = j (α' s) then 1 else 0) : ℝ)) : ℂ)) / (r : ℂ) ^ t := by
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [otPiPow, otRhoJ]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hL, hR, ← Finset.sum_div]
  ring

/-- One run accepts with probability at least `L/d - L(L-1)/(2d²) - L (1 - p/(2r))^t`. -/
theorem otAcc_lower (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : ℕ) (W : Matrix.unitaryGroup (Fin d) ℂ) :
    (r.choose 2 : ℝ) / d - (r.choose 2 : ℝ) * ((r.choose 2 : ℝ) - 1) / (2 * (d : ℝ) ^ 2) -
        (r.choose 2 : ℝ) * (1 - p / (2 * r)) ^ t ≤
      otAcc d r t ((1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ)) := by
  have hacc : otAcc d r t
      ((1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ)) =
      ((d : ℝ) ^ r)⁻¹ *
        ∑ j : Fin r → Fin d, (trace (otEffect r t * otPiPow t (otRhoJ r p j))).re := by
    unfold otAcc
    rw [otAddrState_dephasing hd hr p W t, Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul,
      Matrix.trace_sum, smul_eq_mul]
    have hc : ((d : ℂ) ^ r)⁻¹ = ((((d : ℝ) ^ r)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
  rw [hacc]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdr : (0 : ℝ) < (d : ℝ) ^ r := pow_pos hdR r
  have hcard : (Finset.univ : Finset (Fin r → Fin d)).card = d ^ r := by simp
  have h1 : ∑ j : Fin r → Fin d,
      (min (otColl j : ℝ) 1 - ((r.choose 2 : ℕ) : ℝ) * (1 - p / (2 * r)) ^ t) ≤
      ∑ j : Fin r → Fin d, (trace (otEffect r t * otPiPow t (otRhoJ r p j))).re :=
    Finset.sum_le_sum fun j _ => otCollision_term hr hp0 hp1 t j
  have h2 : ∑ j : Fin r → Fin d,
      (min (otColl j : ℝ) 1 - ((r.choose 2 : ℕ) : ℝ) * (1 - p / (2 * r)) ^ t) =
      ∑ j : Fin r → Fin d, min (otColl j : ℝ) 1 -
        (d : ℝ) ^ r * (((r.choose 2 : ℕ) : ℝ) * (1 - p / (2 * r)) ^ t) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hdr.le)
  have h5 : ((d : ℝ) ^ r)⁻¹ * ∑ j : Fin r → Fin d,
      (min (otColl j : ℝ) 1 - ((r.choose 2 : ℕ) : ℝ) * (1 - p / (2 * r)) ^ t) =
      ((d : ℝ) ^ r)⁻¹ * ∑ j : Fin r → Fin d, min (otColl j : ℝ) 1 -
        ((r.choose 2 : ℕ) : ℝ) * (1 - p / (2 * r)) ^ t := by
    rw [h2, mul_sub, inv_mul_cancel_left₀ hdr.ne']
  have h4 := otCount_bound hd hrd
  linarith

/-- Completeness of one run with the parameters of `OTParams`: acceptance `≥ 59λ/64`
(`L(L-1)/(2d²) ≤ λ/16` because `8(L-1) ≤ d`, and `L η ≤ λ/64`). -/
theorem otAcc_complete {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (W : Matrix.unitaryGroup (Fin d) ℂ) :
    59 * otLam d / 64 ≤
      otAcc d (otR d) (otT d p)
        ((1 - p) • LinearMap.id + p • dephasing (W : Matrix (Fin d) (Fin d) ℂ)) := by
  have hd0 : 0 < d := by omega
  have hr0 : 0 < otR d := lt_of_lt_of_le (by norm_num) (otR_two_le d)
  have h := otAcc_lower hd0 hr0 (otR_le hd) hp0.le hp1 (otT d p) W
  have hL8 := otL_le hd
  have hη := otEta_le hd hp0 hp1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hL0 : (0 : ℝ) ≤ ((otR d).choose 2 : ℝ) := Nat.cast_nonneg _
  have hx0 : (0 : ℝ) ≤ ((otR d).choose 2 : ℝ) / d := div_nonneg hL0 hdR.le
  have hA : ((otR d).choose 2 : ℝ) * (((otR d).choose 2 : ℝ) - 1) / (2 * (d : ℝ) ^ 2) =
      ((otR d).choose 2 : ℝ) / d * ((((otR d).choose 2 : ℝ) - 1) / (2 * d)) := by
    ring
  have hB : (((otR d).choose 2 : ℝ) - 1) / (2 * d) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hC : ((otR d).choose 2 : ℝ) * (1 - p / (2 * (otR d : ℝ))) ^ otT d p ≤
      ((otR d).choose 2 : ℝ) / d / 64 := by
    calc ((otR d).choose 2 : ℝ) * (1 - p / (2 * (otR d : ℝ))) ^ otT d p
        ≤ ((otR d).choose 2 : ℝ) * (1 / (64 * (d : ℝ))) := mul_le_mul_of_nonneg_left hη hL0
      _ = ((otR d).choose 2 : ℝ) / d / 64 := by ring
  have hD := mul_le_mul_of_nonneg_left hB hx0
  have hlam : otLam d = ((otR d).choose 2 : ℝ) / d := rfl
  rw [hlam]
  linarith

end

end OrdTest
end Indefinite
