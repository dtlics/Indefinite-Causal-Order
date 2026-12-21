import Indefinite.HMBasic

/-!
# Lemma 7 blueprint, Haar engine 1: commutant of the tensor powers (first half)

Appendix H (`sec:errproof`) uses the unitary integration formula of Collins and Śniady.  Its
proof rests on Schur–Weyl duality: an operator on `(ℂ^d)^{⊗N}` commuting with every `U^{⊗N}` is a
combination of permutation operators.  This file proves the reduction to the commutant of the
`S_N`-invariant operators:

* `commute_tpow_of_unitary`: commuting with all `U^{⊗N}` (`U` unitary) implies commuting with all
  `A^{⊗N}` (diagonal unitaries give all diagonal matrices by linear independence of the torus
  characters; the spectral theorem gives all Hermitian matrices; polarization gives the rest);
* `commute_of_perm_invariant`: the `S_N`-invariant operators are spanned by the `A^{⊗N}`
  (polarization identity), so such an `X` commutes with all of them.
-/

open Matrix QIT

namespace Indefinite.HM

noncomputable section

variable {d : ℕ}

/-- `A^{⊗N}` on `(ℂ^d)^{⊗N}`, whose basis is indexed by `Fin N → Fin d`. -/
def tpow (N : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  fun a b => ∏ s, A (a s) (b s)

/-- The permutation operator `P_σ`, `(P_σ v)(a) = v(a ∘ σ)`. -/
def permOp (N : ℕ) (σ : Equiv.Perm (Fin N)) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  fun a b => if b = a ∘ σ then 1 else 0

theorem permOp_mul (N : ℕ) (σ τ : Equiv.Perm (Fin N)) :
    permOp (d := d) N σ * permOp N τ = permOp N (σ * τ) := by
  ext a c
  rw [Matrix.mul_apply, Finset.sum_eq_single (a ∘ σ)]
  · rw [show permOp (d := d) N σ a (a ∘ σ) = 1 from if_pos rfl, one_mul]
    rfl
  · intro b _ hb
    rw [show permOp (d := d) N σ a b = 0 from if_neg hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permOp_one (N : ℕ) : permOp (d := d) N 1 = 1 := by
  ext a b
  simp only [permOp, Matrix.one_apply, Equiv.Perm.coe_one, Function.comp_id]
  by_cases h : a = b
  · subst h
    simp
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem tpow_mul (N : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    tpow N (A * B) = tpow N A * tpow N B := by
  ext a c
  simp only [tpow, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem permOp_commute_tpow (N : ℕ) (σ : Equiv.Perm (Fin N)) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (permOp N σ) (tpow N A) := by
  show permOp N σ * tpow N A = tpow N A * permOp N σ
  ext a c
  have hL : (permOp N σ * tpow N A : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) a c =
      ∏ s, A (a (σ s)) (c s) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (a ∘ σ)]
    · rw [show permOp (d := d) N σ a (a ∘ σ) = 1 from if_pos rfl, one_mul]
      rfl
    · intro b _ hb
      rw [show permOp (d := d) N σ a b = 0 from if_neg hb, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : (tpow N A * permOp N σ : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) a c =
      ∏ s, A (a s) (c (σ.symm s)) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (c ∘ σ.symm)]
    · rw [show permOp (d := d) N σ (c ∘ σ.symm) c = 1 from if_pos (by funext s; simp), mul_one]
      rfl
    · intro b _ hb
      have hcb : ¬ (c = b ∘ σ) := by
        intro h
        apply hb
        funext s
        simp [h]
      rw [show permOp (d := d) N σ b c = 0 from if_neg hcb, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  exact Fintype.prod_equiv σ (fun s => A (a (σ s)) (c s)) (fun s => A (a s) (c (σ.symm s)))
    (fun s => by simp)

/-! ### Helpers for `commute_tpow_of_unitary`

Diagonal unitaries with entries in `{1, ω}`, `ω` a primitive `(N+1)`-th root of unity, show that
`X` only connects basis vectors `a, b` with the same letter counts; such `X` commutes with every
`D^{⊗N}`, `D` diagonal.  Conjugating by unitaries (spectral theorem) gives all Hermitian `H`, and
`A = H + i K` with the polynomial identity in `t ↦ H + t K` (true for real `t`) gives all `A`. -/

private lemma exists_root (N : ℕ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ i j : ℕ, i ≤ N → j ≤ N → ω ^ i = ω ^ j → i = j := by
  have h := Complex.isPrimitiveRoot_exp (N + 1) (Nat.succ_ne_zero N)
  exact ⟨_, h.norm'_eq_one (Nat.succ_ne_zero N),
    fun i j hi hj hij => h.pow_inj (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj) hij⟩

private lemma diagonal_mem_unitary (v : Fin d → ℂ) (hv : ∀ i, ‖v i‖ = 1) :
    Matrix.diagonal v ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  show v i * (starRingEnd ℂ) (v i) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv i]
  norm_num

private lemma phase_mem_unitary (ω : ℂ) (hω : ‖ω‖ = 1) (i : Fin d) :
    Matrix.diagonal (fun j => if j = i then ω else 1) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  diagonal_mem_unitary _ (fun j => by by_cases hj : j = i <;> simp [hj, hω])

private lemma tpow_diagonal (N : ℕ) (v : Fin d → ℂ) :
    tpow N (Matrix.diagonal v) = Matrix.diagonal (fun a : Fin N → Fin d => ∏ s, v (a s)) := by
  ext a b
  simp only [tpow, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

private lemma commute_diagonal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℂ) (w : ι → ℂ) :
    Commute Z (Matrix.diagonal w) ↔ ∀ a b, Z a b * (w b - w a) = 0 := by
  constructor
  · intro h a b
    have h' : Z * Matrix.diagonal w = Matrix.diagonal w * Z := h
    have := congrFun (congrFun h' a) b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    linear_combination this
  · intro h
    show Z * Matrix.diagonal w = Matrix.diagonal w * Z
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    linear_combination h a b

private lemma prod_phase (N : ℕ) (ω : ℂ) (i : Fin d) (a : Fin N → Fin d) :
    ∏ s, (if a s = i then ω else 1) = ω ^ (Finset.univ.filter (fun s => a s = i)).card := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one]

private lemma card_filter_le_N {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card ≤ N :=
  (Finset.card_filter_le _ _).trans (Finset.card_fin N).le

/-- Two maps with fibres of equal sizes differ by a permutation of the domain. -/
private lemma exists_perm_of_card_fiber {α : Type*} [DecidableEq α] {N : ℕ} (f g : Fin N → α)
    (h : ∀ p : α, (Finset.univ.filter (fun s => f s = p)).card =
      (Finset.univ.filter (fun s => g s = p)).card) :
    ∃ σ : Equiv.Perm (Fin N), g = f ∘ σ := by
  have e : ∀ p, {s // g s = p} ≃ {s // f s = p} := fun p =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h p])
  exact ⟨Equiv.ofFiberEquiv e, funext fun s => (Equiv.ofFiberEquiv_map e s).symm⟩

private lemma commute_tpow_diagonal (N : ℕ) (Z : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hZ : ∀ U : UG d, Commute Z (tpow N (U : Matrix (Fin d) (Fin d) ℂ))) (v : Fin d → ℂ) :
    Commute Z (tpow N (Matrix.diagonal v)) := by
  obtain ⟨ω, hω1, hωinj⟩ := exists_root N
  have hcnt : ∀ a b : Fin N → Fin d, Z a b ≠ 0 → ∀ i : Fin d,
      (Finset.univ.filter (fun s => a s = i)).card =
        (Finset.univ.filter (fun s => b s = i)).card := by
    intro a b hab i
    have hc : Commute Z (tpow N (Matrix.diagonal (fun j => if j = i then ω else 1))) :=
      hZ ⟨_, phase_mem_unitary ω hω1 i⟩
    rw [tpow_diagonal, commute_diagonal_iff] at hc
    have h1 := hc a b
    simp only [prod_phase] at h1
    have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hab)
    exact (hωinj _ _ (card_filter_le_N _) (card_filter_le_N _) h2).symm
  rw [tpow_diagonal, commute_diagonal_iff]
  intro a b
  show Z a b * (∏ s, v (b s) - ∏ s, v (a s)) = 0
  by_cases hab : Z a b = 0
  · rw [hab, zero_mul]
  · obtain ⟨σ, hσ⟩ := exists_perm_of_card_fiber a b (hcnt a b hab)
    have hp : ∏ s, v (b s) = ∏ s, v (a s) := by
      rw [hσ]
      exact Fintype.prod_equiv σ (fun s => v (a (σ s))) (fun s => v (a s)) (fun s => rfl)
    rw [hp, sub_self, mul_zero]

private lemma commute_tpow_conj (N : ℕ) (Z : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hZ : ∀ U : UG d, Commute Z (tpow N (U : Matrix (Fin d) (Fin d) ℂ)))
    (U : UG d) (v : Fin d → ℂ) :
    Commute Z (tpow N ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal v *
      star (U : Matrix (Fin d) (Fin d) ℂ))) := by
  have hs : Commute Z (tpow N (star (U : Matrix (Fin d) (Fin d) ℂ))) := by
    have := hZ (star U)
    rwa [Unitary.coe_star] at this
  rw [tpow_mul, tpow_mul]
  exact ((hZ U).mul_right (commute_tpow_diagonal N Z hZ v)).mul_right hs

private lemma commute_tpow_herm (N : ℕ) (Z : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hZ : ∀ U : UG d, Commute Z (tpow N (U : Matrix (Fin d) (Fin d) ℂ)))
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) : Commute Z (tpow N H) := by
  rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact commute_tpow_conj N Z hZ hH.eigenvectorUnitary _

/-- A polynomial identity in `t` that holds for all real `t` holds for all complex `t`. -/
private lemma commute_tpow_line (N : ℕ) (Z : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (H K : Matrix (Fin d) (Fin d) ℂ) (h : ∀ t : ℝ, Commute Z (tpow N (H + (t : ℂ) • K)))
    (z : ℂ) : Commute Z (tpow N (H + z • K)) := by
  show Z * tpow N (H + z • K) = tpow N (H + z • K) * Z
  ext a b
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ w : ℂ,
      p.eval w = (Z * tpow N (H + w • K)) a b - (tpow N (H + w • K) * Z) a b :=
    ⟨∑ c, Polynomial.C (Z a c) * ∏ s, (Polynomial.C (H (c s) (b s)) +
        Polynomial.X * Polynomial.C (K (c s) (b s))) -
      ∑ c, (∏ s, (Polynomial.C (H (a s) (c s)) + Polynomial.X * Polynomial.C (K (a s) (c s)))) *
        Polynomial.C (Z c b),
     fun w => by
       simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
         Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
         Matrix.mul_apply, tpow, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]⟩
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
    rintro _ ⟨t, rfl⟩
    show p.IsRoot (t : ℂ)
    rw [Polynomial.IsRoot.def, hp, (h t).eq, sub_self]
  have := hp z
  rw [hp0, Polynomial.eval_zero] at this
  exact sub_eq_zero.mp this.symm

/-- Commuting with every `U^{⊗N}`, `U` unitary, implies commuting with every `A^{⊗N}`. -/
theorem commute_tpow_of_unitary (N : ℕ) (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hX : ∀ U : UG d, Commute X (tpow N (U : Matrix (Fin d) (Fin d) ℂ)))
    (A : Matrix (Fin d) (Fin d) ℂ) : Commute X (tpow N A) := by
  have hdec : A = (2⁻¹ : ℂ) • (A + Aᴴ) + Complex.I • ((-(2⁻¹ * Complex.I)) • (A - Aᴴ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination ((A i j - Aᴴ i j) / 2) * Complex.I_sq
  rw [hdec]
  apply commute_tpow_line N X
  intro t
  apply commute_tpow_herm N X hX
  apply Matrix.IsHermitian.ext
  intro i j
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have ht : star (t : ℂ) = t := Complex.conj_ofReal t
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, star_add, star_mul', star_sub, star_neg, star_star, h2, hI, ht]
  ring

/-! ### Helpers for `commute_of_perm_invariant`

The entries of `[X, A^{⊗N}]` are polynomials in the entries of `A`.  Substituting
`A_{ij} = t^{(N+1)^{e(i,j)}}` (Kronecker substitution, `e` an enumeration of the index pairs)
turns them into polynomials in one variable `t`; the exponent of `t` in `(A^{⊗N})_{ab}`
determines the multiset of index pairs `{(a_s, b_s)}`, i.e. the `S_N`-orbit of `(a, b)`.  Hence
`X` commutes with the indicator matrix of every orbit, and an `S_N`-invariant `Y` is a linear
combination of these indicators. -/

/-- Kronecker weight `(N+1)^{e(p)}` of an index pair `p`. -/
private def kw (N : ℕ) (p : Fin d × Fin d) : ℕ := (N + 1) ^ (finProdFinEquiv p : ℕ)

/-- Exponent of the monomial `∏ s, t^{kw (a s, b s)}`. -/
private def kex {N : ℕ} (a b : Fin N → Fin d) : ℕ := ∑ s, kw N (a s, b s)

/-- Uniqueness of base-`B` expansions with `n` digits. -/
private lemma fin_digits_inj (B : ℕ) : ∀ (n : ℕ) (f g : Fin n → ℕ), (∀ i, f i < B) →
    (∀ i, g i < B) → ∑ i, f i * B ^ (i : ℕ) = ∑ i, g i * B ^ (i : ℕ) → f = g := by
  intro n
  induction n with
  | zero =>
    intro f g _ _ _
    funext i
    exact i.elim0
  | succ n ih =>
    intro f g hf hg h
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    have e1 : ∀ φ : Fin (n + 1) → ℕ, ∑ i, φ i * B ^ (i : ℕ) =
        φ 0 + B * ∑ i : Fin n, φ i.succ * B ^ (i : ℕ) := by
      intro φ
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_succ, mul_one]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [e1, e1] at h
    have h0 : f 0 = g 0 := by
      have := congrArg (· % B) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0),
        Nat.mod_eq_of_lt (hg 0)] at this
      exact this
    rw [h0] at h
    have hrest := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf _) (fun i => hg _)
      (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h))
    funext i
    exact Fin.cases h0 (fun j => congrFun hrest j) i

private lemma pair_digits_inj (N : ℕ) (f g : Fin d × Fin d → ℕ) (hf : ∀ p, f p ≤ N)
    (hg : ∀ p, g p ≤ N) (h : ∑ p, f p * kw N p = ∑ p, g p * kw N p) : f = g := by
  have hsum : ∀ φ : Fin d × Fin d → ℕ, ∑ p, φ p * kw N p =
      ∑ i : Fin (d * d), φ (finProdFinEquiv.symm i) * (N + 1) ^ (i : ℕ) := by
    intro φ
    rw [← Equiv.sum_comp finProdFinEquiv.symm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [kw, Equiv.apply_symm_apply]
  rw [hsum, hsum] at h
  have key := fin_digits_inj (N + 1) (d * d) (fun i => f (finProdFinEquiv.symm i))
    (fun i => g (finProdFinEquiv.symm i)) (fun i => Nat.lt_succ_of_le (hf _))
    (fun i => Nat.lt_succ_of_le (hg _)) h
  funext p
  have := congrFun key (finProdFinEquiv p)
  simpa only [Equiv.symm_apply_apply] using this

private lemma kex_eq {N : ℕ} (a b : Fin N → Fin d) :
    kex a b = ∑ p : Fin d × Fin d,
      (Finset.univ.filter (fun s => (a s, b s) = p)).card * kw N p := by
  simp only [Finset.card_filter, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

private lemma orbit_of_kex_eq {N : ℕ} (a b a' b' : Fin N → Fin d) (h : kex a b = kex a' b') :
    ∃ σ : Equiv.Perm (Fin N), a' = a ∘ σ ∧ b' = b ∘ σ := by
  rw [kex_eq, kex_eq] at h
  have hcnt := pair_digits_inj N (fun p => (Finset.univ.filter (fun s => (a s, b s) = p)).card)
    (fun p => (Finset.univ.filter (fun s => (a' s, b' s) = p)).card)
    (fun p => card_filter_le_N _) (fun p => card_filter_le_N _) h
  obtain ⟨σ, hσ⟩ := exists_perm_of_card_fiber (fun s => (a s, b s)) (fun s => (a' s, b' s))
    (fun p => congrFun hcnt p)
  exact ⟨σ, funext fun s => congrArg Prod.fst (congrFun hσ s),
    funext fun s => congrArg Prod.snd (congrFun hσ s)⟩

private lemma commute_kexMat (N : ℕ) (Z : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hZ : ∀ A : Matrix (Fin d) (Fin d) ℂ, Commute Z (tpow N A)) (k : ℕ) :
    Commute Z (Matrix.of fun a b : Fin N → Fin d => if k = kex a b then (1 : ℂ) else 0) := by
  show Z * _ = _ * Z
  ext a b
  have hpoly : (∑ c, Polynomial.C (Z a c) * Polynomial.X ^ kex c b -
      ∑ c, Polynomial.C (Z c b) * Polynomial.X ^ kex a c : Polynomial ℂ) = 0 := by
    apply Polynomial.funext
    intro t
    have h2 := congrFun (congrFun (hZ (Matrix.of fun i j => t ^ kw N (i, j))).eq a) b
    simp only [Matrix.mul_apply, tpow, Matrix.of_apply, Finset.prod_pow_eq_pow_sum] at h2
    simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, kex]
    rw [h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero (fun c _ => by ring)
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff k) hpoly
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have e2 : ∑ c, (if k = kex a c then (1 : ℂ) else 0) * Z c b =
      ∑ c, Z c b * (if k = kex a c then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl (fun c _ => mul_comm _ _)
  rw [e2]
  exact sub_eq_zero.mp hc

private lemma perm_inv_apply {N : ℕ} (Y : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hY : ∀ σ : Equiv.Perm (Fin N), Commute Y (permOp N σ)) (σ : Equiv.Perm (Fin N))
    (a b : Fin N → Fin d) : Y (a ∘ σ) (b ∘ σ) = Y a b := by
  have inj : ∀ c : Fin N → Fin d, b ∘ σ = c ∘ σ → c = b := by
    intro c hc
    funext s
    have := congrFun hc (σ.symm s)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  have hL : (Y * permOp N σ : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) a (b ∘ σ) = Y a b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [show permOp (d := d) N σ b (b ∘ σ) = 1 from if_pos rfl, mul_one]
    · intro c _ hc
      rw [show permOp (d := d) N σ c (b ∘ σ) = 0 from if_neg (fun h2 => hc (inj c h2)),
        mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : (permOp N σ * Y : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) a (b ∘ σ) =
      Y (a ∘ σ) (b ∘ σ) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (a ∘ σ)]
    · rw [show permOp (d := d) N σ a (a ∘ σ) = 1 from if_pos rfl, one_mul]
    · intro c _ hc
      rw [show permOp (d := d) N σ a c = 0 from if_neg hc, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hc : (Y * permOp N σ : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) =
      permOp N σ * Y := (hY σ).eq
  rw [← hL, ← hR, hc]

open Classical in
/-- The common value of an `S_N`-invariant operator on the index pairs with exponent `k`. -/
private def typeVal {N : ℕ} (Y : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (k : ℕ) : ℂ :=
  if h : ∃ q : (Fin N → Fin d) × (Fin N → Fin d), kex q.1 q.2 = k then
    Y h.choose.1 h.choose.2 else 0

private lemma typeVal_kex {N : ℕ} (Y : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hdep : ∀ a b a' b' : Fin N → Fin d, kex a b = kex a' b' → Y a b = Y a' b')
    (a b : Fin N → Fin d) : typeVal Y (kex a b) = Y a b := by
  have h : ∃ q : (Fin N → Fin d) × (Fin N → Fin d), kex q.1 q.2 = kex a b := ⟨(a, b), rfl⟩
  rw [typeVal, dif_pos h]
  exact hdep _ _ _ _ h.choose_spec

/-- Every `S_N`-invariant operator lies in the span of the `A^{⊗N}` (polarization), hence commutes
with an `X` that commutes with all `A^{⊗N}`. -/
theorem commute_of_perm_invariant (N : ℕ) (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hX : ∀ A : Matrix (Fin d) (Fin d) ℂ, Commute X (tpow N A))
    (Y : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hY : ∀ σ : Equiv.Perm (Fin N), Commute Y (permOp N σ)) : Commute X Y := by
  have hdep : ∀ a b a' b' : Fin N → Fin d, kex a b = kex a' b' → Y a b = Y a' b' := by
    intro a b a' b' h
    obtain ⟨σ, rfl, rfl⟩ := orbit_of_kex_eq a b a' b' h
    exact (perm_inv_apply Y hY σ a b).symm
  have hYsum : Y = ∑ k ∈ Finset.univ.image
      (fun q : (Fin N → Fin d) × (Fin N → Fin d) => kex q.1 q.2),
      typeVal Y k • Matrix.of (fun a b : Fin N → Fin d => if k = kex a b then (1 : ℂ) else 0) := by
    ext a b
    have hmem : kex a b ∈ Finset.univ.image
        (fun q : (Fin N → Fin d) × (Fin N → Fin d) => kex q.1 q.2) :=
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos hmem, typeVal_kex Y hdep]
  rw [hYsum]
  exact Commute.sum_right _ _ _ (fun k _ => (commute_kexMat N X hX k).smul_right (typeVal Y k))

end

end Indefinite.HM
