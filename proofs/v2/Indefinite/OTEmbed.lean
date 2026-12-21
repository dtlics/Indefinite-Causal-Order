import Indefinite.OTListCross

/-!
# Proposition 13 blueprint: operators placed on two list entries

`otEmbed2 X₀ c c'` is `X₀` acting on the list entries `c ≠ c'` (in this order) tensored with the
identity on the other `r - 2` entries.  It is a unital `*`-homomorphism, it preserves positivity,
and `Tr(otEmbed2 X₀ c c') = d^{r-2} Tr X₀`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite
namespace OrdTest

noncomputable section

variable {d r : ℕ}

/-! ### Splitting a list into its entries at `c, c'` and the other entries -/

/-- The list entries other than `c` and `c'`. -/
private abbrev OTRest (c c' : Fin r) : Type := {e : Fin r // e ≠ c ∧ e ≠ c'}

/-- For `c ≠ c'` a list is the pair of its entries at `c, c'` together with its other entries. -/
private def otSplitEquiv {c c' : Fin r} (hcc : c ≠ c') :
    (Fin r → Fin d) ≃ (Fin d × Fin d) × (OTRest c c' → Fin d) where
  toFun k := ((k c, k c'), fun e => k e.1)
  invFun p e := if h1 : e = c then p.1.1 else if h2 : e = c' then p.1.2 else p.2 ⟨e, h1, h2⟩
  left_inv k := by
    funext e
    by_cases h1 : e = c
    · subst h1
      simp
    · by_cases h2 : e = c'
      · subst h2
        simp [h1]
      · simp [h1, h2]
  right_inv p := by
    obtain ⟨⟨a, b⟩, g⟩ := p
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun e => ?_)
    · simp
    · simp [Ne.symm hcc]
    · simp [e.2.1, e.2.2]

private theorem otSplitEquiv_apply {c c' : Fin r} (hcc : c ≠ c') (k : Fin r → Fin d) :
    otSplitEquiv hcc k = ((k c, k c'), fun e => k e.1) := rfl

/-- There are `r - 2` other entries. -/
private theorem otRest_card {c c' : Fin r} (hcc : c ≠ c') :
    Fintype.card (OTRest c c') = r - 2 := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun e : Fin r => e ≠ c ∧ e ≠ c') =
      (Finset.univ.erase c).erase c' := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact and_comm
  rw [h, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hcc, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

open scoped Kronecker in
/-- For `c ≠ c'`, `otEmbed2 X c c'` is `X ⊗ 1` in the split coordinates. -/
private theorem otEmbed2_eq_kron {c c' : Fin r} (hcc : c ≠ c')
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    otEmbed2 X c c' =
      (X ⊗ₖ (1 : Matrix (OTRest c c' → Fin d) (OTRest c c' → Fin d) ℂ)).submatrix
        (otSplitEquiv hcc) (otSplitEquiv hcc) := by
  ext k k'
  rw [Matrix.submatrix_apply, otSplitEquiv_apply, otSplitEquiv_apply, Matrix.kronecker_apply,
    Matrix.one_apply]
  simp only [otEmbed2]
  by_cases h : ∀ e, e ≠ c → e ≠ c' → k e = k' e
  · have h' : (fun e : OTRest c c' => k e.1) = fun e => k' e.1 :=
      funext fun e => h e.1 e.2.1 e.2.2
    rw [if_pos h, if_pos h', mul_one]
  · have h' : ¬(fun e : OTRest c c' => k e.1) = fun e => k' e.1 :=
      fun h' => h fun e h1 h2 => congrFun h' ⟨e, h1, h2⟩
    rw [if_neg h, if_neg h', mul_zero]

/-- The trace is invariant under reindexing by an equivalence. -/
private theorem otTrace_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix n n ℂ) (e : m ≃ n) : trace (M.submatrix e e) = trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun i => M i i

/-- `otEmbed2 1 = 1`. -/
theorem otEmbed2_one {c c' : Fin r} (hcc : c ≠ c') :
    otEmbed2 (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) c c' = 1 := by
  rw [otEmbed2_eq_kron hcc, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- `otEmbed2` is real-linear. -/
theorem otEmbed2_comb (s u : ℝ) (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (c c' : Fin r) :
    otEmbed2 (s • X + u • Y) c c' = s • otEmbed2 X c c' + u • otEmbed2 Y c c' := by
  ext k k'
  simp only [otEmbed2, Matrix.add_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- `otEmbed2` is multiplicative (for `c ≠ c'`). -/
theorem otEmbed2_mul {c c' : Fin r} (hcc : c ≠ c')
    (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    otEmbed2 X c c' * otEmbed2 Y c c' = otEmbed2 (X * Y) c c' := by
  rw [otEmbed2_eq_kron hcc X, otEmbed2_eq_kron hcc Y, otEmbed2_eq_kron hcc (X * Y),
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- `otEmbed2` commutes with the adjoint. -/
theorem otEmbed2_conjTranspose (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (c c' : Fin r) :
    (otEmbed2 X c c')ᴴ = otEmbed2 Xᴴ c c' := by
  ext k k'
  simp only [Matrix.conjTranspose_apply, otEmbed2]
  by_cases h : ∀ e, e ≠ c → e ≠ c' → k e = k' e
  · have h' : ∀ e, e ≠ c → e ≠ c' → k' e = k e := fun e h1 h2 => (h e h1 h2).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬∀ e, e ≠ c → e ≠ c' → k' e = k e :=
      fun h' => h fun e h1 h2 => (h' e h1 h2).symm
    rw [if_neg h, if_neg h', star_zero]

/-- `otEmbed2` preserves positivity (write `X = B†B`). -/
theorem otEmbed2_posSemidef {c c' : Fin r} (hcc : c ≠ c')
    {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hX : X.PosSemidef) :
    (otEmbed2 X c c').PosSemidef := by
  rw [otEmbed2_eq_kron hcc]
  exact (hX.kronecker Matrix.PosSemidef.one).submatrix _

/-- `Tr(otEmbed2 X c c') = d^{r-2} Tr X` (for `c ≠ c'`, so `r ≥ 2`). -/
theorem otEmbed2_trace {c c' : Fin r} (hcc : c ≠ c')
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    trace (otEmbed2 X c c') = (d : ℂ) ^ (r - 2) * trace X := by
  rw [otEmbed2_eq_kron hcc, otTrace_submatrix_equiv, Matrix.trace_kronecker, Matrix.trace_one,
    Fintype.card_fun, Fintype.card_fin, otRest_card hcc, Nat.cast_pow, mul_comm]

/-- Exchanging the two entries swaps the two factors of `X`. -/
theorem otEmbed2_swap (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (c c' : Fin r) :
    otEmbed2 X c' c = otEmbed2 (fun z z' => X z.swap z'.swap) c c' := by
  ext k k'
  simp only [otEmbed2, Prod.swap_prod_mk]
  by_cases h : ∀ e, e ≠ c → e ≠ c' → k e = k' e
  · have h' : ∀ e, e ≠ c' → e ≠ c → k e = k' e := fun e h1 h2 => h e h2 h1
    rw [if_pos h, if_pos h']
  · have h' : ¬∀ e, e ≠ c' → e ≠ c → k e = k' e := fun h' => h fun e h1 h2 => h' e h2 h1
    rw [if_neg h, if_neg h']

end

end OrdTest
end Indefinite
