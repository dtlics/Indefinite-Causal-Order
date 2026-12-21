import Indefinite.OTPairs

/-!
# Proposition 13 blueprint: factorization over the calls

The address state couples the `t` calls only through the list register.  Weighting the blocks
`(α, α')` with a product `Π_s w(α_s, α'_s)` and summing factorizes the sum into a power of a
single "averaged call" operator on the list register:
`Σ_{α,α'} Π_s w(α_s,α'_s) · otChainCross N [(α_s,α'_s)]_s = (Σ_{c,c'} w(c,c') otListCross N c c')^t`.
Consequently `Tr(w^{⊗t} ρ_N) = Tr(R^t(d^{-r} 1))` with `R = r⁻¹ Σ_{c,c'} w(c,c') otListCross N c c'`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite
namespace OrdTest

noncomputable section

variable {d r : ℕ}

/-! ### Private helpers -/

/-- Splitting a sum over `Fin (t+1) → Fin r` at the first coordinate (`Fin.cons`). -/
private theorem otf_sum_cons {M : Type*} [AddCommMonoid M] {t r : ℕ}
    (F : (Fin (t + 1) → Fin r) → M) :
    ∑ α, F α = ∑ β : Fin t → Fin r, ∑ c : Fin r, F (Fin.cons c β) := by
  calc ∑ α, F α = ∑ p : Fin r × (Fin t → Fin r), F (Fin.cons p.1 p.2) :=
        ((Fin.consEquiv fun _ : Fin (t + 1) => Fin r).sum_comp F).symm
    _ = ∑ β : Fin t → Fin r, ∑ c : Fin r, F (Fin.cons c β) :=
        Fintype.sum_prod_type_right _

/-- `Tr(AB) = Σ_{i,j} A_ij B_ji`. -/
private theorem otf_trace_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    trace (A * B) = ∑ i, ∑ j, A i j * B j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- Factorization (induction on `t`: `List.finRange (t+1) = 0 :: map succ`, `Fin.cons`, and
`chain ((c,c') :: l) = chain l * otListCross c c'`). -/
theorem otChainCross_sum (N : MatrixMap (Fin d) (Fin d)) (w : Matrix (Fin r) (Fin r) ℂ)
    (t : ℕ) :
    ∑ α : Fin t → Fin r, ∑ α' : Fin t → Fin r,
      (∏ s, w (α s) (α' s)) • otChainCross N ((List.finRange t).map fun s => (α s, α' s)) =
    (∑ c, ∑ c', w c c' • otListCross N c c') ^ t := by
  induction t with
  | zero =>
    rw [pow_zero]
    simp [otChainCross]
  | succ t ih =>
    rw [pow_succ, ← ih]
    simp only [otf_sum_cons, Finset.sum_mul_sum, smul_mul_smul_comm, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, List.finRange_succ, List.map_cons, List.map_map,
      Function.comp_def, otChainCross]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [mul_comm (w c c')]

/-- `Tr(w^{⊗t} ρ_N) = Tr(R^t(d^{-r} 1))` with `R = r⁻¹ Σ_{c,c'} w(c,c') otListCross N c c'`,
for symmetric `w`. -/
theorem otPiPow_trace_addrState (N : MatrixMap (Fin d) (Fin d)) (w : Matrix (Fin r) (Fin r) ℂ)
    (hw : wᵀ = w) (t : ℕ) :
    trace (otPiPow t w * otAddrState d r t N) =
      trace ((((r : ℂ)⁻¹ • ∑ c, ∑ c', w c c' • otListCross N c c') ^ t)
        (((d : ℂ) ^ r)⁻¹ • (1 : OTListM d r))) := by
  have hsym : ∀ α α' : Fin t → Fin r, ∏ s, w (α' s) (α s) = ∏ s, w (α s) (α' s) := by
    intro α α'
    refine Finset.prod_congr rfl fun s _ => ?_
    have h := congrFun (congrFun hw (α s)) (α' s)
    rw [Matrix.transpose_apply] at h
    exact h
  have hL : trace (otPiPow t w * otAddrState d r t N) =
      ∑ α : Fin t → Fin r, ∑ α' : Fin t → Fin r, (∏ s, w (α s) (α' s)) *
        (((r : ℂ) ^ t * (d : ℂ) ^ r)⁻¹ *
          trace (otChainCross N ((List.finRange t).map fun s => (α s, α' s))
            (1 : OTListM d r))) := by
    rw [otf_trace_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
    simp only [otPiPow, otAddrState]
    rw [hsym α α']
  rw [hL, smul_pow, ← otChainCross_sum N w t]
  simp only [LinearMap.smul_apply, map_smul, LinearMap.sum_apply, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => ?_
  rw [mul_inv, inv_pow]
  ring

end

end OrdTest
end Indefinite
