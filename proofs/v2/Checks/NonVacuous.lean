import Indefinite

/-!
# Theorem 1 is not vacuous

For each fixed `U`, a circuit with no calls reproduces the switch of `D_U` exactly, because the
switch map of two complete Kraus families is a channel.  So `exact_simulation` ("for every
circuit there is a `U` on which it fails") rests on the order of its quantifiers, as it should,
and not on a mismatch between the circuit model and the target map.

The witness makes no calls, so it cannot show that calls reach the oracles.  That is the October
definition of `Tree.channel`: a call composes with the box that is called
(`ICO.BudgetQueryTree.Tree.query_map`, restated below).
-/

open Matrix QIT

namespace Indefinite.NonVacuous

/-- The switch Kraus family of two complete Kraus families is complete. -/
theorem switchKraus_complete {d : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (U : I → CMatrix (Fin d)) (V : J → CMatrix (Fin d))
    (hU : ∑ i, (U i)ᴴ * U i = 1) (hV : ∑ j, (V j)ᴴ * V j = 1) :
    ∑ ij : I × J, (ICO.EmbeddedSwitch.switchKraus (U ij.1) (V ij.2))ᴴ *
      ICO.EmbeddedSwitch.switchKraus (U ij.1) (V ij.2) = 1 := by
  have hP : ∀ A B : CMatrix (Fin d),
      (ICO.EmbeddedSwitch.orderedPair A B)ᴴ * ICO.EmbeddedSwitch.orderedPair A B =
        (B * A)ᴴ * (B * A) + (A * B)ᴴ * (A * B) := by
    intro A B
    ext x y
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [ICO.EmbeddedSwitch.orderedPair]
  have hc : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, h2]
    norm_num
  have hS : ∀ A B : CMatrix (Fin d),
      (ICO.EmbeddedSwitch.switchKraus A B)ᴴ * ICO.EmbeddedSwitch.switchKraus A B =
        (1 / 2 : ℂ) • ((B * A)ᴴ * (B * A) + (A * B)ᴴ * (A * B)) := by
    intro A B
    rw [ICO.EmbeddedSwitch.switchKraus, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hP, hc]
  have h1 : ∑ ij : I × J, (V ij.2 * U ij.1)ᴴ * (V ij.2 * U ij.1) = 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ i, ∑ j, (V j * U i)ᴴ * (V j * U i)
        = ∑ i, (U i)ᴴ * (∑ j, (V j)ᴴ * V j) * U i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by simp only [hV, Matrix.mul_one, hU]
  have h2 : ∑ ij : I × J, (U ij.1 * V ij.2)ᴴ * (U ij.1 * V ij.2) = 1 := by
    rw [Fintype.sum_prod_type_right]
    calc ∑ j, ∑ i, (U i * V j)ᴴ * (U i * V j)
        = ∑ j, (V j)ᴴ * (∑ i, (U i)ᴴ * U i) * V j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by simp only [hU, Matrix.mul_one, hV]
  simp only [hS]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, h1, h2, ← two_smul ℂ (1 : CMatrix (Fin d)),
    smul_smul]
  norm_num

/-- For each fixed `U` and every budget `q`, a circuit (making no calls) outputs the switch of
`D_U` exactly. -/
theorem fixed_U_realizable {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ} (hd : 2 ≤ d)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ tree : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d),
      (tree.channel
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U) (mixKraus_complete hd U.2))
          (ICO.AllChannelDilation.oracleChannel (M := M) (mixKraus d U)
            (mixKraus_complete hd U.2))).map =
        ICO.EmbeddingSwitchChannels.switchMap (mixKraus d U) (mixKraus d U) :=
  ⟨.stop (ICO.EmbeddingChannels.krausChannel
      (fun ij : Fin 2 × Fin 2 =>
        ICO.EmbeddedSwitch.switchKraus (mixKraus d U ij.1) (mixKraus d U ij.2))
      (switchKraus_complete _ _ (mixKraus_complete hd U.2) (mixKraus_complete hd U.2))),
    rfl⟩

/-- A call applies the box that is called (`first` for `false`, `second` for `true`). -/
example {M : Type} [Fintype M] [DecidableEq M] {d q : ℕ}
    (after : ICO.BudgetQueryTree.Tree (Fin d × M) (Fin 2 × Fin d) q (Fin d × M))
    (first second : Channel (Fin d × M) (Fin d × M)) (b : Bool) :
    ((ICO.BudgetQueryTree.Tree.query b after).channel first second).map =
      (after.channel first second).map.comp (if b then second else first).map :=
  ICO.BudgetQueryTree.Tree.query_map b after first second

end Indefinite.NonVacuous

#print axioms Indefinite.NonVacuous.switchKraus_complete
#print axioms Indefinite.NonVacuous.fixed_U_realizable
