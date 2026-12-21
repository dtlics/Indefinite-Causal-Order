import Indefinite.V2HaarPauliWitnessFullBound
import Indefinite.V2HaarPhasePath
import Indefinite.V2HaarFullLemma17
import Indefinite.V2HaarFullCentered

/-!
# Full-control high-family Pauli coordinates

The correction uses the pair of independent Haar rotations of the return
at box A. Its error-sensitive signed estimate is obtained by bounding the
part of the corrected score on the other value of the returned control.
The test itself includes that part.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section


open LApp
variable {k D : ℕ} {S : TC.Sectors k D} {P : Protocol D}

theorem fullGen_eq_fullReturnGenerator (S : TC.Sectors k D) (H : LC.PIdx k) :
    Haar.Full.gen S H = fullReturnGenerator S H := by
  have hone : (Matrix.single (0 : Fin 2) 0 (1 : ℂ) : CMatrix (Fin 2)) + Matrix.single 1 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Eq.trans ?_ (lowGen_eq_fullReturnGenerator S H)
  simp only [Haar.Full.gen, LC.alignRot, Fin.sum_univ_two, ← TC.Sectors.coreOp_add_mid,
    hone, LowFull.lowGen, LowFull.lowGenOut]

theorem high_full_pauli_witness {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8)
    (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k) :
    FullPauliWitness (LApp.Haar.Full.U_centeredTestInstance P S HP hk hlam hc i₀) := by
  let μ := LC.haarPair (TC.Dat k)
  let R := LC.Pair (TC.Dat k)
  have hs : MeasurePreserving (@Prod.swap R R) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  refine ⟨Equiv.refl _, R, R × R, inferInstance, inferInstance, μ, μ.prod μ,
    Equiv.prodCongr (Equiv.prodComm R R) (Equiv.refl (R × R)),
    inferInstance, inferInstance, hs.prod (MeasurePreserving.id (μ.prod μ)), ?_,
    fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  exact fun H => fullGen_eq_fullReturnGenerator S H.1


/-- A bound for the unconditional observable on every record protocol,
independently of the approximation error. -/
theorem full_pauli_norm [NeZero D] (HP : TC.HighParams lemma10Consts k) (he : HP.β = HP.b)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k) :
    let I := Haar.Full.U_centeredTestInstance P S HP hk lemma10Consts_lam_le_8 hc i₀
    I.normD + I.normM ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  dsimp only
  rw [Haar.Full.U_centeredTestInstance_normD_add_normM]
  exact (Haar.Full.norm_bounds HP he P hc S hk i₀).2.1

/-- Isolate the sole signed-score estimate needed to move the high-regime
lower bound to the full test. The record parameters are shared. -/
def HighPauliSignedLoss : Prop :=
  ∀ {k D : ℕ} [NeZero D] (P : Protocol D) (S : TC.Sectors k D)
    (HP : TC.HighParams lemma10Consts k) (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ)
    (i₀ : TC.Dat k) (ε : ℝ), 0 ≤ ε →
    let I := Haar.U_centeredTestInstance P S HP hk lemma10Consts_lam_le_8 hc i₀
    let J := Haar.Full.U_centeredTestInstance P S HP hk lemma10Consts_lam_le_8 hc i₀
    I.fam.ErrOn P ε → I.mean - J.mean ≤ Real.sqrt ε * J.normM

/-- The unconditional test retains an absolute positive mean after shrinking
the error threshold. This estimates the error term directly. -/
theorem full_high_of_signed_loss (hloss : HighPauliSignedLoss) : FullPauliHighTarget := by
  obtain ⟨δ, c, C, n₀, hδ, hδh, hc, -, htest⟩ := Haar.regime2_from_path17
  have hC := lemma10C_pos
  refine ⟨δ, min c (((3 : ℝ) / 128 / lemma10C) ^ 2), lemma10C, n₀, hδ, hδh,
    lt_min hc (by positivity), hC, ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hε hP hsmall
  obtain ⟨I, herr, hfam, hmean, -, hk, heq⟩ :=
    htest k D hD hn b m hb hm P hAlt ε hP (hsmall.trans (min_le_left _ _))
  let S := TC.Sectors.std hD
  let HP := TC.HighParams.equal lemma10Consts k b m hb hm
  let i₀ : TC.Dat k := fun _ => 0
  let J := Haar.Full.U_centeredTestInstance P S HP hk lemma10Consts_lam_le_8 hAlt.countLE i₀
  subst I
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hnorm : J.normD + J.normM ≤ lemma10C * b ^ ((3 : ℝ) / 2) := by
    rw [← TC.TCParamsAux.mul_sqrt_self_eq_rpow hb0.le]
    exact full_pauli_norm (P := P) (S := S) HP rfl hk hAlt.countLE i₀
  refine ⟨J, high_full_pauli_witness HP hk lemma10Consts_lam_le_8 hAlt.countLE i₀, hfam, ?_, hnorm⟩
  have hclose := hloss P S HP hk hAlt.countLE i₀ ε hε herr
  have hsq : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
    rw [← TC.TCParamsAux.mul_sqrt_self_eq_rpow hb0.le, mul_pow, Real.sq_sqrt hb0.le]
    ring
  have hr : Real.sqrt ε * b ^ ((3 : ℝ) / 2) ≤ 3 / 128 / lemma10C := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hε, hsq, mul_comm]
    exact hsmall.trans (min_le_right _ _)
  have hbound : Real.sqrt ε * J.normM ≤ 3 / 128 := by
    calc Real.sqrt ε * J.normM
        ≤ Real.sqrt ε * (lemma10C * b ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left J.normD_nonneg).trans hnorm)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt ε * b ^ ((3 : ℝ) / 2) * lemma10C := by ring
      _ ≤ 3 / 128 := (le_div_iff₀ hC).mp hr
  have hf : (3 : ℝ) / 64 ≤ J.mean + 3 / 128 :=
    hmean.trans (sub_le_iff_le_add'.mp (hclose.trans hbound))
  linarith only [hf]

end

end Indefinite.V2
