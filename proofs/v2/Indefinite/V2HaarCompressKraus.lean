import Indefinite.V2HaarCompressCook

/-!
Factor the sampling probabilities out of the finite instrument.
A tails outcome has unit reference mass, with the coin amplitude retained
inside the single-register map. A heads outcome has both design weights.
-/

set_option autoImplicit false
open Matrix QIT

namespace Indefinite.LApp.Haar

noncomputable section

variable {k L D : ℕ}

theorem slotMass_nonneg (des : Design (TC.Dat k)) (r : SampleRec des) :
    0 ≤ slotMass des r := by
  rcases r with _ | ⟨u, v⟩
  · exact zero_le_one
  · exact mul_nonneg (des.w_nonneg u) (des.w_nonneg v)

theorem recMass_nonneg (des : Design (TC.Dat k)) (r : SampleSeq L des) :
    0 ≤ recMass des r :=
  Finset.prod_nonneg fun t _ => slotMass_nonneg des (r t)

private theorem sqrt_recMass (des : Design (TC.Dat k)) (r : SampleSeq L des) :
    Real.sqrt (recMass des r) = ∏ t, Real.sqrt (slotMass des (r t)) := by
  unfold recMass
  induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.prod_insert ht, Real.sqrt_mul (slotMass_nonneg _ _), ih]

private theorem designK_eq_mass (des : Design (TC.Dat k)) (u : Fin des.K) :
    des.kraus u = (Real.sqrt (des.w u) : ℂ) • dirK (des.g u) := by
  rw [Design.kraus, dirK, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul,
    smul_smul, mul_comm]

/-- A single-slot finite Kraus operator is the square root of the design
mass times the direction-dependent measurement operator. -/
theorem regKraus_eq_mass (des : Design (TC.Dat k)) (r : SampleRec des) :
    regKraus des r =
      (Real.sqrt (slotMass des r) : ℂ) • rawK r.isSome (slotG des r false) (slotG des r true) := by
  rcases r with _ | ⟨u, v⟩
  · simp [regKraus, slotMass, rawK]
  ext c' c
  simp only [regKraus, slotMass, slotG, rawK, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, designK_eq_mass,
    Real.sqrt_mul (des.w_nonneg u), Complex.ofReal_mul]
  rcases ordPart c' with _ | ⟨s', f', u', v'⟩ <;>
    rcases ordPart c with _ | ⟨s, f, i, j⟩ <;> simp
  split_ifs <;> ring

theorem finiteEnv_eq_mass (des : Design (TC.Dat k)) (r : SampleSeq L des) :
    (Matrix.of fun κ' κ : LC.Env2 L k => ∏ t, regKraus des (r t) (κ' t) (κ t)) =
      (Real.sqrt (recMass des r) : ℂ) • rawEnv (mask des r) (dirs des r) := by
  ext κ' κ
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, regKraus_eq_mass,
    Finset.prod_mul_distrib, sqrt_recMass, Complex.ofReal_prod, rawEnv, mask, dirs]

theorem finiteRef_eq_mass (des : Design (TC.Dat k)) (r : SampleSeq L des) :
    LC.envToRefEnv (Matrix.of fun κ' κ : LC.Env2 L k =>
      ∏ t, regKraus des (r t) (κ' t) (κ t)) =
    (Real.sqrt (recMass des r) : ℂ) • rawRef (mask des r) (dirs des r) := by
  simp only [finiteEnv_eq_mass, LC.envToRefEnv_smul, rawRef]

theorem finiteOut_eq_mass (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (r : SampleSeq P.L des) :
    LC.lift P (LC.envToRefEnv (Matrix.of fun κ' κ : LC.Env2 P.L k =>
      ∏ t, regKraus des (r t) (κ' t) (κ t))) =
    (Real.sqrt (recMass des r) : ℂ) • rawOut P (mask des r) (dirs des r) := by
  simp only [finiteRef_eq_mass, LC.lift_smul, rawOut]

theorem mask_pickRec (des : Design (TC.Dat k)) (b : Fin L → Bool)
    (j : Fin L × Bool → Fin des.K) : mask des (pickRec des b j) = b := by
  funext t
  cases hb : b t <;> simp [mask, pickRec, hb]

theorem rawEnv_pickRec (des : Design (TC.Dat k)) (b : Fin L → Bool)
    (j : Fin L × Bool → Fin des.K) :
    rawEnv b (dirs des (pickRec des b j)) = rawEnv b (fun i => des.g (j i)) := by
  ext κ' κ
  simp only [rawEnv, Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro t _
  cases hb : b t <;> simp [rawK, dirs, pickRec, slotG, hb]

theorem rawRef_pickRec (des : Design (TC.Dat k)) (b : Fin L → Bool)
    (j : Fin L × Bool → Fin des.K) :
    rawRef b (dirs des (pickRec des b j)) = rawRef b (fun i => des.g (j i)) := by
  simp only [rawRef, rawEnv_pickRec]

theorem rawOut_pickRec (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (b : Fin P.L → Bool) (j : Fin P.L × Bool → Fin des.K) :
    rawOut P b (dirs des (pickRec des b j)) = rawOut P b (fun i => des.g (j i)) := by
  simp only [rawOut, rawRef_pickRec]

end

end Indefinite.LApp.Haar
