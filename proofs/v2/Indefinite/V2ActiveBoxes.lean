import Indefinite.V2Interface
import Indefinite.V2ActiveBoxesA

/-!
# Active mixed-unitary boxes for v2 Lemma 15 (`V2ActiveBoxes`)

Solves Priority 1 of the v2 alignment (`ConvexClosureTarget`, `LowActiveTarget`,
`HighActiveTarget`) and exports the concrete channel constructors for reuse by downstream
reductions (`V2Reduction`):

* `boxOfMixedUnitary` — bundles any mixed-unitary `MatrixMap` as a `V2.Box`.
* `mixActiveBox` — forms the activation mixture `r E + (1 - r) id` on the whole target, preserving
  all live/flag coherences and mixed-unitarity.
* `convexClosure_mixedUnitary : V2.ConvexClosureTarget`.
* `lowActiveBox`, `lowActiveBox_realizes`, `lowActive_realizes : V2.LowActiveTarget`.
* `highActiveBoxA`, `highActiveBoxA_realizes`, `highBoxB`, `highBoxB_isMixedUnitary`,
  `highActive_realizes : V2.HighActiveTarget`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT Indefinite Indefinite.LC
open ICO.EmbeddingChannels (krausChannel)

namespace Indefinite.V2

noncomputable section

/-! ### Convex closure and channel constructors -/

/-- **v2 Lemma 15 (convex closure):** finite convex combinations of mixed-unitary boxes are
mixed-unitary. -/
theorem convexClosure_mixedUnitary : ConvexClosureTarget :=
  fun w E hw0 hw1 hE => isMixedUnitary_convex w (fun i => (E i).map) hw0 hw1 hE

/-- Bundle any mixed-unitary `MatrixMap` on `Fin d` as a `V2.Box d`. -/
def boxOfMixedUnitary {d : ℕ} {Φ : MatrixMap (Fin d) (Fin d)} (hm : TD.IsMixedUnitary Φ) : Box d :=
  letI := Classical.decEq hm.choose
  letI : Fintype hm.choose := hm.choose_spec.choose
  let w := hm.choose_spec.choose_spec.choose
  let U := hm.choose_spec.choose_spec.choose_spec.choose
  let h := hm.choose_spec.choose_spec.choose_spec.choose_spec
  krausChannel (TD.mixedUnitaryKraus w U) (TD.mixedUnitaryKraus_complete w U h.1 h.2.1)

@[simp]
theorem boxOfMixedUnitary_map {d : ℕ} {Φ : MatrixMap (Fin d) (Fin d)} (hm : TD.IsMixedUnitary Φ) :
    (boxOfMixedUnitary hm).map = Φ := by
  classical
  letI : Fintype hm.choose := hm.choose_spec.choose
  let w := hm.choose_spec.choose_spec.choose
  let U := hm.choose_spec.choose_spec.choose_spec.choose
  let h := hm.choose_spec.choose_spec.choose_spec.choose_spec
  show MatrixMap.ofKraus (TD.mixedUnitaryKraus w U) = Φ
  rw [TD.ofKraus_mixedUnitaryKraus w U h.1, ← h.2.2]

theorem boxOfMixedUnitary_isMixedUnitary {d : ℕ} {Φ : MatrixMap (Fin d) (Fin d)}
    (hm : TD.IsMixedUnitary Φ) : TD.IsMixedUnitary (boxOfMixedUnitary hm).map := by
  rw [boxOfMixedUnitary_map]
  exact hm

private def mixActiveKraus {d : ℕ} {I : Type} (r : ℝ) (K : I → CMatrix (Fin d)) :
    Option I → CMatrix (Fin d)
  | none => (Real.sqrt (1 - r) : ℂ) • 1
  | some i => (Real.sqrt r : ℂ) • K i

private theorem mixActiveKraus_complete {d : ℕ} {I : Type} [Fintype I] {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ o : Option I, (mixActiveKraus r K o)ᴴ * mixActiveKraus r K o = 1 := by
  have hr1 : (Real.sqrt r : ℂ) * star (Real.sqrt r : ℂ) = (r : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.1]
  have hr2 : (Real.sqrt (1 - r) : ℂ) * star (Real.sqrt (1 - r) : ℂ) = ((1 - r : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hr.2)]
  rw [Fintype.sum_option]
  simp only [mixActiveKraus, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, hr1, hr2, ← Finset.smul_sum, hK,
    ← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]

private theorem ofKraus_mixActiveKraus {d : ℕ} {I : Type} [Fintype I] {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (K : I → CMatrix (Fin d)) :
    MatrixMap.ofKraus (mixActiveKraus r K) =
      (r : ℂ) • MatrixMap.ofKraus K + ((1 - r : ℝ) : ℂ) • (LinearMap.id : MatrixMap (Fin d) (Fin d)) := by
  have hr1 : star (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.1]
  have hr2 : star (Real.sqrt (1 - r) : ℂ) * (Real.sqrt (1 - r) : ℂ) = ((1 - r : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hr.2)]
  refine LinearMap.ext fun X => ?_
  rw [TC.ofKraus_apply, Fintype.sum_option, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, TC.ofKraus_apply]
  simp only [mixActiveKraus, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one, hr1, hr2, ← Finset.smul_sum]
  rw [add_comm]

/-- Activation mixture `r E + (1 - r) id` on the entire target space `Fin d`. -/
def mixActiveBox {d : ℕ} (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (E : Box d) : Box d :=
  krausChannel (mixActiveKraus r E.kraus)
    (mixActiveKraus_complete hr E.kraus (TC.kraus_complete_of_channel E))

theorem mixActiveBox_map {d : ℕ} (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (E : Box d) :
    (mixActiveBox r hr E).map =
      (r : ℂ) • E.map + ((1 - r : ℝ) : ℂ) • (LinearMap.id : MatrixMap (Fin d) (Fin d)) := by
  rw [mixActiveBox, TC.krausChannel_map, ofKraus_mixActiveKraus hr E.kraus, ← E.map_eq_ofKraus]

theorem mixActiveBox_apply {d : ℕ} (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (E : Box d)
    (X : CMatrix (Fin d)) :
    (mixActiveBox r hr E).map X = (r : ℂ) • E.map X + ((1 - r : ℝ) : ℂ) • X := by
  rw [mixActiveBox_map]
  simp

theorem mixActiveBox_isMixedUnitary {d : ℕ} (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (E : Box d)
    (hE : TD.IsMixedUnitary E.map) : TD.IsMixedUnitary (mixActiveBox r hr E).map := by
  rw [mixActiveBox_map]
  let w : Bool → ℝ := fun b => if b then r else 1 - r
  let F : Bool → Box d := fun b => if b then E else Channel.idChannel (Fin d)
  have hid : (Channel.idChannel (Fin d)).map = (LinearMap.id : MatrixMap (Fin d) (Fin d)) := by
    refine LinearMap.ext fun X => ?_
    exact TC.idChannel_map_apply X
  have hsum : ∑ b : Bool, (w b : ℂ) • (F b).map =
      (r : ℂ) • E.map + ((1 - r : ℝ) : ℂ) • (LinearMap.id : MatrixMap (Fin d) (Fin d)) := by
    simp [w, F, hid]
  rw [← hsum]
  refine convexClosure_mixedUnitary w F ?_ ?_ ?_
  · intro b; cases b <;> simp only [w, ↓reduceIte, Bool.false_eq_true]
    · exact sub_nonneg.mpr hr.2
    · exact hr.1
  · simp only [Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true]; ring
  · intro b; cases b
    · simp only [F, Bool.false_eq_true, ↓reduceIte, hid]
      exact isMixedUnitary_id
    · exact hE

/-! ### Low-regime active box (`LowActiveTarget`) -/

section LowActiveBox

variable {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem eta_block_isContraction {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (X : LC.U (TC.Dat k ⊕ κ)) : TD.IsContraction ((η : ℂ) • TC.block X) := by
  apply TC.TCDiamondOpsAux.conjTranspose_mul_self_le_one
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.1]
  exact mul_le_one₀ hη.2 (norm_nonneg _) (TC.norm_block_le X)

private theorem block_adj_isContraction (Z : LC.U (TC.Dat k ⊕ κ)) :
    TD.IsContraction (TC.block Z)ᴴ := by
  apply TC.TCDiamondOpsAux.conjTranspose_mul_self_le_one
  rw [Matrix.l2_opNorm_conjTranspose]
  exact TC.norm_block_le Z

/-- Linear map of the active low box, built from contraction-average unitaries `L, R` and
`tapChannel`/`lowGo`/`flagDataErase`. -/
def lowActiveMap (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ))
    (U : LC.Pair (TC.Dat k)) : MatrixMap (Fin D) (Fin D) :=
  let L := (TD.contraction_eq_average_unitaries _ (eta_block_isContraction hη X)).choose
  let R := (TD.contraction_eq_average_unitaries _ (block_adj_isContraction Z)).choose
  if p = 1 then
    lowGo S L R U ∘ₗ sectorDephase S
  else
    flagDataErase S ∘ₗ lowGo S L R U ∘ₗ
      tapChannel S true (1 - p) ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩

theorem lowActiveMap_isMixedUnitary (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ))
    (U : LC.Pair (TC.Dat k)) :
    TD.IsMixedUnitary (lowActiveMap S p hp η hη X Z U) := by
  unfold lowActiveMap
  split_ifs
  · exact (lowGo_isMixedUnitary S _ _ U).comp (sectorDephase_isMixedUnitary S)
  · exact (flagDataErase_isMixedUnitary S).comp
      ((lowGo_isMixedUnitary S _ _ U).comp (tapChannel_isMixedUnitary S true (1 - p) _))

/-- Genuine mixed-unitary active low box for v2 Lemma 15. -/
def lowActiveBox (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ))
    (U : LC.Pair (TC.Dat k)) : Box D :=
  boxOfMixedUnitary (lowActiveMap_isMixedUnitary S p hp η hη X Z U)

theorem lowActiveBox_map (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ))
    (U : LC.Pair (TC.Dat k)) :
    (lowActiveBox S p hp η hη X Z U).map = lowActiveMap S p hp η hη X Z U :=
  boxOfMixedUnitary_map _

theorem lowActiveBox_isMixedUnitary (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ))
    (U : LC.Pair (TC.Dat k)) :
    TD.IsMixedUnitary (lowActiveBox S p hp η hη X Z U).map :=
  boxOfMixedUnitary_isMixedUnitary _

theorem lowActiveBox_realizes (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (X Z : LC.U (TC.Dat k ⊕ κ))
    (U : LC.Pair (TC.Dat k)) :
    RealizesActive S (lowPolicy p hp) (lowLive S p η X Z U)
      (lowActiveBox S p hp η hη X Z U) := by
  refine ⟨lowActiveBox_isMixedUnitary S p hp η hη X Z U, fun ρ => ?_⟩
  rw [lowActiveBox_map]
  set L := (TD.contraction_eq_average_unitaries _ (eta_block_isContraction hη X)).choose
  set R := (TD.contraction_eq_average_unitaries _ (block_adj_isContraction Z)).choose
  have hL : (1 / 2 : ℂ) • ∑ b : Bool, (L b : CMatrix (TC.Dat k)) = (η : ℂ) • TC.block X :=
    (TD.contraction_eq_average_unitaries _ (eta_block_isContraction hη X)).choose_spec
  have hR : (1 / 2 : ℂ) • ∑ b : Bool, (R b : CMatrix (TC.Dat k)) = (TC.block Z)ᴴ :=
    (TD.contraction_eq_average_unitaries _ (block_adj_isContraction Z)).choose_spec
  by_cases hp1 : p = 1
  · subst hp1
    have hmap : lowActiveMap S 1 hp η hη X Z U ρ = lowGo S L R U (sectorDephase S ρ) := by
      simp [lowActiveMap, L, R]
    rw [hmap, sectorDephase_apply, map_add, map_add, lowGo_bot, lowGo_unused]
    have hpol : incoming S (lowPolicy 1 hp) ρ = S.pathProj .bot * ρ * S.pathProj .bot := by
      simp [lowPolicy, incoming]
    rw [hpol]
    have hlive : lowGo S L R U (liveProj S * ρ * liveProj S) =
        lowLive S 1 η X Z U (liveProj S * ρ * liveProj S) := by
      have hM : liveProj S * ρ * liveProj S =
          (S.pathProj .zero + (Real.sqrt 1 : ℂ) • S.pathProj .one) *
            (liveProj S * ρ * liveProj S) *
            (S.pathProj .zero + (Real.sqrt 1 : ℂ) • S.pathProj .one) := by
        simp only [Real.sqrt_one, Complex.ofReal_one, one_smul]
        change liveProj S * ρ * liveProj S =
          liveProj S * (liveProj S * ρ * liveProj S) * liveProj S
        calc liveProj S * ρ * liveProj S
            = (liveProj S * liveProj S) * ρ * (liveProj S * liveProj S) := by rw [liveProj_mul_self]
          _ = liveProj S * (liveProj S * ρ * liveProj S) * liveProj S := by
                simp only [Matrix.mul_assoc]
      conv_lhs => rw [hM]
      rw [lowGo_live_eq S hp hη X Z U L R hL hR ρ]
      have hfail0 := lowFail_erase_eq S hp hη X Z U ρ
      simp only [sub_self, Complex.ofReal_zero, zero_smul, map_zero] at hfail0
      simp only [lowLive, eraseFlagData]
      change liveProj S * _ * liveProj S = liveProj S * _ * liveProj S + _
      rw [← hfail0, add_zero]
    exact congrArg (fun M => M + S.pathProj .bot * ρ * S.pathProj .bot +
      S.unusedProj * ρ * S.unusedProj) hlive
  · have hα : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
    have hmap : lowActiveMap S p hp η hη X Z U ρ =
        flagDataErase S (lowGo S L R U (tapChannel S true (1 - p) hα ρ)) := by
      simp [lowActiveMap, hp1, L, R]
    rw [hmap, tapChannel_apply S true hα ρ]
    simp only [livePath, ↓reduceIte, Bool.not_true, Bool.false_eq_true, sub_sub_cancel]
    have hpol : incoming S (lowPolicy p hp) ρ =
        ((S.pathProj .bot * ρ * S.pathProj .bot).trace / (2 * (2 : ℂ) ^ k)) •
          (((1 - p : ℝ) : ℂ) • S.pathProj .zero + (p : ℂ) • S.pathProj .bot) := by
      simp [lowPolicy, hp1, incoming]
    rw [hpol]
    -- Apply lowGo to each of the 4 terms
    have hEbot : S.pathProj .bot *
        (pathOp S (Matrix.single .bot .one 1) * ρ * pathOp S (Matrix.single .one .bot 1)) *
        S.pathProj .bot =
        pathOp S (Matrix.single .bot .one 1) * ρ * pathOp S (Matrix.single .one .bot 1) := by
      have h1 : S.pathProj .bot * pathOp S (Matrix.single .bot .one 1) =
          pathOp S (Matrix.single .bot .one 1) := by simp [pathOp, TC.Sectors.pathProj]
      have h2 : pathOp S (Matrix.single .one .bot 1) * S.pathProj .bot =
          pathOp S (Matrix.single .one .bot 1) := by simp [pathOp, TC.Sectors.pathProj]
      calc _ = (S.pathProj .bot * pathOp S (Matrix.single .bot .one 1)) * ρ *
            (pathOp S (Matrix.single .one .bot 1) * S.pathProj .bot) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2]
    have hbot1 : lowGo S L R U (S.pathProj .bot) = S.pathProj .bot := by
      have h1 : S.pathProj .bot * (1 : CMatrix (Fin D)) * S.pathProj .bot = S.pathProj .bot := by
        simp
      rw [← h1, lowGo_bot]
    have hzero_live : liveProj S * S.pathProj .zero * liveProj S = S.pathProj .zero := by
      rw [liveProj_mul_pathProj_zero, pathProj_zero_mul_liveProj]
    simp only [map_add, map_smul, lowGo_live_eq S hp hη X Z U L R hL hR ρ,
      lowGo_pathProj_one, hbot1, lowGo_unused]
    rw [← hEbot, lowGo_bot, hEbot, flagDataErase_live,
      ← map_smul (flagDataErase S) ((1 - p : ℝ) : ℂ), lowFail_erase_eq S hp hη X Z U ρ,
      ← hzero_live, flagDataErase_live, hzero_live, flagDataErase_pathProj_bot,
      flagDataErase_unused]
    simp only [lowLive, eraseFlagData]
    rfl

/-- **v2 Lemma 15 (low active box):** realization of the active low channel with rectangular
hidden blocks as a mixed-unitary box. -/
theorem lowActive_realizes : LowActiveTarget :=
  fun S p hp η hη X Z U =>
    ⟨lowActiveBox S p hp η hη X Z U, lowActiveBox_realizes S p hp η hη X Z U⟩

end LowActiveBox

/-! ### High-regime active boxes (`HighActiveTarget`) -/

section HighActiveBox

variable {k D : ℕ}

/-- Linear map of the active high A box, built from `tapChannel`, `highGoA`, and `markMap`. -/
def highActiveMapA (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) : MatrixMap (Fin D) (Fin D) :=
  if p = 0 then
    highGoA S θ ∘ₗ sectorDephase S
  else
    markMap S τ H Y θ ∘ₗ highGoA S θ ∘ₗ tapChannel S false p hp

theorem highActiveMapA_isMixedUnitary (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    TD.IsMixedUnitary (highActiveMapA S p hp τ H Y θ) := by
  unfold highActiveMapA
  split_ifs
  · exact (highGoA_isMixedUnitary S θ).comp (sectorDephase_isMixedUnitary S)
  · exact (markMap_isMixedUnitary S hτ H Y θ).comp
      ((highGoA_isMixedUnitary S θ).comp (tapChannel_isMixedUnitary S false p hp))

/-- Genuine mixed-unitary active high A box for v2 Lemma 15. -/
def highActiveBoxA (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) : Box D :=
  boxOfMixedUnitary (highActiveMapA_isMixedUnitary S p hp τ hτ H Y θ)

theorem highActiveBoxA_map (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    (highActiveBoxA S p hp τ hτ H Y θ).map = highActiveMapA S p hp τ H Y θ :=
  boxOfMixedUnitary_map _

theorem highActiveBoxA_isMixedUnitary (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    TD.IsMixedUnitary (highActiveBoxA S p hp τ hτ H Y θ).map :=
  boxOfMixedUnitary_isMixedUnitary _

private theorem live_mul_branchA2_ord (S : TC.Sectors k D) (p : ℝ) (θ : LC.Theta2 k)
    (f : Fin 2) (u v : TC.Dat k) :
    liveProj S * LC.branchA2 S p θ (.ord f u v) = LC.branchA2 S p θ (.ord f u v) := by
  have h1 : liveProj S * LC.flipWire S .zero .one f (fun h => (LC.gate2 θ.G h)ᴴ) 1 v u =
      LC.flipWire S .zero .one f (fun h => (LC.gate2 θ.G h)ᴴ) 1 v u := by
    simp only [LC.flipWire, Finset.mul_sum, liveProj, TC.Sectors.pathProj, add_mul,
      TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.zero : TC.Path) ≠ .one by decide),
      TC.Sectors.coreOp_zero_left, mul_one, Matrix.one_mul, zero_add]
  have h2 : liveProj S * LC.flipWire S .one .zero f (LC.gate2 θ.U) 1 u v =
      LC.flipWire S .one .zero f (LC.gate2 θ.U) 1 u v := by
    simp only [LC.flipWire, Finset.mul_sum, liveProj, TC.Sectors.pathProj, add_mul,
      TC.Sectors.coreOp_mul_coreOp, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (show (TC.Path.one : TC.Path) ≠ .zero by decide),
      TC.Sectors.coreOp_zero_left, mul_one, Matrix.one_mul, add_zero]
  simp only [LC.branchA2, Matrix.mul_smul, mul_add, h1, h2]

theorem highActiveBoxA_realizes (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k) :
    RealizesActive S (highPolicy p hp)
      (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) ρ)
      (highActiveBoxA S p hp τ hτ H Y θ) := by
  refine ⟨highActiveBoxA_isMixedUnitary S p hp τ hτ H Y θ, fun ρ => ?_⟩
  rw [highActiveBoxA_map]
  by_cases hp0 : p = 0
  · subst hp0
    have hmap : highActiveMapA S 0 hp τ H Y θ ρ = highGoA S θ (sectorDephase S ρ) := by
      simp [highActiveMapA]
    rw [hmap, sectorDephase_apply, map_add, map_add, highGoA_bot, highGoA_unused]
    have hpol : incoming S (highPolicy 0 hp) ρ = S.pathProj .bot * ρ * S.pathProj .bot := by
      simp [highPolicy, incoming]
    rw [hpol]
    have hlive : highGoA S θ (liveProj S * ρ * liveProj S) =
        MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S 0 τ H Y θ)) (liveProj S * ρ * liveProj S) := by
      rw [boxA2_live_decomp S hp hτ H Y θ ρ]
      simp only [sub_zero, Real.sqrt_one, Complex.ofReal_one, one_smul, Complex.ofReal_zero,
        zero_smul, map_zero, add_zero]
      congr 1
      change liveProj S * ρ * liveProj S =
        liveProj S * (liveProj S * ρ * liveProj S) * liveProj S
      calc liveProj S * ρ * liveProj S
          = (liveProj S * liveProj S) * ρ * (liveProj S * liveProj S) := by rw [liveProj_mul_self]
        _ = liveProj S * (liveProj S * ρ * liveProj S) * liveProj S := by
              simp only [Matrix.mul_assoc]
    exact congrArg (fun M => M + S.pathProj .bot * ρ * S.pathProj .bot +
      S.unusedProj * ρ * S.unusedProj) hlive
  · have hmap : highActiveMapA S p hp τ H Y θ ρ =
        markMap S τ H Y θ (highGoA S θ (tapChannel S false p hp ρ)) := by
      simp [highActiveMapA, hp0]
    rw [hmap, tapChannel_apply S false hp ρ]
    simp only [livePath, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have hpol : incoming S (highPolicy p hp) ρ =
        ((S.pathProj .bot * ρ * S.pathProj .bot).trace / (2 * (2 : ℂ) ^ k)) •
          ((p : ℂ) • S.pathProj .one + ((1 - p : ℝ) : ℂ) • S.pathProj .bot) := by
      simp [highPolicy, hp0, incoming]
    rw [hpol]
    have hEbot : S.pathProj .bot *
        (pathOp S (Matrix.single .bot .zero 1) * ρ * pathOp S (Matrix.single .zero .bot 1)) *
        S.pathProj .bot =
        pathOp S (Matrix.single .bot .zero 1) * ρ * pathOp S (Matrix.single .zero .bot 1) := by
      have h1 : S.pathProj .bot * pathOp S (Matrix.single .bot .zero 1) =
          pathOp S (Matrix.single .bot .zero 1) := by simp [pathOp, TC.Sectors.pathProj]
      have h2 : pathOp S (Matrix.single .zero .bot 1) * S.pathProj .bot =
          pathOp S (Matrix.single .zero .bot 1) := by simp [pathOp, TC.Sectors.pathProj]
      calc _ = (S.pathProj .bot * pathOp S (Matrix.single .bot .zero 1)) * ρ *
            (pathOp S (Matrix.single .zero .bot 1) * S.pathProj .bot) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2]
    have hbot1 : highGoA S θ (S.pathProj .bot) = S.pathProj .bot := by
      have h1 : S.pathProj .bot * (1 : CMatrix (Fin D)) * S.pathProj .bot = S.pathProj .bot := by
        simp
      rw [← h1, highGoA_bot]
    have hone_live : liveProj S * S.pathProj .one * liveProj S = S.pathProj .one := by
      rw [liveProj_mul_pathProj_one, pathProj_one_mul_liveProj]
    have hMcomm : S.pathProj .one + (Real.sqrt (1 - p) : ℂ) • S.pathProj .zero =
        (Real.sqrt (1 - p) : ℂ) • S.pathProj .zero + S.pathProj .one := add_comm _ _
    have hgo_live : liveProj S *
        highGoA S θ (((Real.sqrt (1 - p) : ℂ) • S.pathProj .zero + S.pathProj .one) *
          (liveProj S * ρ * liveProj S) *
          ((Real.sqrt (1 - p) : ℂ) • S.pathProj .zero + S.pathProj .one)) * liveProj S =
        highGoA S θ (((Real.sqrt (1 - p) : ℂ) • S.pathProj .zero + S.pathProj .one) *
          (liveProj S * ρ * liveProj S) *
          ((Real.sqrt (1 - p) : ℂ) • S.pathProj .zero + S.pathProj .one)) := by
      rw [highGoA_live_eq S p θ ρ]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => ?_
      have hR : (LC.branchA2 S p θ (.ord f u v))ᴴ * liveProj S =
          (LC.branchA2 S p θ (.ord f u v))ᴴ := by
        have h := congrArg Matrix.conjTranspose (live_mul_branchA2_ord S p θ f u v)
        simpa [Matrix.conjTranspose_mul, conjTranspose_liveProj] using h
      calc liveProj S *
            (LC.branchA2 S p θ (.ord f u v) * (liveProj S * ρ * liveProj S) *
              (LC.branchA2 S p θ (.ord f u v))ᴴ) * liveProj S
          = (liveProj S * LC.branchA2 S p θ (.ord f u v)) * (liveProj S * ρ * liveProj S) *
            ((LC.branchA2 S p θ (.ord f u v))ᴴ * liveProj S) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [live_mul_branchA2_ord, hR]
    rw [hMcomm]
    simp only [map_add, map_smul, highGoA_pathProj_zero, hbot1, highGoA_unused]
    rw [← hEbot, highGoA_bot, hEbot, ← hgo_live, markMap_live, hgo_live, ← hone_live,
      markMap_live, hone_live, markMap_pathProj_bot, markMap_unused,
      ← map_smul (markMap S τ H Y θ) (p : ℂ), ← boxA2_live_decomp S hp hτ H Y θ ρ]
    rfl

/-- High box B bundled as a `V2.Box D` (it is already mixed-unitary with pass-through on `⊥`). -/
def highBoxB (S : TC.Sectors k D) (θ : LC.Theta2 k) : Box D :=
  krausChannel (TC.krausOf (LC.boxB2 S θ)) (LC.boxB2_complete S θ)

theorem highBoxB_map (S : TC.Sectors k D) (θ : LC.Theta2 k) :
    (highBoxB S θ).map = MatrixMap.ofKraus (TC.krausOf (LC.boxB2 S θ)) :=
  TC.krausChannel_map _ _

theorem highBoxB_isMixedUnitary (S : TC.Sectors k D) (θ : LC.Theta2 k) :
    TD.IsMixedUnitary (highBoxB S θ).map :=
  boxB2_isMixedUnitary S θ

/-- **v2 Lemma 15 (high active boxes):** realization of the active high A box (with arbitrary
bias `τ ∈ [-1, 1]` and all `H, Y`) together with mixed-unitarity of high box B. -/
theorem highActive_realizes : HighActiveTarget :=
  fun S p hp τ hτ H Y θ =>
    ⟨⟨highActiveBoxA S p hp τ hτ H Y θ, highActiveBoxA_realizes S p hp τ hτ H Y θ⟩,
      boxB2_isMixedUnitary S θ⟩

end HighActiveBox

end

end Indefinite.V2
