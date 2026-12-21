import Indefinite.LCFamily1
import Indefinite.LCFamily2
import Indefinite.TDMixedUnitaryA
import Indefinite.LCSwitchBridge
import Indefinite.TDMixedUnitary
import Indefinite.LAppFixedBound
import Indefinite.PBTPortBound
import Indefinite.PBTTwoSided
import Indefinite.TCInterfaces
import Indefinite.TDEstimationLowerBound
import Indefinite.TCCompile
import Indefinite.NoiseExtras
import QIT.Symmetry.UnitaryTwirl

/-!
# Shared v2 alignment interface (`Indefinite.V2`)

Consolidates the channel-level public API, flag-obstruction theorems, fixed-error family
interface, mixed-unitary promise targets, active-box specifications, reduction targets,
and two-device estimation targets for the v2 paper alignment modules.

Declarations ending in `Target` specify propositions for the downstream v2 modules.
-/

set_option autoImplicit false

namespace Indefinite.V2

/-! ## Flag obstruction for the two hard families -/

section FlagObstruction

open Matrix QIT
open Indefinite.LC

noncomputable section

variable {a ι : Type} [Fintype a] [DecidableEq a] [Fintype ι]

theorem fixes_identity {Φ : MatrixMap a a} (hm : TD.IsMixedUnitary Φ) : Φ 1 = 1 := by
  obtain ⟨κ, _, w, U, _, hw, rfl⟩ := hm
  have hu (i : κ) : TD.unitaryConj (U i : CMatrix a) 1 = 1 := by
    rw [TD.unitaryConj_apply, Matrix.mul_one]
    have h := Matrix.mem_unitaryGroup_iff.mp (U i).2
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, hu]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_smul]

/-- One full entry and any additional nonzero entry in the same output
row, in distinct Kraus operators, contradict preservation of the identity. -/
theorem saturated_row (K : ι → CMatrix a) (x y : a) (i j : ι)
    (hne : j ≠ i) (hi : K i x x = 1) (hj : K j x y ≠ 0) :
    ¬TD.IsMixedUnitary (MatrixMap.ofKraus K) := by
  classical
  intro hm
  have h := congrArg (fun A : CMatrix a => (A x x).re) (fixes_identity hm)
  have hc (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.mul_re]
  simp only [TC.ofKraus_apply, Matrix.mul_one, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, hc, Matrix.one_apply_eq, Complex.one_re] at h
  let s (l : ι) := ∑ z, ‖K l x z‖ ^ 2
  have hnon (l : ι) : 0 ≤ s l := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 1 ≤ s i := by
    have ht : ‖K i x x‖ ^ 2 ≤ s i :=
      Finset.single_le_sum (f := fun z => ‖K i x z‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    simpa [hi] using ht
  have h2 : 0 < s j := by
    apply lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj))
    exact Finset.single_le_sum (f := fun z => ‖K j x z‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  have h3 : s j ≤ ∑ l ∈ Finset.univ.erase i, s l :=
    Finset.single_le_sum (f := s) (fun l _ => hnon l) (by simp [hne])
  change ∑ l, s l = 1 at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
  linarith

/-- With activation 1, every genuine return failure violates mixed unitarity. -/
theorem low_flag {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : TC.Sectors k D) {p : ℝ} (hp : p < 1) (η : ℝ) (θ : Theta1 k κ) :
    ¬TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf (boxA1 S p η θ).iso)) := by
  rw [TC.EnvBox.krausOf_iso, boxA1]
  refine saturated_row _ (S.lvl .bot 0 0) (S.lvl .one 0 0) .bot (.fail 0) (by simp) ?_ ?_
  · rw [kraus_box1_bot]
    simp [TC.Sectors.pathProj]
  · rw [kraus_box1_fail]
    have hst : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    simp [box1, hst]

/-- With zero bias, any positive marking probability violates mixed
unitarity, for all choices of the hidden gates. -/
theorem high_flag {k D : ℕ} (S : TC.Sectors k D) {p : ℝ} (hp : 0 < p)
    (H Y : PIdx k) (θ : Theta2 k) :
    ¬TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf (boxA2 S p 0 H Y θ))) := by
  rw [boxA2_tau_zero, TC.krausOf_stine]
  have hex : ∃ v : TC.Dat k, gate2 θ.W 0 0 v ≠ 0 := by
    by_contra! h
    have he := congrArg (fun A : CMatrix (TC.Dat k) => A 0 0)
      (gate2_mul_conjTranspose θ.W 0)
    simp [Matrix.mul_apply, h] at he
  obtain ⟨v, hv⟩ := hex
  refine saturated_row _ (S.lvl .bot 0 0) (S.lvl .zero 0 0)
    .bot (.mark 0 0 v) (by simp) ?_ ?_
  · simp [branchA2, TC.Sectors.pathProj]
  · have hst := (Real.sqrt_pos.mpr hp).ne'
    have ham : amp2 k ≠ 0 := by
      unfold amp2
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    simp [branchA2, flipWire, Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hv, hst, ham]

end

end FlagObstruction

/-! ## Channel-level switch and reference-system quantifiers -/

section ChannelSwitch

open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

noncomputable section

/-- The operational error with every finite reference equals the existing bound.
The upper implication is the one needed to read a Lean upper bound as the paper's. -/
theorem diamond_iff_all_references {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] (Φ Ψ : Channel a b) (ε : ℝ) :
    Φ.diamondTraceDistance Ψ ≤ ε ↔
      ∀ (r : Type) [Fintype r] [DecidableEq r],
        Channel.AncillaTraceDistanceBound (r := r) Φ Ψ ε := by
  constructor
  · intro h r fr dr ω
    haveI : Nonempty r := ⟨(Classical.choice ω.nonempty).2⟩
    let X := Φ.prod (Channel.idChannel r)
    let Y := Ψ.prod (Channel.idChannel r)
    let σ : State (a × r) := ω
    have ht := (SimulationEdgesAux.input_le_diamond X Y (ω.prod σ)).trans
      ((TD.diamond_prod_id_le (r := r) Φ Ψ).trans h)
    rw [State.applyState_prod_id_prod, State.applyState_prod_id_prod] at ht
    let D := Channel.traceOutRight (b × r) (a × r)
    have hD (ρ : State (b × r)) : D.applyState (ρ.prod σ) = ρ := by
      apply State.ext
      exact State.partialTraceB_prod ρ σ
    have hfin := (Channel.normalizedTraceDistance_applyState_le D _ _).trans ht
    rw [hD, hD] at hfin
    exact hfin
  · intro h
    exact Channel.diamondTraceDistance_le_of_inputReferenceBound (h a)

variable {d q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
abbrev Box (d : ℕ) := Channel (Fin d) (Fin d)
abbrev ControlTarget (d : ℕ) := Fin 2 × Fin d
abbrev Simulator (d q : ℕ) (M : Type) [Fintype M] [DecidableEq M] :=
  ICO.BudgetQueryTree.Tree (Fin d × M) (ControlTarget d) q (ControlTarget d)

/-- A channel-level switch, using Lean-QIT's chosen Kraus representation. -/
def channelSwitch (A B : Box d) : Channel (ControlTarget d) (ControlTarget d) :=
  fullSwitchChannel A.kraus B.kraus (TC.kraus_complete_of_channel A)
    (TC.kraus_complete_of_channel B)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem switch_eq_of_representatives (A B : Box d)
    (K : I → CMatrix (Fin d)) (L : J → CMatrix (Fin d))
    (hK : A.map = MatrixMap.ofKraus K) (hL : B.map = MatrixMap.ofKraus L) :
    channelSwitch A B = fullSwitchChannel K L (TC.kraus_complete_of_map hK)
      (TC.kraus_complete_of_map hL) := by
  apply TC.channel_ext
  apply LinearMap.ext
  intro X
  unfold channelSwitch
  rw [LC.fullSwitch_reindex, LC.fullSwitch_reindex,
    fullSwitch_congr A.kraus K B.kraus L (A.map_eq_ofKraus.symm.trans hK)
      (B.map_eq_ofKraus.symm.trans hL)]

variable [NeZero d]

def channelError (T : Simulator d q M) (A B : Box d) : ℝ :=
  (T.channel (A.prod (Channel.idChannel M)) (B.prod (Channel.idChannel M))).diamondTraceDistance
    (channelSwitch A B)

theorem error_eq_of_representatives (T : Simulator d q M) (A B : Box d)
    (K : I → CMatrix (Fin d)) (L : J → CMatrix (Fin d))
    (hK : A.map = MatrixMap.ofKraus K) (hL : B.map = MatrixMap.ofKraus L) :
    channelError T A B = TC.simulationError T K L (TC.kraus_complete_of_map hK)
      (TC.kraus_complete_of_map hL) := by
  have hA : A.prod (Channel.idChannel M) =
      ICO.AllChannelDilation.oracleChannel (M := M) K (TC.kraus_complete_of_map hK) :=
    TC.channel_ext (TC.prod_id_map_ofKraus M hK)
  have hB : B.prod (Channel.idChannel M) =
      ICO.AllChannelDilation.oracleChannel (M := M) L (TC.kraus_complete_of_map hL) :=
    TC.channel_ext (TC.prod_id_map_ofKraus M hL)
  unfold channelError TC.simulationError
  rw [hA, hB, switch_eq_of_representatives A B K L hK hL]

/-- Works with the same tree under *any* channel-level promise.
Use the constant true predicate for the main theorems. -/
theorem promise_iff (T : Simulator d q M) (P : Box d → Box d → Prop) (ε : ℝ) :
    (∀ A B : Box d, P A B → channelError T A B ≤ ε) ↔
      ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
        (K : ι → CMatrix (Fin d)) (L : κ → CMatrix (Fin d))
        (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1),
        P (krausChannel K hK) (krausChannel L hL) → TC.simulationError T K L hK hL ≤ ε := by
  constructor
  · intro h ι κ _ _ _ _ K L hK hL hp
    have he := h (krausChannel K hK) (krausChannel L hL) hp
    rw [error_eq_of_representatives T _ _ K L (TC.krausChannel_map K hK)
      (TC.krausChannel_map L hL)] at he
    exact he
  · intro h A B hp
    rw [error_eq_of_representatives T A B A.kraus B.kraus A.map_eq_ofKraus B.map_eq_ofKraus]
    apply h
    have he (C : Box d) : krausChannel C.kraus (TC.kraus_complete_of_map C.map_eq_ofKraus) = C :=
      TC.channel_ext C.map_eq_ofKraus.symm
    rw [he, he]
    exact hp

end

end ChannelSwitch

/-! ## Fixed-error proof restricted to the hard family -/

section FixedFamily

open Matrix QIT Indefinite.LApp

noncomputable section

/-- Only the fixed-error family (return and activation probabilities one) is needed. -/
theorem fixed_family_bound (fp : FixedParams) :
    ∃ n₀ : ℕ, ∀ (k D : ℕ) [NeZero D], n₀ ≤ 2 ^ k → ∀ S : TC.Sectors k D,
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)),
        (∀ t : FixedHidden fp k, TC.simulationError T
          (TC.krausOf (fixedBoxA fp S t).iso) (TC.krausOf (fixedBoxB fp S t).iso)
          (TC.krausOf_complete (fixedBoxA_iso fp S t))
          (TC.krausOf_complete (fixedBoxB_iso fp S t)) ≤ 1 / 2 - fp.μ) →
        fixedBoundC fp * (4 : ℝ) ^ k < (q : ℝ) := by
  obtain ⟨n₀, _, hbound⟩ :=
    fixed_protocol_budget_gt_of_error PBT.portBound PBT.portBoundTwoSided fp
  refine ⟨n₀, ?_⟩
  intro k D _ hk S q M _ _ T hT
  obtain ⟨P, hAlt, hI⟩ := TC.schedule_exists T q le_rfl
  refine hbound P S hk hAlt.countLE le_rfl ?_
  intro t
  rw [hI.error_eq]
  exact hT t

/-- The representation obligation is separate from the query bound. -/
def FixedMembersMixed (fp : FixedParams) : Prop :=
  ∀ {k D : ℕ} (S : TC.Sectors k D) (t : FixedHidden fp k),
    TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf (fixedBoxA fp S t).iso)) ∧
    TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf (fixedBoxB fp S t).iso))

/-- Once the representation is supplied, even a promise restricted to
uniform mixtures suffices. Both boxes may use the same list length. -/
theorem fixed_uniform_of_members (fp : FixedParams) (hm : FixedMembersMixed fp) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ (k D : ℕ) [NeZero D],
      n₀ ≤ 2 ^ k → 6 * 2 ^ k ≤ D →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (T : ICO.BudgetQueryTree.Tree (Fin D × M) (Fin 2 × Fin D) q (Fin 2 × Fin D)),
        (∀ (K : ℕ) [NeZero K] (U V : Fin K → Matrix.unitaryGroup (Fin D) ℂ),
          TC.simulationError T (TD.uniformKraus U) (TD.uniformKraus V)
            (TD.uniformKraus_complete U) (TD.uniformKraus_complete V) ≤ 1 / 2 - fp.μ) →
        c * (4 : ℝ) ^ k < (q : ℝ) := by
  obtain ⟨n₀, h⟩ := fixed_family_bound fp
  refine ⟨fixedBoundC fp, n₀, fixedBoundC_pos fp, ?_⟩
  intro k D _ hk hd q M _ _ T hu
  let S := TC.Sectors.std hd
  refine h k D hk S T ?_
  intro t
  exact TD.simulationError_le_of_uniform T hu _ _ _ _ (hm S t).1 (hm S t).2

end

end FixedFamily

/-! ## Proposed v2 interfaces and targets -/

section V2Targets

open scoped ComplexOrder MatrixOrder
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

noncomputable section

abbrev Promise (d : ℕ) := Box d → Box d → Prop
abbrev Protocol (d : ℕ) := TC.Protocol d (ControlTarget d) (ControlTarget d)

variable {d q : ℕ} {M : Type} [Fintype M] [DecidableEq M]

def MixedPair : Promise d := fun A B => TD.IsMixedUnitary A.map ∧ TD.IsMixedUnitary B.map

def AccurateOn [NeZero d] (T : Simulator d q M) (P : Promise d) (ε : ℝ) : Prop :=
  ∀ A B, P A B → channelError T A B ≤ ε

def ProtocolOn [NeZero d] (C : Protocol d) (P : Promise d) (ε : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (K : I → CMatrix (Fin d)) (L : J → CMatrix (Fin d))
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1),
    P (krausChannel K hK) (krausChannel L hL) → C.error K L hK hL ≤ ε

theorem implements_on [NeZero d] {C : Protocol d} {T : Simulator d q M}
    (hc : C.Implements T) (P : Promise d) (ε : ℝ) :
    AccurateOn T P ε ↔ ProtocolOn C P ε := by
  unfold AccurateOn
  rw [promise_iff]
  constructor
  · intro h I J _ _ _ _ K L hK hL hp
    rw [hc.error_eq]
    exact h K L hK hL hp
  · intro h I J _ _ _ _ K L hK hL hp
    rw [← hc.error_eq]
    exact h K L hK hL hp

def FamilyIn (F : LC.Family d) (P : Promise d) : Prop :=
  ∀ θ, P (krausChannel (TC.krausOf (F.VA θ)) (TC.krausOf_complete (F.isoA θ)))
         (krausChannel (TC.krausOf (F.VB θ)) (TC.krausOf_complete (F.isoB θ)))

theorem family_error [NeZero d] {C : Protocol d} {P : Promise d} {ε : ℝ}
    (he : ProtocolOn C P ε) (F : LC.Family d) (hf : FamilyIn F P) (θ : F.Θ) :
    C.error (TC.krausOf (F.VA θ)) (TC.krausOf (F.VB θ))
      (TC.krausOf_complete (F.isoA θ)) (TC.krausOf_complete (F.isoB θ)) ≤ ε :=
  he _ _ _ _ (hf θ)

/-- A padded strengthening of v2 Lemma 8 (specialize to `D = 6 · 2^k`).
The selected test must come from the same circuit and a promised family.
The hypothesis must also cover auxiliary families used to construct this test. -/
def BackwardMixedTarget : Prop :=
  ∃ (n₀ : ℕ) (c κ C A : ℝ), 0 < c ∧ 0 < κ ∧ 0 < C ∧ 1 ≤ A ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₀ ≤ 2 ^ k →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M)
        (ε : ℝ), 0 ≤ ε → AccurateOn T MixedPair ε →
        (((max q (4 ^ k) : ℕ) : ℝ) / (4 : ℝ) ^ k) ^ 3 * ε ≤ c →
          ∃ (m : ℕ) (Ckt : Protocol D)
            (I : TC.CenteredTestInstance (TC.Sectors.std hD) Ckt),
            max q (4 ^ k) ≤ m ∧ (m : ℝ) ≤ A * ((max q (4 ^ k) : ℕ) : ℝ) ∧
            Ckt.Alternating m ∧ Ckt.Implements T ∧ FamilyIn I.fam MixedPair ∧
            κ ≤ I.mean ∧ I.normD + I.normM ≤ C * ((m : ℝ) / (4 : ℝ) ^ k) ^ ((3 : ℝ) / 2)

/-- v2 Proposition 9. The paper uses powers of two and `D = 6n`.
The accuracy bound already absorbs quantification over smaller errors. -/
def FixedMixedTarget : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
    ∀ (k D : ℕ) [NeZero D], n₀ ≤ 2 ^ k → D = 6 * 2 ^ k →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M),
        AccurateOn T MixedPair (1 / 2 - μ) → c * (4 : ℝ) ^ k ≤ q

/-! ### Active box specification for v2 Lemma 15 -/

inductive FlagPolicy
  | pass
  | fromZero (prob : ℝ) (valid : prob ∈ Set.Icc (0 : ℝ) 1)
  | fromOne (prob : ℝ) (valid : prob ∈ Set.Icc (0 : ℝ) 1)

def incoming {k : ℕ} (S : TC.Sectors k d) (π : FlagPolicy) (X : CMatrix (Fin d)) :
    CMatrix (Fin d) :=
  let Z := S.pathProj .bot * X * S.pathProj .bot
  let mixed (dest : TC.Path) (a : ℝ) :=
    (Z.trace / (2 * (2 : ℂ) ^ k)) •
      ((a : ℂ) • S.pathProj dest + ((1 - a : ℝ) : ℂ) • S.pathProj .bot)
  match π with
  | .pass => Z
  | .fromZero a _ => mixed .one a
  | .fromOne a _ => mixed .zero a

def RealizesActive {k : ℕ} (S : TC.Sectors k d) (π : FlagPolicy)
    (live : CMatrix (Fin d) → CMatrix (Fin d)) (E : Box d) : Prop :=
  TD.IsMixedUnitary E.map ∧
    ∀ X, let L := S.pathProj .zero + S.pathProj .one
         E.map X = live (L * X * L) + incoming S π X + S.unusedProj * X * S.unusedProj

/-! ### v2 Corollary 20, lower bounds -/

inductive MetricChoice | squared | root

abbrev Basis (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

def value (z : MetricChoice) (U V : Basis d) : ℝ :=
  match z with
  | .squared => med2 (U : CMatrix (Fin d)) V
  | .root => TD.med (U : CMatrix (Fin d)) V

def separated (z : MetricChoice) (d : ℕ) (η : ℝ) : Prop :=
  2 ≤ d ∧ 2 * η < match z with
                    | .squared => 1 - 1 / (d : ℝ)
                    | .root => Real.sqrt (1 - 1 / (d : ℝ))

def OrdinaryEstimateTarget (z : MetricChoice) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ c : ℝ, 0 < c ∧
    ∀ d : ℕ, separated z d η → ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1), 0 < p →
      ∀ {q : ℕ} {M O : Type} [Fintype M] [DecidableEq M] [Fintype O] [DecidableEq O]
        (T : ICO.BudgetQueryTree.Tree (Fin d × M) O q PUnit) (est : O → ℝ),
        (∀ U V : Basis d,
          2 / 3 ≤ TD.estimateWithinProbability T
            (promiseDephasingKraus p (U : CMatrix (Fin d)))
            (promiseDephasingKraus p (V : CMatrix (Fin d)))
            (promiseDephasingKraus_complete hp U) (promiseDephasingKraus_complete hp V)
            est (value z U V) η) → c * Real.sqrt d / p ≤ q

abbrev PairMap (d : ℕ) := MatrixMap (Fin d) (Fin d) × MatrixMap (Fin d) (Fin d)

/-- Classical output distributions suffice after absorbing a fixed final POVM. -/
structure PairLaw (d q : ℕ) (O : Type) [Fintype O] where
  out : MultilinearMap ℂ (fun _ : Fin q => PairMap d) (O → ℂ)
  nonneg : ∀ (A B : Fin q → Box d) (o : O), 0 ≤ out (fun i => ((A i).map, (B i).map)) o
  total : ∀ A B : Fin q → Box d, ∑ o, out (fun i => ((A i).map, (B i).map)) o = 1

def PairEstimateTarget (z : MetricChoice) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ d : ℕ, separated z d η →
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ {q : ℕ} {O : Type} [Fintype O]
      (P : PairLaw d q O) (est : O → ℝ),
      (∀ U V : Basis d, 2 / 3 ≤ ∑ o ∈ Finset.univ.filter
        (fun o => |est o - value z U V| ≤ η),
        (P.out (fun _ => (promiseDephasing p (U : CMatrix (Fin d)),
          promiseDephasing p (V : CMatrix (Fin d)))) o).re) → 1 / (3 * p) ≤ q

end

end V2Targets

/-! ## Concrete obligations and reductions for the revised channels -/

section FlagTargets

open Matrix QIT

noncomputable section

variable {D d k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Replace only the flag data by the maximally mixed state. Sum over the
old data index, preserving all matrix entries of the h register. -/
def eraseFlagData (S : TC.Sectors k D) (X : CMatrix (Fin D)) : CMatrix (Fin D) :=
  let L := S.pathProj .zero + S.pathProj .one
  let hBlock : CMatrix (Fin 2) :=
    Matrix.of fun h g => ∑ u : TC.Dat k, X (S.lvl .bot h u) (S.lvl .bot g u)
  L * X * L + ((2 : ℂ) ^ k)⁻¹ • S.coreOp (Matrix.single .bot .bot 1) hBlock 1

/-- One active low box. Use `(X, Z, U)` for `A` and `(Y, Zᵀ, V)` for `B`.
The input to this function is already restricted to the joint live block. -/
def lowLive (S : TC.Sectors k D) (p η : ℝ) (X Z : LC.U (TC.Dat k ⊕ κ))
    (U : LC.Pair (TC.Dat k)) (ρ : CMatrix (Fin D)) : CMatrix (Fin D) :=
  eraseFlagData S (MatrixMap.ofKraus (TC.krausOf (LC.box1 S p η 1 X Z U).iso) ρ)

/-- Return probability `p`. At `p = 1` this specification uses no diversion. -/
def lowPolicy (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : FlagPolicy :=
  if p = 1 then .pass else .fromOne (1 - p) ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩

/-- Mark probability `p`. At `p = 0` this specification uses no diversion. -/
def highPolicy (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : FlagPolicy :=
  if p = 0 then .pass else .fromZero p hp

/-- A padded strengthening including rectangular hidden blocks. -/
def LowActiveTarget : Prop :=
  ∀ {k D : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : TC.Sectors k D),
    ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (η : ℝ), η ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (X Z : LC.U (TC.Dat k ⊕ κ)) (U : LC.Pair (TC.Dat k)),
        ∃ E : Box D, RealizesActive S (lowPolicy p hp) (lowLive S p η X Z U) E

/-- The bias acts on the live input through the original branch Gram.
No erasure of the high mark after its conditional output rotation. -/
def HighActiveTarget : Prop :=
  ∀ {k D : ℕ} (S : TC.Sectors k D) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (τ : ℝ), τ ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (H Y : LC.PIdx k) (θ : LC.Theta2 k),
        (∃ E : Box D, RealizesActive S (highPolicy p hp)
          (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) ρ) E) ∧
        TD.IsMixedUnitary (MatrixMap.ofKraus (TC.krausOf (LC.boxB2 S θ)))

/-- Convex closure includes the mixture of the active channel with the
actual identity. In particular idle calls retain live/flag coherences. -/
def ConvexClosureTarget : Prop :=
  ∀ {d : ℕ} {ι : Type} [Fintype ι] (w : ι → ℝ) (E : ι → Box d),
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, TD.IsMixedUnitary (E i).map) →
      TD.IsMixedUnitary (∑ i, (w i : ℂ) • (E i).map)

/-- No membership certificate for the corrected low map can be reused
as one for the full old oracle at a nontrivial failure probability. -/
theorem low_must_change (S : TC.Sectors k D) (p η : ℝ) (hp : p < 1)
    (θ : LC.Theta1 k κ) {E : Box D} (hm : TD.IsMixedUnitary E.map) :
    E.map ≠ MatrixMap.ofKraus (TC.krausOf (LC.boxA1 S p η θ).iso) := by
  intro he
  exact low_flag S hp η θ (he ▸ hm)

/-- Even zero bias requires a different high box. -/
theorem high_must_change (S : TC.Sectors k D) (p : ℝ) (hp : 0 < p)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k) {E : Box D} (hm : TD.IsMixedUnitary E.map) :
    E.map ≠ MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p 0 H Y θ)) := by
  intro he
  exact high_flag S hp H Y θ (he ▸ hm)

/-- A candidate reduction must work uniformly for all hidden inputs.
`oldA`/`oldB` and `newA`/`newB` are fixed families, with public probabilities fixed.
A good tree for the promised new boxes yields one good on all the old pairs. -/
def FullReductionTarget [NeZero D] [NeZero d] {Θ : Type}
    (oldA oldB : Θ → Box D) (newA newB : Θ → Box d) : Prop :=
  (∀ θ, MixedPair (newA θ) (newB θ)) ∧
    ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator d q M),
      ∃ (M' : Type) (_ : Fintype M') (_ : DecidableEq M') (T' : Simulator D q M'),
        (∀ i, TC.boxCalls i T' ≤ TC.boxCalls i T) ∧
        ∀ θ, channelError T' (oldA θ) (oldB θ) ≤ channelError T (newA θ) (newB θ)

/-- Entangled path-0 tests are deliberately weaker than a full diamond
guarantee. The input support includes both control values and all coherences. -/
def PathZeroAccurate [NeZero D] {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
    (S : TC.Sectors k D) (T : Simulator D q M) (A B : Box D) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (ω : State (ControlTarget D × R)),
    (∀ i j : ControlTarget D × R,
      (¬ (∃ h u, i.1.2 = S.lvl .zero h u) ∨ ¬ (∃ h u, j.1.2 = S.lvl .zero h u)) →
      ω.matrix i j = 0) →
    ((((T.channel (A.prod (Channel.idChannel M)) (B.prod (Channel.idChannel M))).prod
      (Channel.idChannel R)).applyState ω).normalizedTraceDistance
      (((channelSwitch A B).prod (Channel.idChannel R)).applyState ω)) ≤ ε

def PathReductionTarget [NeZero D] {Θ : Type} (S : TC.Sectors k D)
    (oldA oldB newA newB : Θ → Box D) : Prop :=
  (∀ θ, MixedPair (newA θ) (newB θ)) ∧
    ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M),
      ∃ (M' : Type) (_ : Fintype M') (_ : DecidableEq M') (T' : Simulator D q M'),
        (∀ i, TC.boxCalls i T' ≤ TC.boxCalls i T) ∧
        ∀ θ, PathZeroAccurate S T' (oldA θ) (oldB θ) (channelError T (newA θ) (newB θ))

end

end FlagTargets

end Indefinite.V2
