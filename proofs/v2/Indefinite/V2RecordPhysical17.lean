import Indefinite.V2MixedBounds
import Indefinite.V2PassThrough
import Indefinite.V2HaarLemma17

/-!
# Physical mixed-unitary inputs for Lemma 17

The high-regime record isometry of box A passes an incoming flag through.
The physical oracle instead randomizes its flag block and routes it with
probabilities p and 1−p to path 1 and the flag. The coherent query gadget
implements the latter on every call, including a call on a flag created
earlier in the protocol. Box B passes the flag unchanged.

The initial sector split is separate from that per-call operation. The live
branch runs the given physical tree. The two other initial sectors are
bypassed. The manuscript's Bell input is in the live branch. All choices of
hidden gates and perturbations use one protocol with the original schedule.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix QIT MeasureTheory
open Indefinite.V2
open scoped ComplexOrder MatrixOrder Kronecker

namespace Indefinite.LApp.Haar

noncomputable section

variable {k D q : ℕ} [NeZero D] {M : Type} [Fintype M] [DecidableEq M]

/-- The deterministic preprocessing of an alternating protocol for the high regime. -/
def recordProtocol17 (S : TC.Sectors k D) (P : V2.Protocol D) : V2.Protocol D :=
  bypassProtocol S (wrapProtocol (highCoherentGadget S) (CoherentGadget.id D) P)

/-- Exact physical channel and input sector law throughout the bias interval. -/
def PhysicalOracleLaw17 (S : TC.Sectors k D) (P : V2.Protocol D)
    (T : Simulator D q M) (p : ℝ) : Prop :=
  ∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1)
    (H Y : LC.PIdx k) (θ : LC.Theta2 k),
    let A := highActiveBoxA S p hp τ hτ H Y θ
    let B := highBoxB S θ
    MixedPair A B ∧
    RealizesActive S (.fromZero p hp)
      (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)) ρ) A ∧
    RealizesActive S .pass
      (fun ρ => MatrixMap.ofKraus (TC.krausOf (LC.boxB2 S θ)) ρ) B ∧
    (recordProtocol17 S P).channel
        (TC.krausOf (LC.boxA2 S p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) =
      ICO.InstrumentCompression.adaptiveChannel (sectorSplitInstr S)
        ![T.channel (A.prod (Channel.idChannel M)) (B.prod (Channel.idChannel M)),
          Channel.idChannel _, Channel.idChannel _]

/-- The channel identity uses no accuracy hypothesis. The explicit range of p
excludes the no-diversion endpoint where the incoming flag must pass through. -/
theorem physical17_oracleLaw (S : TC.Sectors k D) {P : V2.Protocol D}
    {T : Simulator D q M} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hImpl : P.Implements T) :
    p ∈ Set.Icc (0 : ℝ) 1 ∧ PhysicalOracleLaw17 S P T p := by
  refine ⟨⟨hp0.le, hp1⟩, ?_⟩
  intro hp τ hτ H Y θ A B
  have hA := highActiveBoxA_realizes S p hp τ hτ H Y θ
  rw [show highPolicy p hp = .fromZero p hp from if_neg hp0.ne'] at hA
  have hB := highBoxB_realizes S θ
  refine ⟨⟨hA.1, hB.1⟩, hA, hB, ?_⟩
  let GA := highCoherentGadget S
  let GB := CoherentGadget.id D
  have hEA : A.map = MatrixMap.ofKraus (GA.wrapKraus (TC.krausOf (LC.boxA2 S p τ H Y θ))) := by
    rw [← highCoherentGadget_wrapIso_map S hp hp0.ne' hτ H Y θ]
    exact congrArg MatrixMap.ofKraus (GA.krausOf_wrapIso _)
  have hEB : B.map = MatrixMap.ofKraus (GB.wrapKraus (TC.krausOf (LC.boxB2 S θ))) := by
    change (highBoxB S θ).map = _
    rw [highBoxB_map, ← id_wrapIso_map (LC.boxB2 S θ)]
    exact congrArg MatrixMap.ofKraus (GB.krausOf_wrapIso _)
  rw [recordProtocol17, bypassProtocol_channel, wrapProtocol_channel, hImpl.channel_eq]
  congr 1
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    have hA' : ICO.AllChannelDilation.oracleChannel (M := M)
        (GA.wrapKraus (TC.krausOf (LC.boxA2 S p τ H Y θ)))
        (GA.wrapKraus_complete _ (TC.krausOf_complete (LC.boxA2_iso S hp hτ H Y θ))) =
        A.prod (Channel.idChannel M) :=
      (TC.channel_ext (TC.prod_id_map_ofKraus M hEA)).symm
    have hB' : ICO.AllChannelDilation.oracleChannel (M := M)
        (GB.wrapKraus (TC.krausOf (LC.boxB2 S θ)))
        (GB.wrapKraus_complete _ (TC.krausOf_complete (LC.boxB2_iso S θ))) =
        B.prod (Channel.idChannel M) :=
      (TC.channel_ext (TC.prod_id_map_ofKraus M hEB)).symm
    rw [hA', hB']
  · rfl
  · rfl


/-- The same wrapper preserves the schedule and transfers the accuracy premise
for all biases and for the auxiliary convex combination used to bound mark counts. -/
theorem physical17_protocol (S : TC.Sectors k D) {P : V2.Protocol D}
    {T : Simulator D q M} {p : ℝ} {m : ℕ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hAlt : P.Alternating m) (hImpl : P.Implements T) :
    (recordProtocol17 S P).Alternating m ∧ PhysicalOracleLaw17 S P T p ∧
      ∀ ε : ℝ, AccurateOn T MixedPair ε → TC.ErrLEOnFam2 (recordProtocol17 S P) S p ε :=
  ⟨hAlt, (physical17_oracleLaw S hp0 hp1 hImpl).2,
    fun _ hAcc => errLEOnFam2_highWrap S hp0 hImpl hAcc⟩

open scoped Matrix.Norms.Elementwise
attribute [local instance] coeffContinuousENorm

/-- **Lemma 17 with the physical mixed-unitary promise.** For an adaptive
tree of at most m calls, choose a single alternating implementation with m
slots per box. Its record protocol follows the very same schedule and has
the physical channel law above. The common Haar test is evaluated on that
record protocol. Only the score and norm conclusion uses small error. -/
theorem lemma17_physical :
    ∃ n₀ : ℕ, ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₀ ≤ 2 ^ k →
    ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
    ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M] (T : Simulator D q M), q ≤ m →
      let S := TC.Sectors.std hD
      let p := lemma10Consts.δ / b ^ 2
      let a := lemma10Consts.lam / (b * 2 ^ k)
      ∃ P : V2.Protocol D,
        let Q := recordProtocol17 S P
        P.Alternating m ∧ P.Implements T ∧ Q.Alternating m ∧
        p ∈ Set.Ioc (0 : ℝ) 1 ∧ PhysicalOracleLaw17 S P T p ∧
        ∀ ε : ℝ, AccurateOn T MixedPair ε →
          TC.ErrLEOnFam2 Q S p ε ∧
          (ε ≤ lemma10C0 / b ^ 3 →
            ∀ i₀ : TC.Dat k,
              let x := tests Q S a i₀
              Integrable (kernel Q S a) (Measure.pi (fun _ : Fin Q.L × Bool => unitLaw i₀)) ∧
              p / 2 ≤ x.aStar S p ∧
              x.normW S p ≤ lemma10C * Real.sqrt (p * b) ∧
              x.normSecond S p ≤ lemma10C * b ^ ((3 : ℝ) / 2) ∧
              x.normFirst S p ≤ lemma10C * b ^ ((3 : ℝ) / 2)) := by
  obtain ⟨n₀, hmain⟩ := lemma17
  refine ⟨n₀, ?_⟩
  intro k D _ hD hn b m hb hm q M _ _ T hqm S p a
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hb1 : 1 ≤ b := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hb
  have hp0 : 0 < p := div_pos lemma10Consts.δ_pos (pow_pos hb0 2)
  have hp1 : p ≤ 1 :=
    ((div_le_self lemma10Consts.δ_pos.le (one_le_pow₀ hb1)).trans
      lemma10Consts.δ_le_half).trans (by norm_num)
  obtain ⟨P, hAlt, hImpl⟩ := TC.schedule_exists T m hqm
  obtain ⟨hAlt', hLaw, htransfer⟩ := physical17_protocol S hp0 hp1 hAlt hImpl
  refine ⟨P, hAlt, hImpl, hAlt', ⟨hp0, hp1⟩, hLaw, ?_⟩
  intro ε hAcc
  have hErr := htransfer ε hAcc
  exact ⟨hErr, hmain k D hD hn b m hb hm (recordProtocol17 S P) hAlt' ε
    (hErr.nonneg ⟨hp0.le, hp1⟩) hErr⟩

end

end Indefinite.LApp.Haar
