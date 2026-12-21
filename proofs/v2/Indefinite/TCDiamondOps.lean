import Indefinite.TCKraus
import ICO.DiamondPreprocessing

/-!
# Tier C shared layer: diamond-distance operations (`TCDiamondOps`)

Master plan Tier C outline, Part 5.1, row `TCDiamondOps`: "`diamond_postcompose_le`,
`traceNorm_embed_le`, `td_le_diamond_of_embedding`, `prod_comp_id`, unitary pre/post invariance;
channel-level `expect_close` and `proj_mass_le`; `fullSwitch_relabel : SW[B,A] = X_C∘SW[A,B]∘X_C`".
Resolutions R10 (the channel-level part of the error interface [F0] and the switch relabelling
live here; the protocol-level versions, [F3] and `Family` are in `LCErrorTests`) and R17 (one
shared module for the diamond operations; `UBProjection` keeps the projection lemma and the
pure-state reduction); requirement X19 and gap P50.  Source plans: lower-bound outline §5.3,
entry `LCDiamondOps` (E8 of §2.A: post-composition and the reference embedding; used by C21/C7,
C52, C56 and C54 / FL-11), and lower-bound appendix outline, [F0] and E13 (data processing for
[F0] and for the box relabelling of [S5]).
Consumers: `TCProtocol`, `LCErrorTests`, `LCGadget`, `LCSmallDim`, `UBProjection`, `LAppQubitPair`.

Paper.  The error of a simulation is the half diamond distance
`sup_{A,B} ½‖QC[A,B] − SW[A,B]‖_◇` (Section 1, `intro.tex`); QIT's `Channel.diamondTraceDistance`
is this half distance, with the reference equal to the input.  In the completion of the lower
bound (`force.tex`, `sec:completion`) "the encoding and final decoding cannot increase diamond
distance" (`diamond_sandwich_le`), and for bounded `d` Proposition 8 (`bit.tex`, `prop:qubit`),
a trace distance with a qubit reference, becomes a bound on the diamond error by embedding the
reference (`td_le_diamond_of_embedding`).  The proof of Proposition 8 and the error tests of the
lower bound use projections with ideal probability zero and bounded observables, possibly after
conditioning on the reference ([F0]: `proj_mass_le`, `expect_close`).  "After possibly exchanging
the boxes" (`lower.tex`, Lemma `lem:backward`; `force.tex`), the renaming of the boxes in
`unequal.tex` and the case `M_A > M_B` of Theorem 6 (master plan, Part 2, O1) use
`SW[B,A] = X_C ∘ SW[A,B] ∘ X_C` (`fullSwitch_relabel`, `diamond_relabel`).

## Conventions

* `Ψ.comp Φ` applies `Φ` first; `Φ.prod (Channel.idChannel r)` is `Φ ⊗ id_r`.  The diamond
  distance of channels out of `a` needs `[Nonempty a]`.
* `‖O‖` for a matrix is the L2 operator norm (`open scoped Matrix.Norms.L2Operator`, as in
  `TCOpNorm`); `≤` on matrices is the Loewner order (`MatrixOrder`); `traceNorm` is QIT's trace
  norm.  Effects, projections and observables on output ⊗ reference are written on the left:
  `(E * ρ.matrix).trace`.
* `X_C = controlX d` acts on `Fin 2 × Fin d` (control first).  It is entrywise the matrix
  `ctrlX d` of the Proposition 8 blueprint (`QCBell`).

## Contents

* Basic facts: `diamond_nonneg`, `diamond_le_one`, `diamond_self`, `diamond_comm`,
  `diamond_triangle`.
* Data processing (E8): `prod_comp_id`, `diamond_postcompose_le`,
  `diamond_precompose_le_of_embedding` (ICO), `diamond_sandwich_le`; unitary invariance
  `diamond_unitary_conj`, `diamond_precompose_unitary`, `diamond_postcompose_unitary`.
* Reference embedding (E8, P50): `traceNorm_embed_le`, `traceNorm_embed_eq`,
  `td_le_diamond_of_embedding`.
* Relabelling the boxes ([S5], O1): `controlX` with `controlX_apply`, `controlX_mul_apply`,
  `mul_controlX_apply`, `controlX_conjTranspose`, `controlX_mul_self`, `controlX_isometry`,
  `controlX_mem_unitaryGroup`, `controlX_conj_switchKrausFull`; `controlXChannel` with
  `controlXChannel_eq`, `controlXChannel_apply`, `controlXChannel_comp_self`;
  `fullSwitch_relabel`, `diamond_controlX_conj`, `diamond_relabel`.
* Channel-level error tests ([F0], C21): `effect_gap_le_td`, `norm_trace_sub_le_td` (states);
  `expect_close`, `effect_mass_le`, `proj_mass_le` (outputs of `Φ ⊗ id_r` and `Ψ ⊗ id_r` on a
  state, for a reference `r ↪ a`).  Matrix helpers in `TCDiamondOpsAux`: `norm_trace_mul_le`,
  `proj_nonneg`, `proj_le_one`; for the proofs, `le_one_of_opNorm_le_one`, `opNorm_one_le`,
  `opNorm_le_one_of_isometry`, `conjTranspose_mul_self_le_one`,
  `norm_trace_mul_le_of_opNorm_le_one`, `traceNorm_mul_mul_le` (`‖A Y B‖₁ ≤ ‖Y‖₁` for
  contractions, from QIT's variational characterization of the trace norm), `one_kron_isometry`,
  `conj_sub`.

## Proof notes

* Unitary invariance: `≤` is data processing; `≥` undoes the conjugation with `Uᴴ`, `Vᴴ`
  (`U Uᴴ = 1` for square `U`).
* Trace norm under `X ↦ V X Vᴴ`: `‖V X Vᴴ‖₁ = |Tr(V X Vᴴ W)| = |Tr(X · Vᴴ W V)| ≤ ‖X‖₁` for the
  attaining unitary `W`, and `X = Vᴴ (V X Vᴴ) V` for the converse.
* Reference embedding: with the isometry `J = 1 ⊗ W` of `r ↪ a` (ICO `MemoryEmbedding.embedding`),
  the outputs on `J ω Jᴴ` are `J ρ_Φ Jᴴ`, `J ρ_Ψ Jᴴ` (`prod_id_map_conj_reference`), at the same
  trace distance.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix QIT
open ICO.EmbeddingChannels (krausChannel)

namespace Indefinite.TC

noncomputable section

/-! ### Basic facts about the diamond distance -/

section Basic

variable {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]

theorem diamond_nonneg (X Y : Channel a b) : 0 ≤ X.diamondTraceDistance Y :=
  (State.normalizedTraceDistance_nonneg _ _).trans (SimulationEdgesAux.input_le_diamond X Y
    (Classical.basisState (Classical.choice (inferInstance : Nonempty (a × a)))))

theorem diamond_le_one (X Y : Channel a b) : X.diamondTraceDistance Y ≤ 1 :=
  Channel.diamondTraceDistance_le_of_inputReferenceBound fun _ =>
    SimulationEdgesAux.state_dist_le_one _ _

theorem diamond_self (X : Channel a b) : X.diamondTraceDistance X = 0 :=
  le_antisymm
    (Channel.diamondTraceDistance_le_of_inputReferenceBound fun _ =>
      (State.normalizedTraceDistance_self _).le)
    (diamond_nonneg X X)

theorem diamond_comm (X Y : Channel a b) :
    X.diamondTraceDistance Y = Y.diamondTraceDistance X :=
  le_antisymm
    (Channel.diamondTraceDistance_le_of_inputReferenceBound fun ω =>
      (State.normalizedTraceDistance_comm _ _).trans_le
        (SimulationEdgesAux.input_le_diamond Y X ω))
    (Channel.diamondTraceDistance_le_of_inputReferenceBound fun ω =>
      (State.normalizedTraceDistance_comm _ _).trans_le
        (SimulationEdgesAux.input_le_diamond X Y ω))

theorem diamond_triangle (X Y Z : Channel a b) :
    X.diamondTraceDistance Z ≤ X.diamondTraceDistance Y + Y.diamondTraceDistance Z :=
  Channel.diamondTraceDistance_le_of_inputReferenceBound fun ω =>
    (State.normalizedTraceDistance_triangle _ ((Y.prod (Channel.idChannel a)).applyState ω)
      _).trans
      (add_le_add (SimulationEdgesAux.input_le_diamond X Y ω)
        (SimulationEdgesAux.input_le_diamond Y Z ω))

end Basic

/-! ### Data processing (E8) -/

section DataProcessing

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

/-- `(D ∘ X) ⊗ id_r = (D ⊗ id_r) ∘ (X ⊗ id_r)`. -/
theorem prod_comp_id (r : Type) [Fintype r] [DecidableEq r] (Dc : Channel b c)
    (X : Channel a b) :
    (Dc.comp X).prod (Channel.idChannel r) =
      (Dc.prod (Channel.idChannel r)).comp (X.prod (Channel.idChannel r)) := by
  apply channel_ext
  apply LinearMap.ext
  intro Y
  change MatrixMap.kron (Dc.map.comp X.map) (Channel.idChannel r).map Y =
    MatrixMap.kron Dc.map (Channel.idChannel r).map
      (MatrixMap.kron X.map (Channel.idChannel r).map Y)
  rw [MatrixMap.kron_comp_apply_general, ICO.DiamondPreprocessing.identity_map, LinearMap.id_comp]

/-- **Post-processing** cannot increase the diamond distance: `◇(D ∘ X, D ∘ Y) ≤ ◇(X, Y)`
(E8; the proof mirrors ICO's `DiamondPreprocessing.diamond_precompose_le`). -/
theorem diamond_postcompose_le [Nonempty a] (X Y : Channel a b) (Dc : Channel b c) :
    (Dc.comp X).diamondTraceDistance (Dc.comp Y) ≤ X.diamondTraceDistance Y := by
  apply Channel.diamondTraceDistance_le_of_inputReferenceBound
  intro ω
  rw [prod_comp_id, prod_comp_id, Channel.applyState_comp, Channel.applyState_comp]
  exact (Channel.normalizedTraceDistance_applyState_le _ _ _).trans
    (SimulationEdgesAux.input_le_diamond X Y ω)

/-- **Pre-processing** by any channel `P : a' → a` whose input embeds into its output cannot
increase the diamond distance: `◇(X ∘ P, Y ∘ P) ≤ ◇(X, Y)` (ICO
`DiamondPreprocessing.diamond_precompose_of_embedding`; for `a' = a` take
`Function.Embedding.refl a`). -/
theorem diamond_precompose_le_of_embedding {a' : Type} [Fintype a'] [DecidableEq a']
    [Nonempty a'] [Nonempty a] (e : a' ↪ a) (X Y : Channel a b) (P : Channel a' a) :
    (X.comp P).diamondTraceDistance (Y.comp P) ≤ X.diamondTraceDistance Y :=
  ICO.DiamondPreprocessing.diamond_precompose_of_embedding X Y P e

/-- Encoding and decoding cannot increase the diamond distance:
`◇(Dec ∘ X ∘ Enc, Dec ∘ Y ∘ Enc) ≤ ◇(X, Y)` (C52, C56; `force.tex`, `sec:completion`). -/
theorem diamond_sandwich_le {a' : Type} [Fintype a'] [DecidableEq a'] [Nonempty a'] [Nonempty a]
    (e : a' ↪ a) (X Y : Channel a b) (Enc : Channel a' a) (Dec : Channel b c) :
    (Dec.comp (X.comp Enc)).diamondTraceDistance (Dec.comp (Y.comp Enc)) ≤
      X.diamondTraceDistance Y :=
  (diamond_postcompose_le (X.comp Enc) (Y.comp Enc) Dec).trans
    (diamond_precompose_le_of_embedding e X Y Enc)

/-- Undoing a unitary conjugation: `Uᴴ ∘ (U ∘ X ∘ V) ∘ Vᴴ = X` for square `U`, `V` with
`Uᴴ U = 1` and `Vᴴ V = 1` (hence `U Uᴴ = 1` and `V Vᴴ = 1`). -/
private theorem iso_conj_cancel (U : CMatrix b) (hU : Uᴴ * U = 1) (V : CMatrix a)
    (hV : Vᴴ * V = 1) (hU' : (Uᴴ)ᴴ * Uᴴ = 1) (hV' : (Vᴴ)ᴴ * Vᴴ = 1) (X : Channel a b) :
    (isoChannel Uᴴ hU').comp (((isoChannel U hU).comp (X.comp (isoChannel V hV))).comp
      (isoChannel Vᴴ hV')) = X := by
  have hVV : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  apply channel_ext
  apply LinearMap.ext
  intro M
  simp only [channel_comp_map, LinearMap.comp_apply, isoChannel_apply,
    Matrix.conjTranspose_conjTranspose]
  have h1 : V * (Vᴴ * M * V) * Vᴴ = M := by
    calc V * (Vᴴ * M * V) * Vᴴ = (V * Vᴴ) * M * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
  rw [h1]
  calc Uᴴ * (U * X.map M * Uᴴ) * U = (Uᴴ * U) * X.map M * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
    _ = X.map M := by rw [hU, Matrix.one_mul, Matrix.mul_one]

/-- **Unitary invariance** ([S5], X19): conjugating both channels by the same unitaries before
and after does not change the diamond distance.  The hypotheses `Uᴴ * U = 1` and `Vᴴ * V = 1`
make the square matrices `U` and `V` unitary. -/
theorem diamond_unitary_conj [Nonempty a] (U : CMatrix b) (hU : Uᴴ * U = 1) (V : CMatrix a)
    (hV : Vᴴ * V = 1) (X Y : Channel a b) :
    ((isoChannel U hU).comp (X.comp (isoChannel V hV))).diamondTraceDistance
        ((isoChannel U hU).comp (Y.comp (isoChannel V hV))) =
      X.diamondTraceDistance Y := by
  have hU' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU
  have hV' : (Vᴴ)ᴴ * Vᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hV
  refine le_antisymm ?_ ?_
  · exact (diamond_postcompose_le (X.comp (isoChannel V hV)) (Y.comp (isoChannel V hV))
      (isoChannel U hU)).trans
      (diamond_precompose_le_of_embedding (Function.Embedding.refl a) X Y (isoChannel V hV))
  · have h := diamond_sandwich_le (Function.Embedding.refl a)
      ((isoChannel U hU).comp (X.comp (isoChannel V hV)))
      ((isoChannel U hU).comp (Y.comp (isoChannel V hV))) (isoChannel Vᴴ hV')
      (isoChannel Uᴴ hU')
    rwa [iso_conj_cancel U hU V hV hU' hV' X, iso_conj_cancel U hU V hV hU' hV' Y] at h

/-- Unitary pre-processing does not change the diamond distance. -/
theorem diamond_precompose_unitary [Nonempty a] (V : CMatrix a) (hV : Vᴴ * V = 1)
    (X Y : Channel a b) :
    (X.comp (isoChannel V hV)).diamondTraceDistance (Y.comp (isoChannel V hV)) =
      X.diamondTraceDistance Y := by
  have h := diamond_unitary_conj 1 (by simp) V hV X Y
  rwa [isoChannel_one, idChannel_comp, idChannel_comp] at h

/-- Unitary post-processing does not change the diamond distance. -/
theorem diamond_postcompose_unitary [Nonempty a] (U : CMatrix b) (hU : Uᴴ * U = 1)
    (X Y : Channel a b) :
    ((isoChannel U hU).comp X).diamondTraceDistance ((isoChannel U hU).comp Y) =
      X.diamondTraceDistance Y := by
  have h := diamond_unitary_conj U hU 1 (by simp) X Y
  rwa [isoChannel_one, comp_idChannel, comp_idChannel] at h

end DataProcessing

/-! ### Operator-norm and trace-norm helpers

`|Tr(M K)| ≤ ‖M‖₁` for every contraction `K` (QIT's variational bound
`traceNorm_variational_contraction_abs_trace_le`, whose hypothesis `Kᴴ K ≤ 1` follows from
`‖K‖ ≤ 1` by the C⋆-identity), hence `‖A Y B‖₁ ≤ ‖Y‖₁` for contractions `A`, `B`. -/

namespace TCDiamondOpsAux

/-- Square complex matrices with the L2 operator norm form a C⋆-algebra.  This is a local copy
of the scoped instance of `TCOpNormA` (not imported here).  It is an instance only inside the
section `CStar` below (a local attribute), so this module exports no instance on matrices. -/
@[instance_reducible]
noncomputable def l2CStarAlgebraLocal {n : Type*} [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) := ⟨⟩

section CStar

attribute [local instance] l2CStarAlgebraLocal

/-- A positive semidefinite matrix of operator norm at most one lies below the identity. -/
theorem le_one_of_opNorm_le_one {n : Type*} [Fintype n] [DecidableEq n] (A : CMatrix n)
    (h0 : 0 ≤ A) (h : ‖A‖ ≤ 1) : A ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg A h0).mp h

end CStar

/-- `‖1‖ ≤ 1` for the L2 operator norm. -/
theorem opNorm_one_le {n : Type*} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  simpa using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := EuclideanSpace ℂ n))

/-- An isometry has L2 operator norm at most one. -/
theorem opNorm_le_one_of_isometry {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) : ‖V‖ ≤ 1 := by
  have h : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self V, hV]
    exact opNorm_one_le
  nlinarith [norm_nonneg V]

/-- A contraction `‖K‖ ≤ 1` satisfies `Kᴴ K ≤ 1` in the Loewner order. -/
theorem conjTranspose_mul_self_le_one {n : Type*} [Fintype n] [DecidableEq n] {K : CMatrix n}
    (hK : ‖K‖ ≤ 1) : Kᴴ * K ≤ 1 := by
  have h0 : (0 : CMatrix n) ≤ Kᴴ * K :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self K)
  have hn : ‖Kᴴ * K‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    exact mul_le_one₀ hK (norm_nonneg K) hK
  exact le_one_of_opNorm_le_one _ h0 hn

/-- `|Tr(M K)| ≤ ‖M‖₁` for a contraction `K`. -/
theorem norm_trace_mul_le_of_opNorm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (M K : CMatrix n) (hK : ‖K‖ ≤ 1) : ‖(M * K).trace‖ ≤ traceNorm M :=
  traceNorm_variational_contraction_abs_trace_le M K (conjTranspose_mul_self_le_one hK)

/-- `‖A Y B‖₁ ≤ ‖Y‖₁` for contractions `A` and `B`. -/
theorem traceNorm_mul_mul_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (Y : CMatrix n) (B : Matrix n m ℂ) (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) : traceNorm (A * Y * B) ≤ traceNorm Y := by
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace (A * Y * B)
  have hU1 : ‖(U : CMatrix m)‖ ≤ 1 :=
    opNorm_le_one_of_isometry (isometry_of_mem_unitaryGroup U.2)
  have hBU : ‖B * (U : CMatrix m)‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul B (U : CMatrix m)).trans (mul_le_one₀ hB (norm_nonneg _) hU1)
  have hK : ‖B * (U : CMatrix m) * A‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul (B * (U : CMatrix m)) A).trans (mul_le_one₀ hBU (norm_nonneg _) hA)
  have htr : (A * Y * B * (U : CMatrix m)).trace = (Y * (B * (U : CMatrix m) * A)).trace := by
    calc (A * Y * B * (U : CMatrix m)).trace = (A * (Y * B * (U : CMatrix m))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Y * B * (U : CMatrix m) * A).trace := Matrix.trace_mul_comm _ _
      _ = (Y * (B * (U : CMatrix m) * A)).trace := by simp only [Matrix.mul_assoc]
  calc traceNorm (A * Y * B) = ‖(A * Y * B * (U : CMatrix m)).trace‖ := hU.symm
    _ = ‖(Y * (B * (U : CMatrix m) * A)).trace‖ := by rw [htr]
    _ ≤ traceNorm Y := norm_trace_mul_le_of_opNorm_le_one Y _ hK

/-- `1 ⊗ W` is an isometry if `W` is. -/
theorem one_kron_isometry {k m n : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    [Fintype n] [DecidableEq n] {W : Matrix m n ℂ} (hW : Wᴴ * W = 1) :
    ((1 : CMatrix k) ⊗ₖ W)ᴴ * ((1 : CMatrix k) ⊗ₖ W) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hW, Matrix.one_kronecker_one]

/-- `J P Jᴴ − J Q Jᴴ = J (P − Q) Jᴴ`. -/
theorem conj_sub {m n : Type*} [Fintype m] [Fintype n] (J : Matrix m n ℂ) (P Q : CMatrix n) :
    J * P * Jᴴ - J * Q * Jᴴ = J * (P - Q) * Jᴴ := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

end TCDiamondOpsAux

/-! ### The reference embedding (E8, P50, FL-11) -/

section Embedding

/-- An isometric embedding `X ↦ V X Vᴴ` does not increase the trace norm. -/
theorem traceNorm_embed_le {b b' : Type*} [Fintype b] [DecidableEq b] [Fintype b']
    [DecidableEq b'] (V : Matrix b' b ℂ) (hV : Vᴴ * V = 1) (X : CMatrix b) :
    traceNorm (V * X * Vᴴ) ≤ traceNorm X := by
  have hV1 := TCDiamondOpsAux.opNorm_le_one_of_isometry hV
  exact TCDiamondOpsAux.traceNorm_mul_mul_le V X Vᴴ hV1
    ((Matrix.l2_opNorm_conjTranspose V).trans_le hV1)

/-- An isometric embedding `X ↦ V X Vᴴ` preserves the trace norm. -/
theorem traceNorm_embed_eq {b b' : Type*} [Fintype b] [DecidableEq b] [Fintype b']
    [DecidableEq b'] (V : Matrix b' b ℂ) (hV : Vᴴ * V = 1) (X : CMatrix b) :
    traceNorm (V * X * Vᴴ) = traceNorm X := by
  refine le_antisymm (traceNorm_embed_le V hV X) ?_
  have hV1 := TCDiamondOpsAux.opNorm_le_one_of_isometry hV
  have hX : Vᴴ * (V * X * Vᴴ) * V = X := by
    calc Vᴴ * (V * X * Vᴴ) * V = (Vᴴ * V) * X * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  calc traceNorm X = traceNorm (Vᴴ * (V * X * Vᴴ) * V) := by rw [hX]
    _ ≤ traceNorm (V * X * Vᴴ) := TCDiamondOpsAux.traceNorm_mul_mul_le Vᴴ (V * X * Vᴴ) V
        ((Matrix.l2_opNorm_conjTranspose V).trans_le hV1) hV1

variable {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype r]
  [DecidableEq r]

/-- **Reference embedding**: if the reference `r` embeds into the input `a`, then on every state
of `a × r` the outputs of `Φ ⊗ id_r` and `Ψ ⊗ id_r` are at trace distance at most the diamond
distance (whose reference is `a`).  For Proposition 8 (`r = Fin 2`, `a = Fin d`, `2 ≤ d`) and the
error tests (`Ref ↪ Fin 2 × Fin D`). -/
theorem td_le_diamond_of_embedding [Nonempty a] (ι : r ↪ a) (Φ Ψ : Channel a b)
    (ω : State (a × r)) :
    ((Φ.prod (Channel.idChannel r)).applyState ω).normalizedTraceDistance
        ((Ψ.prod (Channel.idChannel r)).applyState ω) ≤ Φ.diamondTraceDistance Ψ := by
  -- the isometry `W : r → a` of the embedding, and `1 ⊗ W` on input and output
  obtain ⟨W, hW⟩ : ∃ W : Matrix a r ℂ, Wᴴ * W = 1 :=
    ⟨ICO.MemoryEmbedding.embedding ι, ICO.MemoryEmbedding.embedding_isometry ι⟩
  have hJ := TCDiamondOpsAux.one_kron_isometry (k := a) hW
  have hJb := TCDiamondOpsAux.one_kron_isometry (k := b) hW
  -- the embedded input state on `a × a`
  let ω' : State (a × a) := (isoChannel ((1 : CMatrix a) ⊗ₖ W) hJ).applyState ω
  have hω' : ω'.matrix = ((1 : CMatrix a) ⊗ₖ W) * ω.matrix * ((1 : CMatrix a) ⊗ₖ W)ᴴ :=
    isoChannel_apply ((1 : CMatrix a) ⊗ₖ W) hJ ω.matrix
  -- the outputs on `ω'` are the embedded outputs on `ω`
  have hout : ∀ Θ : Channel a b, ((Θ.prod (Channel.idChannel a)).applyState ω').matrix =
      ((1 : CMatrix b) ⊗ₖ W) * ((Θ.prod (Channel.idChannel r)).applyState ω).matrix *
        ((1 : CMatrix b) ⊗ₖ W)ᴴ := by
    intro Θ
    show (Θ.prod (Channel.idChannel a)).map ω'.matrix = _
    rw [hω']
    exact prod_id_map_conj_reference Θ W ω.matrix
  refine le_trans (le_of_eq ?_) (SimulationEdgesAux.input_le_diamond Φ Ψ ω')
  rw [State.normalizedTraceDistance_eq_matrix, State.normalizedTraceDistance_eq_matrix, hout Φ,
    hout Ψ, normalizedTraceDistance_eq, normalizedTraceDistance_eq,
    traceNormDistance_eq_traceNorm_sub, traceNormDistance_eq_traceNorm_sub,
    TCDiamondOpsAux.conj_sub, traceNorm_embed_eq _ hJb]

end Embedding

/-! ### Relabelling the boxes of the switch ([S5], O1) -/

section Relabel

variable {d : ℕ}

/-- `X_C`: the bit flip of the control, identity on the target (`Fin 2 × Fin d`, control
first). -/
def controlX (d : ℕ) : CMatrix (Fin 2 × Fin d) :=
  Matrix.of fun x y => if x.2 = y.2 ∧ x.1 ≠ y.1 then 1 else 0

theorem controlX_apply (x y : Fin 2 × Fin d) :
    controlX d x y = if x.2 = y.2 ∧ x.1 ≠ y.1 then 1 else 0 :=
  rfl

/-- `X_C` flips the control index of the rows. -/
theorem controlX_mul_apply {n : Type*} (M : Matrix (Fin 2 × Fin d) n ℂ) (c : Fin 2) (s : Fin d)
    (y : n) : (controlX d * M) (c, s) y = M (1 - c, s) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases c <;> simp [controlX_apply, Finset.sum_ite_eq]

/-- `X_C` flips the control index of the columns. -/
theorem mul_controlX_apply {m : Type*} (M : Matrix m (Fin 2 × Fin d) ℂ) (x : m) (c : Fin 2)
    (s : Fin d) : (M * controlX d) x (c, s) = M x (1 - c, s) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases c <;> simp [controlX_apply, Finset.sum_ite_eq']

theorem controlX_conjTranspose : (controlX d)ᴴ = controlX d := by
  ext x y
  simp only [conjTranspose_apply, controlX_apply]
  by_cases h : x.2 = y.2 ∧ x.1 ≠ y.1
  · have h' : y.2 = x.2 ∧ y.1 ≠ x.1 := ⟨h.1.symm, Ne.symm h.2⟩
    rw [if_pos h, if_pos h', star_one]
  · have h' : ¬ (y.2 = x.2 ∧ y.1 ≠ x.1) := fun h'' => h ⟨h''.1.symm, Ne.symm h''.2⟩
    rw [if_neg h, if_neg h', star_zero]

theorem controlX_mul_self : controlX d * controlX d = 1 := by
  ext ⟨c, s⟩ ⟨c', s'⟩
  rw [controlX_mul_apply, controlX_apply, Matrix.one_apply]
  fin_cases c <;> fin_cases c' <;> simp

theorem controlX_isometry (d : ℕ) : (controlX d)ᴴ * controlX d = 1 := by
  rw [controlX_conjTranspose, controlX_mul_self]

theorem controlX_mem_unitaryGroup (d : ℕ) :
    controlX d ∈ Matrix.unitaryGroup (Fin 2 × Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, controlX_conjTranspose,
    controlX_mul_self]

/-- Conjugation by `X_C` exchanges the two branches `|0⟩⟨0| ⊗ B A` and `|1⟩⟨1| ⊗ A B` of a switch
Kraus operator: `X_C S[A,B] X_C = S[B,A]`. -/
theorem controlX_conj_switchKrausFull (A B : CMatrix (Fin d)) :
    controlX d * switchKrausFull A B * controlX d = switchKrausFull B A := by
  ext ⟨c, s⟩ ⟨c', s'⟩
  rw [mul_controlX_apply, controlX_mul_apply]
  fin_cases c <;> fin_cases c' <;> simp [switchKrausFull]

/-- The channel `ρ ↦ X_C ρ X_C`. -/
def controlXChannel (d : ℕ) : Channel (Fin 2 × Fin d) (Fin 2 × Fin d) :=
  isoChannel (controlX d) (controlX_isometry d)

theorem controlXChannel_eq (d : ℕ) :
    controlXChannel d = isoChannel (controlX d) (controlX_isometry d) :=
  rfl

@[simp] theorem controlXChannel_apply (X : CMatrix (Fin 2 × Fin d)) :
    (controlXChannel d).map X = controlX d * X * controlX d := by
  rw [controlXChannel_eq, isoChannel_apply, controlX_conjTranspose]

theorem controlXChannel_comp_self (d : ℕ) :
    (controlXChannel d).comp (controlXChannel d) = Channel.idChannel (Fin 2 × Fin d) :=
  channel_ext (LinearMap.ext fun X => by
    rw [channel_comp_map, LinearMap.comp_apply, controlXChannel_apply, controlXChannel_apply,
      idChannel_map_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, controlX_mul_self,
      Matrix.one_mul, Matrix.mul_assoc, controlX_mul_self, Matrix.mul_one])

/-- **Box relabelling**: `SW[B,A] = X_C ∘ SW[A,B] ∘ X_C` (the Kraus index `I × J` of the right
side is reindexed by `Equiv.prodComm`). -/
theorem fullSwitch_relabel {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : I → CMatrix (Fin d)) (B : J → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1)
    (hB : ∑ j, (B j)ᴴ * B j = 1) :
    fullSwitchChannel B A hB hA =
      (controlXChannel d).comp ((fullSwitchChannel A B hA hB).comp (controlXChannel d)) := by
  apply channel_ext
  have h1 : ((fullSwitchChannel A B hA hB).comp (controlXChannel d)).map =
      MatrixMap.ofKraus (fun k : I × J => switchKrausFull (A k.1) (B k.2) * controlX d) :=
    comp_isoChannel_map (Φ := fullSwitchChannel A B hA hB)
      (K := fun k : I × J => switchKrausFull (A k.1) (B k.2)) rfl (controlX d)
      (controlX_isometry d)
  have h2 : ((controlXChannel d).comp
      ((fullSwitchChannel A B hA hB).comp (controlXChannel d))).map =
      MatrixMap.ofKraus
        (fun k : I × J => controlX d * (switchKrausFull (A k.1) (B k.2) * controlX d)) :=
    isoChannel_comp_map h1 (controlX d) (controlX_isometry d)
  rw [h2]
  simp_rw [← Matrix.mul_assoc, controlX_conj_switchKrausFull]
  exact (ofKraus_equiv (Equiv.prodComm I J)
    (fun k : J × I => switchKrausFull (B k.1) (A k.2))).symm

/-- `◇(X_C ∘ X ∘ X_C, X_C ∘ Y ∘ X_C) = ◇(X, Y)`. -/
theorem diamond_controlX_conj [NeZero d] (X Y : Channel (Fin 2 × Fin d) (Fin 2 × Fin d)) :
    ((controlXChannel d).comp (X.comp (controlXChannel d))).diamondTraceDistance
        ((controlXChannel d).comp (Y.comp (controlXChannel d))) =
      X.diamondTraceDistance Y :=
  diamond_unitary_conj (controlX d) (controlX_isometry d) (controlX d) (controlX_isometry d) X Y

/-- **Box relabelling of the error**: `◇(X_C ∘ X ∘ X_C, SW[A,B]) = ◇(X, SW[B,A])` (for
`TCProtocol.relabel` and LApp's `simulationError_swapBoxes`). -/
theorem diamond_relabel [NeZero d] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (X : Channel (Fin 2 × Fin d) (Fin 2 × Fin d)) (A : I → CMatrix (Fin d))
    (B : J → CMatrix (Fin d)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ((controlXChannel d).comp (X.comp (controlXChannel d))).diamondTraceDistance
        (fullSwitchChannel A B hA hB) =
      X.diamondTraceDistance (fullSwitchChannel B A hB hA) := by
  rw [fullSwitch_relabel B A hB hA, diamond_controlX_conj]

end Relabel

/-! ### Channel-level error tests ([F0], C21) -/

namespace TCDiamondOpsAux

/-- `|Tr(O X)| ≤ ‖O‖ ‖X‖₁` (`‖O‖` the L2 operator norm). -/
theorem norm_trace_mul_le {n : Type*} [Fintype n] [DecidableEq n] (O X : CMatrix n) :
    ‖(O * X).trace‖ ≤ ‖O‖ * traceNorm X := by
  rcases (norm_nonneg O).eq_or_lt with h0 | hpos
  · have hO : O = 0 := norm_eq_zero.mp h0.symm
    subst hO
    simp
  · -- normalize `O` to a contraction `K = ‖O‖⁻¹ O`
    have hc : ‖((‖O‖⁻¹ : ℝ) : ℂ)‖ = ‖O‖⁻¹ := Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le)
    have hKn : ‖((‖O‖⁻¹ : ℝ) : ℂ) • O‖ = 1 := by
      rw [norm_smul, hc, inv_mul_cancel₀ hpos.ne']
    have h := norm_trace_mul_le_of_opNorm_le_one X _ hKn.le
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm X O, smul_eq_mul, norm_mul,
      hc] at h
    calc ‖(O * X).trace‖ = ‖O‖ * (‖O‖⁻¹ * ‖(O * X).trace‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ ‖O‖ * traceNorm X := mul_le_mul_of_nonneg_left h hpos.le

/-- An orthogonal projection is positive. -/
theorem proj_nonneg {n : Type*} [Fintype n] [DecidableEq n] {P : CMatrix n}
    (hP : P.IsHermitian) (hPP : P * P = P) : 0 ≤ P := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rw [hP.eq, hPP] at h
  exact h.nonneg

/-- An orthogonal projection is at most the identity. -/
theorem proj_le_one {n : Type*} [Fintype n] [DecidableEq n] {P : CMatrix n}
    (hP : P.IsHermitian) (hPP : P * P = P) : P ≤ 1 := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have h1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hPP]
    simp
  rw [h1] at h
  exact Matrix.le_iff.mpr h

end TCDiamondOpsAux

section ErrorTests

variable {a : Type} [Fintype a] [DecidableEq a]

/-- For an effect `0 ≤ E ≤ 1`: `Tr(E ρ) − Tr(E σ) ≤ TD(ρ, σ)`. -/
theorem effect_gap_le_td (ρ σ : State a) (E : CMatrix a) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    (E * ρ.matrix).trace.re - (E * σ.matrix).trace.re ≤ ρ.normalizedTraceDistance σ := by
  have h := SimulationEdgesAux.accept_gap ρ σ E (Matrix.nonneg_iff_posSemidef.mp hE0) hE1
  rwa [Matrix.trace_mul_comm ρ.matrix E, Matrix.trace_mul_comm σ.matrix E] at h

/-- `|Tr(O ρ) − Tr(O σ)| ≤ 2 ‖O‖ TD(ρ, σ)`. -/
theorem norm_trace_sub_le_td (ρ σ : State a) (O : CMatrix a) :
    ‖(O * ρ.matrix).trace - (O * σ.matrix).trace‖ ≤ 2 * ‖O‖ * ρ.normalizedTraceDistance σ := by
  have h := TCDiamondOpsAux.norm_trace_mul_le O (ρ.matrix - σ.matrix)
  rw [Matrix.mul_sub, Matrix.trace_sub] at h
  rw [State.normalizedTraceDistance_eq_matrix, normalizedTraceDistance_eq,
    traceNormDistance_eq_traceNorm_sub]
  linarith

variable {b r : Type} [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]

/-- **[F0], observables**: if `◇(Φ, Ψ) ≤ ε`, then for every state `ω` of input ⊗ reference
(with the reference embedded in the input) and every observable `O` on output ⊗ reference,
`|Tr(O ρ_Φ) − Tr(O ρ_Ψ)| ≤ 2 ‖O‖ ε`, where `ρ_Φ = (Φ ⊗ id_r)(ω)`. -/
theorem expect_close [Nonempty a] (ι : r ↪ a) (Φ Ψ : Channel a b) (ω : State (a × r)) {ε : ℝ}
    (hε : Φ.diamondTraceDistance Ψ ≤ ε) (O : CMatrix (b × r)) :
    ‖(O * ((Φ.prod (Channel.idChannel r)).applyState ω).matrix).trace -
        (O * ((Ψ.prod (Channel.idChannel r)).applyState ω).matrix).trace‖ ≤ 2 * ‖O‖ * ε :=
  (norm_trace_sub_le_td ((Φ.prod (Channel.idChannel r)).applyState ω)
      ((Ψ.prod (Channel.idChannel r)).applyState ω) O).trans
    (mul_le_mul_of_nonneg_left ((td_le_diamond_of_embedding ι Φ Ψ ω).trans hε) (by positivity))

/-- **[F0], effects**: `Tr(E ρ_Φ) ≤ ε + Tr(E ρ_Ψ)` for `0 ≤ E ≤ 1`. -/
theorem effect_mass_le [Nonempty a] (ι : r ↪ a) (Φ Ψ : Channel a b) (ω : State (a × r))
    {ε : ℝ} (hε : Φ.diamondTraceDistance Ψ ≤ ε) (E : CMatrix (b × r)) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 1) :
    (E * ((Φ.prod (Channel.idChannel r)).applyState ω).matrix).trace.re ≤
      ε + (E * ((Ψ.prod (Channel.idChannel r)).applyState ω).matrix).trace.re := by
  have h := (effect_gap_le_td ((Φ.prod (Channel.idChannel r)).applyState ω)
    ((Ψ.prod (Channel.idChannel r)).applyState ω) E hE0 hE1).trans
    ((td_le_diamond_of_embedding ι Φ Ψ ω).trans hε)
  linarith

/-- **[F0], projections**: `Tr(P ρ_Φ) ≤ ε + Tr(P ρ_Ψ)` for an orthogonal projection `P`; with
ideal probability `Tr(P ρ_Ψ) = 0` the test passes with probability at most `ε`. -/
theorem proj_mass_le [Nonempty a] (ι : r ↪ a) (Φ Ψ : Channel a b) (ω : State (a × r)) {ε : ℝ}
    (hε : Φ.diamondTraceDistance Ψ ≤ ε) (P : CMatrix (b × r)) (hP : P.IsHermitian)
    (hPP : P * P = P) :
    (P * ((Φ.prod (Channel.idChannel r)).applyState ω).matrix).trace.re ≤
      ε + (P * ((Ψ.prod (Channel.idChannel r)).applyState ω).matrix).trace.re :=
  effect_mass_le ι Φ Ψ ω hε P (TCDiamondOpsAux.proj_nonneg hP hPP)
    (TCDiamondOpsAux.proj_le_one hP hPP)

end ErrorTests

end

end Indefinite.TC
