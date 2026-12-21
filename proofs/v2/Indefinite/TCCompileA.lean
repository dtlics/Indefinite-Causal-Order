import Indefinite.TCCompileTag
import Indefinite.TCProtocol

/-!
# Uniformizing word-indexed protocols (`TCCompileA`)

Tier C shared module, wave 2: the first part of the master-plan row `TCCompile`
(Tier C outline, Part 5.1), split off so that each file stays within its line budget.
Tier C imports: `TCCompileTag` (word-indexed protocols `SeqProtocol`, module `TCCompileTagA`,
whose memory `P.Mem t` changes from slot to slot and whose steps are isometries) and
`TCProtocol` (the fixed-memory protocols `Protocol` of master plan 3.3, with unitary steps).
ICO: `MemoryEmbedding` (`queryEmbedding`, `queryRetraction`), `AllChannelPadding`
(`embedded_oracle`), `ClassicalDilation` (`channelIsometry`).  Consumer: `TCCompile`.

**Paper.**  Section 1 (`sections/intro.tex`, before the notation): `q` adaptive calls become
fixed rounds of calls, and the circuit is purified by keeping all measurement outcomes.  After
the compiler of `TCCompileTag`, the memory still grows from slot to slot; this module puts all
the memories into one register and makes every step between two calls unitary, as the model of
`TCProtocol` requires.

**Plan.**  lower-bound outline C14 step 4 (`uniformize`: `LinearIsometry.extend` for `mid j`,
`post` as in D4) and step 6 (the channel is unchanged); master plan 3.3 ("`TCCompile` turns
isometric steps into unitaries").

## Construction

For `P : SeqProtocol (Fin D) In Out σ` with `L = σ.length`:
* the uniform memory `UniformMem P = Σ t : Fin (L + 1), P.Mem t`, with the isometries
  `embIso t = 1 ⊗ ι_t : Fin D × P.Mem t → Fin D × UniformMem P` (ICO `queryEmbedding`);
* `pre = embIso 0 * P.pre`;
* `mid j = blockUnitary (embIso j) (embIso (j + 1)) (P.mid j)`, a unitary with
  `mid j * embIso j = embIso (j + 1) * P.mid j` (`uniformMid_mul_embIso`);
* `post` the Stinespring isometry (ICO `channelIsometry`) of `P.postChannel ∘ R_L`, where `R_L`
  is ICO's retraction `queryRetraction` onto the block `L`; its junk is
  `(Fin D × UniformMem P) × Out`.

Then `P.uniformize.word = σ` and `P.uniformize.channel A B hA hB = P.channel A B hA hB`
(`uniformize_word`, `uniformize_channel`).

## Deviations from the plans

* **Unitary `mid` without `LinearIsometry.extend`.**  The plans extend the isometry
  `embIso (j + 1) * P.mid j` from the range of `embIso j` to a unitary with Mathlib's
  `LinearIsometry.extend`.  Here the unitary is explicit:
  `blockUnitary E F M = R + Rᴴ + (1 - E Eᴴ - R Rᴴ)` with `R = F M Eᴴ` (`TCCompileAux`).  It
  needs only isometries `E`, `F`, `M` with `Eᴴ F = 0`, which holds because `embIso j` and
  `embIso (j + 1)` land in different blocks of the uniform memory; no dimension count is used.
* **`post`** is a Stinespring isometry of a channel (no explicit Kraus bookkeeping); the base
  points of the retraction need `[NeZero D]` and `[Nonempty In]` (then every memory is
  nonempty, `SeqProtocol.nonempty_mem`).

## Contents

* `TCCompileAux.blockUnitary`, `blockUnitary_mul`, `blockUnitary_mem_unitaryGroup`.
* `SeqProtocol.UniformMem`, `memEmb`, `embIso`, `embIso_isometry`,
  `embIso_conjTranspose_mul_embIso` (different blocks are orthogonal),
  `oracleChannel_comp_embIso` (the oracle commutes with the embedding).
* `uniformMid`, `uniformMid_mem_unitaryGroup`, `uniformMid_mul_embIso`; `uniformPost`,
  `uniformPost_isometry`, `dilChannel_uniformPost_comp`.
* **`SeqProtocol.uniformize`** (LC `uniformize`) with `uniformize_L`, `uniformize_pattern`,
  `uniformize_pre`, `uniformize_mid`, `uniformize_post`, `uniformize_word`,
  `uniformize_prefixChannel` and **`uniformize_channel`**.

## Proof route

* `blockUnitary_mem_unitaryGroup`: `Matrix.mem_unitaryGroup_iff'`.  With `P = E Eᴴ`,
  `Q = R Rᴴ = F M Mᴴ Fᴴ`, `C = 1 - P - Q`: `U` is Hermitian, `Rᴴ R = P`, `R R = 0`,
  `P Q = Q P = 0`, `R P = R`, `Q R = R`, `P R = R Q = 0` (use `Fᴴ E = (Eᴴ F)ᴴ = 0`), hence
  `R C = C R = 0` and `C² = C`, so `Uᴴ U = U U = Q + P + C = 1`.
* `embIso_conjTranspose_mul_embIso`: entrywise (`Matrix.mul_apply`,
  `Matrix.conjTranspose_apply`, `Matrix.kroneckerMap_apply`, `ICO.MemoryEmbedding.embedding`):
  a summand needs `u = ⟨s, m⟩` and `u = ⟨t, m'⟩` at once, impossible for `s ≠ t`
  (`Sigma.mk.inj_iff`, `Fin.ext_iff`).
* `uniformize_prefixChannel`: induction on `t`.  `t = 0`: `Protocol.prefixChannel_zero`,
  `idChannel_comp` (`TCFitTreeMap`), `isoChannel_comp_isoChannel`,
  `SeqProtocol.prefixChannel_zero`, `isoChannel_eq_isometryChannel`.  Step `t + 1 ≤ σ.length`:
  `Protocol.prefixChannel_succ`, `channel_comp_assoc`, the induction hypothesis,
  `stepChannel_of_false`/`_true` (case on `σ[t]`; `uniformize_pattern`),
  `oracleChannel_comp_embIso`, `isoChannel_comp_isoChannel`, `uniformMid_mul_embIso`
  (`isoChannel_congr`); on the other side `SeqProtocol.prefixChannel_succ`,
  `slotOracle_of_false`/`_true`, `isoChannel_eq_isometryChannel`.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT

namespace Indefinite.TC

noncomputable section

/-! ### A unitary moving one embedded block onto another -/

namespace TCCompileAux

variable {N A B : Type} [Fintype N] [DecidableEq N] [Fintype A] [Fintype B]

/-- **A unitary `U` with `U * E = F * M`** for isometries `E : A → N`, `F : B → N`, `M : A → B`
whose ranges are orthogonal (`Eᴴ F = 0`): with `R = F M Eᴴ` (a partial isometry from the range
of `E` onto that of `F M`), `U = R + Rᴴ + (1 - E Eᴴ - R Rᴴ)` exchanges the two ranges and is
the identity on the rest (`blockUnitary_mul`, `blockUnitary_mem_unitaryGroup`).  This replaces
the plans' `LinearIsometry.extend`. -/
def blockUnitary (E : Matrix N A ℂ) (F : Matrix N B ℂ) (M : Matrix B A ℂ) : CMatrix N :=
  F * M * Eᴴ + (F * M * Eᴴ)ᴴ + (1 - E * Eᴴ - F * M * Eᴴ * (F * M * Eᴴ)ᴴ)

/-- `blockUnitary E F M` maps the range of `E` as `F * M` does. -/
theorem blockUnitary_mul [DecidableEq A] {E : Matrix N A ℂ} {F : Matrix N B ℂ}
    (M : Matrix B A ℂ) (hE : Eᴴ * E = 1) (hEF : Eᴴ * F = 0) : blockUnitary E F M * E = F * M := by
  have hFE : Fᴴ * E = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hEF
  simp only [blockUnitary, Matrix.add_mul, Matrix.sub_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hE, hFE, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_zero, sub_self, add_zero]

/-- `blockUnitary E F M` is unitary when `E`, `F`, `M` are isometries and `Eᴴ F = 0`. -/
theorem blockUnitary_mem_unitaryGroup [DecidableEq A] [DecidableEq B] {E : Matrix N A ℂ}
    {F : Matrix N B ℂ} {M : Matrix B A ℂ} (hE : Eᴴ * E = 1) (hF : Fᴴ * F = 1) (hM : Mᴴ * M = 1)
    (hEF : Eᴴ * F = 0) : blockUnitary E F M ∈ Matrix.unitaryGroup N ℂ := by
  have hFE : Fᴴ * E = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hEF
  set R : CMatrix N := F * M * Eᴴ
  set P : CMatrix N := E * Eᴴ
  set Q : CMatrix N := R * Rᴴ
  set C : CMatrix N := 1 - P - Q
  have hR_adj : Rᴴ = E * Mᴴ * Fᴴ := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hRR' : R * Rᴴ = Q := rfl
  have hRR : R * R = 0 := by
    simp only [R, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ F, hEF, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  have hR'R' : Rᴴ * Rᴴ = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hRR
  have hR'R : Rᴴ * R = P := by
    rw [hR_adj]
    simp only [R, P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Fᴴ F, hF, Matrix.one_mul, ← Matrix.mul_assoc Mᴴ M, hM, Matrix.one_mul]
  have hPP : P * P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]
  have hRP : R * P = R := by
    simp only [R, P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]
  have hPR : P * R = 0 := by
    simp only [R, P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ F, hEF, Matrix.zero_mul, Matrix.mul_zero]
  have hR'P : Rᴴ * P = 0 := by
    rw [hR_adj]
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Fᴴ E, hFE, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  have hPR' : P * Rᴴ = Rᴴ := by
    rw [hR_adj]
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]
  have hRQ : R * Q = 0 := by
    rw [show R * Q = (R * R) * Rᴴ by simp only [Q, Matrix.mul_assoc], hRR, Matrix.zero_mul]
  have hQR : Q * R = R := by
    rw [show Q * R = R * (Rᴴ * R) by simp only [Q, Matrix.mul_assoc], hR'R, hRP]
  have hR'Q : Rᴴ * Q = Rᴴ := by
    rw [show Rᴴ * Q = (Rᴴ * R) * Rᴴ by simp only [Q, Matrix.mul_assoc], hR'R, hPR']
  have hQR' : Q * Rᴴ = 0 := by
    rw [show Q * Rᴴ = R * (Rᴴ * Rᴴ) by simp only [Q, Matrix.mul_assoc], hR'R', Matrix.mul_zero]
  have hPQ : P * Q = 0 := by
    rw [show P * Q = (P * R) * Rᴴ by simp only [Q, Matrix.mul_assoc], hPR, Matrix.zero_mul]
  have hQP : Q * P = 0 := by
    rw [show Q * P = R * (Rᴴ * P) by simp only [Q, Matrix.mul_assoc], hR'P, Matrix.mul_zero]
  have hQQ : Q * Q = Q := by
    rw [show Q * Q = (Q * R) * Rᴴ by simp only [Q, Matrix.mul_assoc], hQR]
  have hRC : R * C = 0 := by
    simp only [C, Matrix.mul_sub, Matrix.mul_one, hRP, hRQ, sub_self]
  have hCR : C * R = 0 := by
    simp only [C, Matrix.sub_mul, Matrix.one_mul, hPR, hQR, sub_zero, sub_self]
  have hR'C : Rᴴ * C = 0 := by
    simp only [C, Matrix.mul_sub, Matrix.mul_one, hR'P, hR'Q, sub_zero, sub_self]
  have hCR' : C * Rᴴ = 0 := by
    simp only [C, Matrix.sub_mul, Matrix.one_mul, hPR', hQR', sub_self]
  have hCP : C * P = 0 := by
    simp only [C, Matrix.sub_mul, Matrix.one_mul, hPP, hQP, sub_self]
  have hCQ : C * Q = 0 := by
    simp only [C, Matrix.sub_mul, Matrix.one_mul, hPQ, hQQ, sub_zero, sub_self]
  have hCC : C * C = C := by
    calc C * C = C * (1 - P - Q) := rfl
      _ = C - C * P - C * Q := by simp only [Matrix.mul_sub, Matrix.mul_one]
      _ = C := by rw [hCP, hCQ, sub_zero, sub_zero]
  have hU_adj : (R + Rᴴ + C)ᴴ = R + Rᴴ + C := by
    have hP_adj : Pᴴ = P := by
      simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hQ_adj : Qᴴ = Q := by
      simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hC_adj : Cᴴ = C := by
      simp only [C, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_adj, hQ_adj]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, hC_adj, add_comm Rᴴ R]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (R + Rᴴ + C)ᴴ * (R + Rᴴ + C) = 1
  rw [hU_adj]
  calc (R + Rᴴ + C) * (R + Rᴴ + C)
      = P + Q + C := by
        simp only [Matrix.add_mul, Matrix.mul_add, hRR, hRR', hRC, hR'R, hR'R', hR'C, hCR, hCR',
          hCC, zero_add, add_zero]
    _ = P + Q + (1 - P - Q) := rfl
    _ = 1 := by abel

end TCCompileAux

/-! ### The uniform memory -/

namespace SeqProtocol

section Uniform

variable {X In Out : Type} [Fintype X] [DecidableEq X] [Fintype In] [DecidableEq In]
  [Fintype Out] [DecidableEq Out] {σ : List Bool}

/-- **The uniform memory** of a word-indexed protocol: the disjoint union of the memories
`P.Mem t` before the slots `t ≤ σ.length`. -/
abbrev UniformMem (P : SeqProtocol X In Out σ) : Type :=
  Σ t : Fin (σ.length + 1), P.Mem t

/-- The memory before slot `t ≤ σ.length` as the block `t` of the uniform memory. -/
def memEmb (P : SeqProtocol X In Out σ) (t : ℕ) (ht : t ≤ σ.length) :
    P.Mem t ↪ P.UniformMem where
  toFun m := ⟨⟨t, Nat.lt_succ_of_le ht⟩, m⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj h).2

/-- The isometry `1_X ⊗ ι_t : X × P.Mem t → X × UniformMem P` (ICO `queryEmbedding`); it
commutes with every oracle (`oracleChannel_comp_embIso`). -/
def embIso (P : SeqProtocol X In Out σ) (t : ℕ) (ht : t ≤ σ.length) :
    Matrix (X × P.UniformMem) (X × P.Mem t) ℂ :=
  ICO.MemoryEmbedding.queryEmbedding (A := X) (P.memEmb t ht)

theorem embIso_isometry (P : SeqProtocol X In Out σ) (t : ℕ) (ht : t ≤ σ.length) :
    (P.embIso t ht)ᴴ * P.embIso t ht = 1 :=
  ICO.MemoryEmbedding.queryEmbedding_isometry (A := X) (P.memEmb t ht)

/-- Different blocks of the uniform memory are orthogonal. -/
theorem embIso_conjTranspose_mul_embIso (P : SeqProtocol X In Out σ) {s t : ℕ}
    (hs : s ≤ σ.length) (ht : t ≤ σ.length) (hst : s ≠ t) :
    (P.embIso s hs)ᴴ * P.embIso t ht = 0 := by
  have hmem : (ICO.MemoryEmbedding.embedding (P.memEmb s hs))ᴴ *
      ICO.MemoryEmbedding.embedding (P.memEmb t ht) = 0 := by
    ext m m'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ICO.MemoryEmbedding.embedding,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : u = P.memEmb s hs m
    · have h2 : u ≠ P.memEmb t ht m' := by
        intro h2
        exact hst (congrArg (fun p : P.UniformMem => p.1.val) (h1.symm.trans h2))
      simp [h2]
    · simp [h1]
  change ((1 : CMatrix X) ⊗ₖ ICO.MemoryEmbedding.embedding (P.memEmb s hs))ᴴ *
      ((1 : CMatrix X) ⊗ₖ ICO.MemoryEmbedding.embedding (P.memEmb t ht)) = 0
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hmem,
    Matrix.kronecker_zero]

/-- The oracle `U ⊗ 1` on the uniform memory, restricted to the block `t`, is the oracle
`U ⊗ 1` on `P.Mem t` (ICO `AllChannelPadding.embedded_oracle`). -/
theorem oracleChannel_comp_embIso (P : SeqProtocol X In Out σ) (t : ℕ) (ht : t ≤ σ.length)
    {I : Type} [Fintype I] [DecidableEq I] (U : I → CMatrix X) (hU : ∑ i, (U i)ᴴ * U i = 1) :
    (ICO.AllChannelDilation.oracleChannel (M := P.UniformMem) U hU).comp
        (isoChannel (P.embIso t ht) (P.embIso_isometry t ht)) =
      (isoChannel (P.embIso t ht) (P.embIso_isometry t ht)).comp
        (ICO.AllChannelDilation.oracleChannel (M := P.Mem t) U hU) := by
  apply channel_ext
  refine LinearMap.ext fun ρ => ?_
  rw [channel_comp_map, channel_comp_map, LinearMap.comp_apply, LinearMap.comp_apply,
    isoChannel_apply, isoChannel_apply]
  exact ICO.AllChannelPadding.embedded_oracle (P.memEmb t ht) U ρ

/-! ### Unitary steps and the final isometry -/

/-- **The unitary step after slot `j`**: `blockUnitary` for `E = embIso j`,
`F = embIso (j + 1)` and `M = P.mid j`, so that
`uniformMid j * embIso j = embIso (j + 1) * P.mid j` (`uniformMid_mul_embIso`). -/
def uniformMid (P : SeqProtocol X In Out σ) (j : Fin σ.length) : CMatrix (X × P.UniformMem) :=
  TCCompileAux.blockUnitary (P.embIso j.val j.2.le) (P.embIso (j.val + 1) j.2) (P.mid j.val)

theorem uniformMid_mem_unitaryGroup (P : SeqProtocol X In Out σ) (j : Fin σ.length) :
    P.uniformMid j ∈ Matrix.unitaryGroup (X × P.UniformMem) ℂ :=
  TCCompileAux.blockUnitary_mem_unitaryGroup (P.embIso_isometry j.val j.2.le)
    (P.embIso_isometry (j.val + 1) j.2) (P.mid_iso j.val)
    (P.embIso_conjTranspose_mul_embIso (s := j.val) (t := j.val + 1) j.2.le j.2 (by omega))

/-- The unitary step after slot `j` extends `P.mid j`. -/
theorem uniformMid_mul_embIso (P : SeqProtocol X In Out σ) (j : Fin σ.length) :
    P.uniformMid j * P.embIso j.val j.2.le = P.embIso (j.val + 1) j.2 * P.mid j.val :=
  TCCompileAux.blockUnitary_mul (P.mid j.val) (P.embIso_isometry j.val j.2.le)
    (P.embIso_conjTranspose_mul_embIso (s := j.val) (t := j.val + 1) j.2.le j.2 (by omega))

/-- **The final isometry**: the Stinespring isometry (ICO `channelIsometry`) of
`P.postChannel ∘ R_L`, where `R_L` retracts the uniform memory onto its block `L = σ.length`
(ICO `queryRetraction`, base points from `[Nonempty X]` and `SeqProtocol.nonempty_mem`); its
junk is `(X × UniformMem P) × Out`. -/
def uniformPost [Nonempty X] [Nonempty In] (P : SeqProtocol X In Out σ) :
    Matrix (Out × ((X × P.UniformMem) × Out)) (X × P.UniformMem) ℂ :=
  ICO.ClassicalDilation.channelIsometry
    (P.postChannel.comp
      (ICO.MemoryEmbedding.queryRetraction (A := X) (P.memEmb σ.length le_rfl)
        (Classical.arbitrary X) (P.nonempty_mem σ.length).some))

theorem uniformPost_isometry [Nonempty X] [Nonempty In] (P : SeqProtocol X In Out σ) :
    (P.uniformPost)ᴴ * P.uniformPost = 1 :=
  ICO.ClassicalDilation.channelIsometry_complete _

/-- On the block `σ.length`, the final isometry followed by discarding the junk is the
decoding `P.postChannel`. -/
theorem dilChannel_uniformPost_comp [Nonempty X] [Nonempty In] (P : SeqProtocol X In Out σ) :
    (dilChannel P.uniformPost P.uniformPost_isometry).comp
        (isoChannel (P.embIso σ.length le_rfl) (P.embIso_isometry σ.length le_rfl)) =
      P.postChannel := by
  apply channel_ext
  refine LinearMap.ext fun ρ => ?_
  rw [channel_comp_map, LinearMap.comp_apply, isoChannel_apply, dilChannel_apply]
  unfold uniformPost
  rw [ICO.ClassicalDilation.channelIsometry_output, channel_comp_map, LinearMap.comp_apply]
  exact congrArg P.postChannel.map
    (ICO.MemoryEmbedding.queryRetraction_identity (P.memEmb σ.length le_rfl) _ _ ρ)

end Uniform

/-! ### The uniformized protocol (LC C14 steps 4 and 6) -/

section Uniformize

variable {D : ℕ} [NeZero D] {In Out : Type} [Fintype In] [DecidableEq In] [Nonempty In]
  [Fintype Out] [DecidableEq Out] {σ : List Bool}

/-- **The fixed-schedule protocol of a word-indexed protocol** (LC C14 step 4, `uniformize`):
`L = σ.length`, `pattern = σ.get`, memory `UniformMem P`, `pre = embIso 0 * P.pre`, the unitary
steps `uniformMid j` and the final isometry `uniformPost`.  It has the channel of `P`
(`uniformize_channel`). -/
def uniformize (P : SeqProtocol (Fin D) In Out σ) : Protocol D In Out where
  L := σ.length
  pattern := σ.get
  Mem := P.UniformMem
  Junk := (Fin D × P.UniformMem) × Out
  fintypeMem := inferInstanceAs (Fintype P.UniformMem)
  decEqMem := inferInstanceAs (DecidableEq P.UniformMem)
  fintypeJunk := inferInstanceAs (Fintype ((Fin D × P.UniformMem) × Out))
  decEqJunk := inferInstanceAs (DecidableEq ((Fin D × P.UniformMem) × Out))
  pre := P.embIso 0 (Nat.zero_le _) * P.pre
  pre_iso := iso_mul (P.embIso_isometry 0 (Nat.zero_le _)) P.pre_iso
  mid := P.uniformMid
  mid_unitary := P.uniformMid_mem_unitaryGroup
  post := P.uniformPost
  post_iso := P.uniformPost_isometry

@[simp] theorem uniformize_L (P : SeqProtocol (Fin D) In Out σ) : P.uniformize.L = σ.length :=
  rfl

@[simp] theorem uniformize_pattern (P : SeqProtocol (Fin D) In Out σ) (j : Fin σ.length) :
    P.uniformize.pattern j = σ.get j :=
  rfl

theorem uniformize_pre (P : SeqProtocol (Fin D) In Out σ) :
    P.uniformize.pre = P.embIso 0 (Nat.zero_le _) * P.pre :=
  rfl

theorem uniformize_mid (P : SeqProtocol (Fin D) In Out σ) (j : Fin σ.length) :
    P.uniformize.mid j = P.uniformMid j :=
  rfl

theorem uniformize_post (P : SeqProtocol (Fin D) In Out σ) :
    P.uniformize.post = P.uniformPost :=
  rfl

/-- The uniformized protocol has the schedule `σ`. -/
@[simp] theorem uniformize_word (P : SeqProtocol (Fin D) In Out σ) : P.uniformize.word = σ :=
  List.ofFn_get σ

/-- **The circuits agree before every slot**: the first `t` slots of `P.uniformize`, after its
encoding, are the circuit of `P` before slot `t` followed by the embedding of `P.Mem t` into the
uniform memory. -/
theorem uniformize_prefixChannel (P : SeqProtocol (Fin D) In Out σ) {I J : Type} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)
    {t : ℕ} (ht : t ≤ σ.length) :
    (P.uniformize.prefixChannel A B hA hB t).comp
        (isoChannel P.uniformize.pre P.uniformize.pre_iso) =
      (isoChannel (P.embIso t ht) (P.embIso_isometry t ht)).comp
        (P.prefixChannel A B hA hB t) := by
  induction t with
  | zero =>
    rw [Protocol.prefixChannel_zero, idChannel_comp, SeqProtocol.prefixChannel_zero,
      ← isoChannel_eq_isometryChannel, isoChannel_comp_isoChannel]
    exact isoChannel_congr rfl _ _
  | succ t ih =>
    have ht_lt : t < σ.length := ht
    have ht_le : t ≤ σ.length := ht_lt.le
    have hmid :
        (isoChannel (P.uniformMid ⟨t, ht_lt⟩)
            (isometry_of_mem_unitaryGroup (P.uniformMid_mem_unitaryGroup ⟨t, ht_lt⟩))).comp
            (isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le)) =
          (isoChannel (P.embIso (t + 1) ht) (P.embIso_isometry (t + 1) ht)).comp
            (isoChannel (P.mid t) (P.mid_iso t)) := by
      rw [isoChannel_comp_isoChannel, isoChannel_comp_isoChannel]
      exact isoChannel_congr (P.uniformMid_mul_embIso ⟨t, ht_lt⟩) _ _
    have hstep :
        (P.uniformize.stepChannel A B hA hB ⟨t, ht_lt⟩).comp
            (isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le)) =
          ((isoChannel (P.embIso (t + 1) ht) (P.embIso_isometry (t + 1) ht)).comp
              (isoChannel (P.mid t) (P.mid_iso t))).comp
            (slotOracle σ t (P.Mem t) A B hA hB) := by
      cases hσ : σ[t]'ht_lt
      · have hpat : P.uniformize.pattern ⟨t, ht_lt⟩ = false := by
          simpa [uniformize_pattern] using hσ
        calc (P.uniformize.stepChannel A B hA hB ⟨t, ht_lt⟩).comp
                (isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le))
            = ((isoChannel (P.uniformMid ⟨t, ht_lt⟩)
                  (isometry_of_mem_unitaryGroup (P.uniformMid_mem_unitaryGroup ⟨t, ht_lt⟩))).comp
                (ICO.AllChannelDilation.oracleChannel (M := P.UniformMem) A hA)).comp
                (isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le)) := by
              rw [Protocol.stepChannel_of_false P.uniformize A B hA hB ⟨t, ht_lt⟩ hpat]
              exact channel_ext rfl
          _ = (isoChannel (P.uniformMid ⟨t, ht_lt⟩)
                  (isometry_of_mem_unitaryGroup (P.uniformMid_mem_unitaryGroup ⟨t, ht_lt⟩))).comp
                ((ICO.AllChannelDilation.oracleChannel (M := P.UniformMem) A hA).comp
                  (isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le))) :=
              channel_comp_assoc _ _ _
          _ = (isoChannel (P.uniformMid ⟨t, ht_lt⟩)
                  (isometry_of_mem_unitaryGroup (P.uniformMid_mem_unitaryGroup ⟨t, ht_lt⟩))).comp
                ((isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le)).comp
                  (ICO.AllChannelDilation.oracleChannel (M := P.Mem t) A hA)) := by
              rw [P.oracleChannel_comp_embIso t ht_le A hA]
          _ = ((isoChannel (P.embIso (t + 1) ht) (P.embIso_isometry (t + 1) ht)).comp
                (isoChannel (P.mid t) (P.mid_iso t))).comp
                (ICO.AllChannelDilation.oracleChannel (M := P.Mem t) A hA) := by
              rw [← channel_comp_assoc, hmid]
          _ = ((isoChannel (P.embIso (t + 1) ht) (P.embIso_isometry (t + 1) ht)).comp
                (isoChannel (P.mid t) (P.mid_iso t))).comp
                (slotOracle σ t (P.Mem t) A B hA hB) := by
              rw [slotOracle_of_false ht_lt hσ (P.Mem t) A B hA hB]
      · have hpat : P.uniformize.pattern ⟨t, ht_lt⟩ = true := by
          simpa [uniformize_pattern] using hσ
        calc (P.uniformize.stepChannel A B hA hB ⟨t, ht_lt⟩).comp
                (isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le))
            = ((isoChannel (P.uniformMid ⟨t, ht_lt⟩)
                  (isometry_of_mem_unitaryGroup (P.uniformMid_mem_unitaryGroup ⟨t, ht_lt⟩))).comp
                (ICO.AllChannelDilation.oracleChannel (M := P.UniformMem) B hB)).comp
                (isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le)) := by
              rw [Protocol.stepChannel_of_true P.uniformize A B hA hB ⟨t, ht_lt⟩ hpat]
              exact channel_ext rfl
          _ = (isoChannel (P.uniformMid ⟨t, ht_lt⟩)
                  (isometry_of_mem_unitaryGroup (P.uniformMid_mem_unitaryGroup ⟨t, ht_lt⟩))).comp
                ((ICO.AllChannelDilation.oracleChannel (M := P.UniformMem) B hB).comp
                  (isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le))) :=
              channel_comp_assoc _ _ _
          _ = (isoChannel (P.uniformMid ⟨t, ht_lt⟩)
                  (isometry_of_mem_unitaryGroup (P.uniformMid_mem_unitaryGroup ⟨t, ht_lt⟩))).comp
                ((isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le)).comp
                  (ICO.AllChannelDilation.oracleChannel (M := P.Mem t) B hB)) := by
              rw [P.oracleChannel_comp_embIso t ht_le B hB]
          _ = ((isoChannel (P.embIso (t + 1) ht) (P.embIso_isometry (t + 1) ht)).comp
                (isoChannel (P.mid t) (P.mid_iso t))).comp
                (ICO.AllChannelDilation.oracleChannel (M := P.Mem t) B hB) := by
              rw [← channel_comp_assoc, hmid]
          _ = ((isoChannel (P.embIso (t + 1) ht) (P.embIso_isometry (t + 1) ht)).comp
                (isoChannel (P.mid t) (P.mid_iso t))).comp
                (slotOracle σ t (P.Mem t) A B hA hB) := by
              rw [slotOracle_of_true ht_lt hσ (P.Mem t) A B hA hB]
    calc (P.uniformize.prefixChannel A B hA hB (t + 1)).comp
            (isoChannel P.uniformize.pre P.uniformize.pre_iso)
        = (P.uniformize.stepChannel A B hA hB ⟨t, ht_lt⟩).comp
            ((P.uniformize.prefixChannel A B hA hB t).comp
              (isoChannel P.uniformize.pre P.uniformize.pre_iso)) := by
          rw [Protocol.prefixChannel_succ P.uniformize A B hA hB ht_lt, channel_comp_assoc]
      _ = (P.uniformize.stepChannel A B hA hB ⟨t, ht_lt⟩).comp
            ((isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le)).comp
              (P.prefixChannel A B hA hB t)) := by
          rw [ih ht_le]
      _ = ((P.uniformize.stepChannel A B hA hB ⟨t, ht_lt⟩).comp
            (isoChannel (P.embIso t ht_le) (P.embIso_isometry t ht_le))).comp
            (P.prefixChannel A B hA hB t) :=
          channel_ext rfl
      _ = (((isoChannel (P.embIso (t + 1) ht) (P.embIso_isometry (t + 1) ht)).comp
              (isoChannel (P.mid t) (P.mid_iso t))).comp
            (slotOracle σ t (P.Mem t) A B hA hB)).comp
            (P.prefixChannel A B hA hB t) := by
          rw [hstep]
          exact channel_ext rfl
      _ = (isoChannel (P.embIso (t + 1) ht) (P.embIso_isometry (t + 1) ht)).comp
            (P.prefixChannel A B hA hB (t + 1)) := by
          rw [SeqProtocol.prefixChannel_succ, ← isoChannel_eq_isometryChannel]
          exact channel_ext rfl

/-- **The uniformized protocol has the channel of the word-indexed protocol** (LC C14 step 6),
for all complete Kraus families `A` (box `A`) and `B` (box `B`). -/
theorem uniformize_channel (P : SeqProtocol (Fin D) In Out σ) {I J : Type} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (A : I → CMatrix (Fin D))
    (B : J → CMatrix (Fin D)) (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∑ j, (B j)ᴴ * B j = 1) :
    P.uniformize.channel A B hA hB = P.channel A B hA hB := by
  rw [Protocol.channel_def, SeqProtocol.channel_def, ← dilChannel_uniformPost_comp P,
    channel_comp_assoc, ← P.uniformize_prefixChannel A B hA hB le_rfl]
  rfl

end Uniformize

end SeqProtocol

end

end Indefinite.TC
