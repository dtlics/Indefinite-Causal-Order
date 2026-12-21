import Indefinite.LAppSignedL
import Indefinite.LAppUncorrected

/-!
# The signed sum `F_t`, extension `F(Y)`, and Gaussian resolution (`LAppSignedFA`, `[H21]` (6)–(8))

First, self-contained part of the Tier C module `LAppSignedF` (claim `[H21]` F part, `eq:costtwo`):
* Definitions and basic properties of `F_t = ∑_{s < t} 2 x_s o_s J_s(R) E_{st}` (`FtCfg`,
  `FtSample`), its extension `F(Y) = ∑_s 2 x_s o_s J_s(R) R_s Φ_{v_s Y} R_s` (`FYCfg`, `FYSample`,
  and `FYExt` with `Y` an external register `TC.Dat k`), the rank-one test sum `signedFTestMat`
  (`A_{j, w} = ∑_s 2 x_s o_s J_s(R) R_s |j⟩⟨w|_{v_s} R_s`), `GExt = FYExtᴴ * FYExt`, and `ptrY`.
* `BSlotData`: arbitrary isometric `B`-slot operators (allowing arbitrary, possibly correlated,
  states in place of `B`'s Bell pairs, as required by `LAppDerivUV` `[H27]`, `sampling.tex`
  lines 322 and 579), with `BSlotData.ofVB` recovering the standard `LC.boxB2`/isometric `VB`
  case, and generic run operators `genDevHistory`, `genDevFinal`, `genDevLaw`, `genRecHistory`,
  `genRecFinal`, `genRecordLaw`.
* `F_extend` (`[H21]` (6), FL17): extending `F_t` to `F(v_t)` on the unrestricted continuation
  cannot decrease the expected squared norm (even for arbitrary `BSlotData`), keeping `o_t` at `t`.
* `F_resolution` and `F_resolution_le_net` (`[H21]` (7)–(8), FL36): Gaussian resolution
  `∑_{a ∈ S} G(a) = 𝒯(Tr_Y[(D_B - n I) G(Y)])`, dropping `-n I`, splitting on `Tr D_B ≤ 13 m`
  via `LAppGaussMGF.trace_tail_gaussD` and `LAppCountsA.gaussTs_gaussNormSq_sq_prod`, and bounding
  the good part by the `1/4`-net `LAppNet.sphereNet`.
* `signedBellSum_sq_le_pointwise`: pointwise-in-`g` layer-cake version of
  `LAppSignedLA.signedBellSum_sq_le_of_tails`, enabling FL13 integration over `g` in `LAppSignedF`.

Consumers (`LAppOutputNorms`, `LAppDerivUV`) import only `Indefinite.LAppSignedF`.

**Paper.**  Appendix E (`sections/sampling.tex`), subsection `app:signed` ("Two signed sums of
Bell tests", lines 305–397):
* `F_t = ∑_{s < t} 2 x_s J_s(R) E_{st}`, `F(Y) = ∑_s 2 x_s J_s(R) R_s Φ_{v_s Y} R_s`;
* Extension to all `s` (lines 363–374), resolution `𝒯((D_B)_{ji} - n δ_{ij}) = ∑_t |i⟩⟨j|_{v_t}`
  and dropping `-n I` (lines 376–380), and `‖F(Y)(|z⟩ ⊗ η)‖² = n⁻² ∑_j ‖A_{j, z̄} η‖²`
  (lines 393–397).

**Plan.**  Tier C outline Part 5.8 (row `LAppSignedF`: imports `LAppSignedL`,
`LAppUncorrected`); lower-bound appendix outline claim `[H21]` steps (6)–(8), flags FL13, FL17, FL36,
and §5.4 entry `LAppSignedF` (`F_extend`, `F_resolution`).

## Conventions

* `FtCfg`, `FYCfg`, `FYExt`, and `signedFTestMat` include `ordSideOp P R k s` explicitly (matching
  `LAppSignedL.LtSample`), which coincides with `envRegOp s (ordProj k)` on `genRecFinal`.
* In `FYExt_mulVec_kron`, `z : EuclideanSpace ℂ (TC.Dat k)` enters via `w = star (WithLp.ofLp z)`,
  so `Matrix.vecMulVec (Pi.single j 1) (star w) = |j⟩⟨z̄|` matches `LC.bellProj` identically.
* `BSlotData` abstracts box-`B` slots as partial isometries on `blankProj i` commuting with
  `envRegOp j` (`j ≠ i`) and `ℛ_pre.op1 .ref`, and writing only `Sum.inr` labels into register
  `i`; box-`A` slots remain `LC.slotOp P R (LC.boxA2 S p 0 H Y θ) 0 i`.  The supply of `B` may live
  in `P.Mem` or in the non-`.ref` part of `R`.
* In `F_resolution_le_net`, `HP.m = HP.b * 4^k` and `2^k ≤ HP.b` imply `4^k ≤ HP.m`, so
  `n² + S.card ≤ 3 * HP.m` and threshold `13 * HP.m` gives excess `u = 10 * HP.m` with tail
  exponent `100 / 26 ≥ 3` (`exp(-(3 * HP.m))`).
* All statements hold at edge cases `k = 0` (`calibScalar = 0`, `Ji = 0`, `Ft = FY = 0`),
  `P.L = 0`, `t = 0`, and `S = ∅`.

## Proof routes

* `FtCfg_dependsBefore`: each summand has `s < t`, `r s = none`, and `Ji`, `EstSample` depend
  before `s` (`Ji_dependsBefore`, `EstSample_dependsBefore`).
* `commute_ordSideOp_FtSample`, `commute_op1_slotIn_FtSample`, `commute_envRegOp_FtSample`:
  use `LAppCoherent.commute_ordSideOp_op1`, `commute_ordSideOp_Ji`, `commute_ordSideOp_EstSample`,
  `commute_Ji_envRegOp_of_ne`, `commute_EstSample_envRegOp_of_ne`, and `commute_slotSignOp_op1`.
* `norm_FtCfg_le`, `norm_FYExt_le`: triangle inequality + `norm_slotSignOpCfg_le` (`≤ 1`),
  `norm_ordSideOp_le` (`≤ 1`), `norm_Ji_le_fifteen` (`≤ 15`), `norm_Rv_le` (`≤ 5/2` for
  `lam ≤ 1/8`), and `norm_bellAt_le_one` (`≤ 1`), giving `2 * 15 * (25/4) = 375/2 ≤ 200` per term.
* `FYExt_mulVec_kron`: expand `bellExt` entrywise using `LC.bellProj` (`bellVec_mul_star`);
  `((bellProj *ᵥ (z ⊗ ψ)) (j, a)) = if a = j then n⁻¹ * ∑ l, z l * ψ l else 0`, matching
  `(n : ℂ)⁻¹ • (vecMulVec (Pi.single j 1) (star (star z)) *ᵥ ψ) a`.
* `BSlotData.ofVB`: `LC.slotOp_adj_mul`, `envRegOp_commute_slotOp`, `LC.slotOp_apply` (for
  `hA_slot`, `hB_comm_ref`, `hB_side`).
* `genDevMass_sum`, `genDevLaw_prefixMass`, `genDevLaw_prefixMass_succ`, `genDevFinal_eq`,
  `genOrdSideOp_mulVec_recFinal_eq`: mirror `LAppRecordA` (`devMass_sum`, `devLaw_prefixMass`,
  `devLaw_prefixMass_succ`, `devFinal_eq`) using `bs.hA_slot`, `LC.boxA2_iso`, `bs.hB_iso`,
  `bs.hB_comm_env`, `bs.hB_side`, and `bs.hB_comm_ref`.
* `F_extend` (`[H21]` (6), FL17): induct on `s` from `t` to `P.L` for the partial sum `F^{(s)}(v_t)`
  over unsampled `A` slots `< s` (cancelling all slots `≥ s` backwards by `genDevLaw_prefixMass`).
  At a `B` slot `s ≥ t`, `F^{(s+1)} = F^{(s)}`.  At an `A` slot `s > t`, the new summand `Δ_s`
  expands via `Ji_eq_pauli_sum` and `bellAt_eq_sum_pauli` into `∑_{H ≠ I, L} c_{H, L} (T_{H, L} ⊗
  x_s o_s B_{H, L})` where `T_{H, L}` acts on `.ref` and `.slotOut t` (commuting with `slotOps s`)
  and `B_{H, L}` acts on `(u_s, v_s)`.  Polarizing `⟨slotOps s * (Tᴴ F^{(s)} w_s), x_s o_s B
  (slotOps s * w_s)⟩` reduces to `LAppRecord.pairState_A` (independent of `f : Fin 2`), so every
  cross term vanishes and the expected squared norm can only increase.
* `F_resolution` (`[H21]` (7)): write `GExt r = ∑_{i, j} single i j 1 ⊗ G_{i, j}`; lift through
  `sitesLens ℛ (Subtype.val ∘ p)` using `LAppSymExt.symExt_vector` (with `Z = Ω`, duplicating `ω`
  via `(sitesLens ℛ p).set ω default` on the support of `w`), `LAppSymExt.symExtComp_kronecker_siteSum`,
  and `LAppGaussMoments.gaussTs_entry_D`.
* `F_resolution_le_net` (`[H21]` (8), FL36): from `GExt r = (FYExt r)ᴴ * FYExt r ≥ 0`, drop
  `-n • 1` (`ptrY (n • 1) (GExt r) ≥ 0`); for each `g`, `ptrY (gaussD g) (GExt r) ≤ (Tr D_B(g)) •
  ‖M(η)‖` where `M(η)_{j, j'} = ⟨η, G_{j, j'} η⟩` is PSD; apply `LAppNet.norm_le_two_sup_net` to
  `M(η)` on `Tr D_B ≤ 13 m`, and Cauchy–Schwarz + `gaussTs_gaussNormSq_sq_prod` +
  `trace_tail_gaussD` on `13 m < Tr D_B`.
* `signedBellSum_sq_le_pointwise`: extract the pointwise layer-cake bound from the proof of
  `LAppSignedLA.signedBellSum_sq_le_of_tails` using `gaussTs2_indicator_norm_diff_le` and
  `exists_symExt2_vector`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix QIT MeasureTheory

namespace Indefinite.LApp

noncomputable section

/-! ### Partial trace over an external register `Y : c` and the rank-one polarization -/

section ExternalY

variable {c Ω : Type*} [Fintype c] [DecidableEq c] [Fintype Ω] [DecidableEq Ω]

/-- Partial trace over the first factor `Y : c` of `(D ⊗ 1_Ω) * G`. -/
def ptrY (D : Matrix c c ℂ) (G : Matrix (c × Ω) (c × Ω) ℂ) : Matrix Ω Ω ℂ :=
  Matrix.of fun ω ω' => ∑ i : c, ∑ j : c, D j i * G (i, ω) (j, ω')

/-- The Bell projector `Φ_{a, Y}` between an external register `Y : c` (first factor of `c × Ω`)
and a register `a : TC.Addr L` of a layout `ℛ : TC.Regs Ω L k`. -/
def bellExt {L k : ℕ} (ℛ : TC.Regs Ω L k) (a : TC.Addr L) :
    Matrix (TC.Dat k × Ω) (TC.Dat k × Ω) ℂ :=
  Matrix.of fun p q =>
    ∑ i : TC.Dat k, ∑ j : TC.Dat k,
      ((2 : ℂ) ^ k)⁻¹ * (Matrix.single i j (1 : ℂ) p.1 q.1 * ℛ.op1 a (Matrix.single i j 1) p.2 q.2)

omit [Fintype Ω] in
theorem bellExt_eq_sum {L k : ℕ} (ℛ : TC.Regs Ω L k) (a : TC.Addr L) :
    bellExt ℛ a =
      (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ •
        ∑ i : TC.Dat k, ∑ j : TC.Dat k,
          (Matrix.single i j (1 : ℂ)) ⊗ₖ ℛ.op1 a (Matrix.single i j 1) := by
  ext ⟨y₁, ω₁⟩ ⟨y₂, ω₂⟩
  simp only [bellExt, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum]
  push_cast
  rfl

omit [Fintype Ω] in
theorem bellExt_isHermitian {L k : ℕ} (ℛ : TC.Regs Ω L k) (a : TC.Addr L) :
    (bellExt ℛ a).IsHermitian := by
  rw [bellExt_eq_sum]
  show ((((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ •
      ∑ i : TC.Dat k, ∑ j : TC.Dat k,
        (Matrix.single i j (1 : ℂ)) ⊗ₖ ℛ.op1 a (Matrix.single i j 1))ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
    Matrix.conjTranspose_sum]
  congr 1
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_single, star_one, ℛ.op1_conjTranspose, Matrix.conjTranspose_single,
    star_one]
  exact Finset.sum_comm

private theorem bellExt_mul_self {L k : ℕ} (ℛ : TC.Regs Ω L k) (a : TC.Addr L) :
    bellExt ℛ a * bellExt ℛ a = bellExt ℛ a := by
  rw [bellExt_eq_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.sum_mul]
  have h2ne : (((2 : ℝ) ^ k : ℝ) : ℂ) ≠ 0 := by positivity
  have hsum :
      ∑ i : TC.Dat k, (∑ j : TC.Dat k,
          (Matrix.single i j (1 : ℂ)) ⊗ₖ ℛ.op1 a (Matrix.single i j 1)) *
        (∑ i' : TC.Dat k, ∑ j' : TC.Dat k,
          (Matrix.single i' j' (1 : ℂ)) ⊗ₖ ℛ.op1 a (Matrix.single i' j' 1)) =
      (((2 : ℝ) ^ k : ℝ) : ℂ) •
        ∑ i : TC.Dat k, ∑ j' : TC.Dat k,
          (Matrix.single i j' (1 : ℂ)) ⊗ₖ ℛ.op1 a (Matrix.single i j' 1) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.sum_mul]
    calc ∑ j : TC.Dat k, (Matrix.single i j (1 : ℂ) ⊗ₖ ℛ.op1 a (Matrix.single i j 1)) *
            ∑ i' : TC.Dat k, ∑ j' : TC.Dat k,
              (Matrix.single i' j' (1 : ℂ) ⊗ₖ ℛ.op1 a (Matrix.single i' j' 1))
        = ∑ j : TC.Dat k, ∑ i' : TC.Dat k, ∑ j' : TC.Dat k,
            (Matrix.single i j (1 : ℂ) * Matrix.single i' j' (1 : ℂ)) ⊗ₖ
              ℛ.op1 a (Matrix.single i j (1 : ℂ) * Matrix.single i' j' (1 : ℂ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Matrix.mul_sum, ← Matrix.mul_kronecker_mul, ← ℛ.op1_mul]
      _ = ∑ _j : TC.Dat k, ∑ j' : TC.Dat k,
            Matrix.single i j' (1 : ℂ) ⊗ₖ ℛ.op1 a (Matrix.single i j' 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun j' _ => by simp [Matrix.single_mul_single_same]
          · intro i' _ hne
            refine Finset.sum_eq_zero fun j' _ => ?_
            have h0 : Matrix.single i j (1 : ℂ) * Matrix.single i' j' (1 : ℂ) = 0 := by
              ext a b; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
              refine Finset.sum_eq_zero fun d _ => ?_
              by_cases h1 : i = a ∧ j = d <;> by_cases h2 : i' = d ∧ j' = b <;> simp [h1, h2]
              exact absurd (h1.2.trans h2.1.symm) hne.symm
            rw [h0, ℛ.op1_zero, Matrix.zero_kronecker]
          · intro h; exact absurd (Finset.mem_univ j) h
      _ = (((2 : ℝ) ^ k : ℝ) : ℂ) • ∑ j' : TC.Dat k,
            Matrix.single i j' (1 : ℂ) ⊗ₖ ℛ.op1 a (Matrix.single i j' 1) := by
          rw [Finset.sum_const, Finset.card_univ, LC.card_bits, ← Nat.cast_smul_eq_nsmul ℂ]
          push_cast; rfl
  rw [hsum, smul_smul, show (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ *
      (((2 : ℝ) ^ k : ℝ) : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ by field_simp [h2ne]]

theorem norm_bellExt_le_one {L k : ℕ} (ℛ : TC.Regs Ω L k) (a : TC.Addr L) :
    ‖bellExt ℛ a‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  have hH := (bellExt_isHermitian ℛ a).eq
  have hP := bellExt_mul_self ℛ a
  have hsq : ∑ p, ‖(bellExt ℛ a *ᵥ v) p‖ ^ 2 = (star v ⬝ᵥ (bellExt ℛ a *ᵥ v)).re := by
    calc ∑ p, ‖(bellExt ℛ a *ᵥ v) p‖ ^ 2
        = (star (bellExt ℛ a *ᵥ v) ⬝ᵥ (bellExt ℛ a *ᵥ v)).re := by
          simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]; norm_cast
      _ = (star v ⬝ᵥ (((bellExt ℛ a)ᴴ * bellExt ℛ a) *ᵥ v)).re := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = (star v ⬝ᵥ (bellExt ℛ a *ᵥ v)).re := by rw [hH, hP]
  have hcs : (star v ⬝ᵥ (bellExt ℛ a *ᵥ v)).re ≤
      Real.sqrt (∑ p, ‖v p‖ ^ 2) * Real.sqrt (∑ p, ‖(bellExt ℛ a *ᵥ v) p‖ ^ 2) := by
    calc (star v ⬝ᵥ (bellExt ℛ a *ᵥ v)).re
        = ∑ p, (star (v p) * (bellExt ℛ a *ᵥ v) p).re := by simp [dotProduct]
      _ ≤ ∑ p, ‖v p‖ * ‖(bellExt ℛ a *ᵥ v) p‖ :=
          Finset.sum_le_sum fun p _ => by
            calc (star (v p) * (bellExt ℛ a *ᵥ v) p).re
                ≤ ‖star (v p) * (bellExt ℛ a *ᵥ v) p‖ := Complex.re_le_norm _
              _ = ‖v p‖ * ‖(bellExt ℛ a *ᵥ v) p‖ := by rw [norm_mul, norm_star]
      _ ≤ Real.sqrt (∑ p, ‖v p‖ ^ 2) * Real.sqrt (∑ p, ‖(bellExt ℛ a *ᵥ v) p‖ ^ 2) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖v p‖)
            (fun p => ‖(bellExt ℛ a *ᵥ v) p‖)
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun p _ => sq_nonneg ‖v p‖)]
          exact Real.le_sqrt_of_sq_le h
  have hnn : 0 ≤ ∑ p, ‖(bellExt ℛ a *ᵥ v) p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvnn : 0 ≤ ∑ p, ‖v p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := Real.sq_sqrt hnn
  have hsv := Real.sq_sqrt hvnn
  nlinarith [Real.sqrt_nonneg (∑ p, ‖(bellExt ℛ a *ᵥ v) p‖ ^ 2),
    Real.sqrt_nonneg (∑ p, ‖v p‖ ^ 2)]

/-- For any PSD `G : Matrix (c × Ω) (c × Ω) ℂ`, `0 ≤ ptrY 1 G` (allowing `-n • 1` to be dropped
in `F_resolution`). -/
theorem ptrY_one_posSemidef {G : Matrix (c × Ω) (c × Ω) ℂ} (hG : G.PosSemidef) :
    (ptrY (1 : Matrix c c ℂ) G).PosSemidef := by
  have hptr : ∀ ω ω' : Ω, ptrY (1 : Matrix c c ℂ) G ω ω' = ∑ i : c, G (i, ω) (i, ω') := by
    intro ω ω'
    simp only [ptrY, Matrix.of_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hHerm : (ptrY (1 : Matrix c c ℂ) G).IsHermitian := by
    ext ω ω'
    simp only [Matrix.conjTranspose_apply, hptr, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrFun (congrFun hG.isHermitian.eq (i, ω)) (i, ω')
    simpa [Matrix.conjTranspose_apply] using h
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
  have heq : star v ⬝ᵥ (ptrY (1 : Matrix c c ℂ) G *ᵥ v) =
      ∑ i : c, star (fun q : c × Ω => if q.1 = i then v q.2 else 0) ⬝ᵥ
        (G *ᵥ (fun q : c × Ω => if q.1 = i then v q.2 else 0)) := by
    have hL : star v ⬝ᵥ (ptrY (1 : Matrix c c ℂ) G *ᵥ v) =
        ∑ i : c, ∑ ω : Ω, ∑ ω' : Ω, star (v ω) * (G (i, ω) (i, ω') * v ω') := by
      simp only [dotProduct, Matrix.mulVec, hptr, Finset.sum_mul, Finset.mul_sum]
      calc ∑ ω : Ω, ∑ ω' : Ω, ∑ i : c, star (v ω) * (G (i, ω) (i, ω') * v ω')
          = ∑ ω : Ω, ∑ i : c, ∑ ω' : Ω, star (v ω) * (G (i, ω) (i, ω') * v ω') :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : c, ∑ ω : Ω, ∑ ω' : Ω, star (v ω) * (G (i, ω) (i, ω') * v ω') :=
            Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [if_true, Finset.mul_sum]
      rw [Finset.sum_eq_single i]
      · simp [Finset.mul_sum]
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [heq]
  exact Finset.sum_nonneg fun i _ => hG.dotProduct_mulVec_nonneg _

private theorem trace_mul_posSemidef_le_norm {D M : Matrix c c ℂ}
    (hD : D.PosSemidef) (hM : M.PosSemidef) :
    (D * M).trace.re ≤ D.trace.re * ‖M‖ := by
  have h1h : (((‖M‖ : ℝ) : ℂ) • (1 : Matrix c c ℂ)).IsHermitian := by
    show (((‖M‖ : ℝ) : ℂ) • (1 : Matrix c c ℂ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hsub : (((‖M‖ : ℝ) : ℂ) • (1 : Matrix c c ℂ) - M).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (h1h.sub hM.isHermitian) fun v => ?_
    have hv : (star v ⬝ᵥ (M *ᵥ v)).re ≤ ‖M‖ * ∑ i, ‖v i‖ ^ 2 := by
      have h := abs_reQuad_le M (WithLp.toLp 2 v)
      have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hnorm] at h
      exact (le_abs_self _).trans h
    have him : (star v ⬝ᵥ (M *ᵥ v)).im = 0 :=
      (Complex.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg v)).2.symm
    have heq : star v ⬝ᵥ ((((‖M‖ : ℝ) : ℂ) • (1 : Matrix c c ℂ) - M) *ᵥ v) =
        ((‖M‖ * ∑ i, ‖v i‖ ^ 2 - (star v ⬝ᵥ (M *ᵥ v)).re : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      have hsv : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
      rw [hsv]
      exact Complex.ext (by simp) (by simp [him])
    rw [heq, Complex.zero_le_real]
    linarith
  have htr_nn : 0 ≤ (D * (((‖M‖ : ℝ) : ℂ) • (1 : Matrix c c ℂ) - M)).trace.re := by
    let S := cfc Real.sqrt D
    have hS : Sᴴ * S = D := by
      rw [(TC.cfc_sqrt_posSemidef D).isHermitian.eq, TC.cfc_sqrt_mul_self hD]
    rw [← hS, Matrix.trace_mul_comm (Sᴴ * S), ← Matrix.mul_assoc,
      Matrix.trace_mul_comm _ S, ← Matrix.mul_assoc]
    have hpsd : (S * (((‖M‖ : ℝ) : ℂ) • (1 : Matrix c c ℂ) - M) * Sᴴ).PosSemidef := by
      have := hsub.conjTranspose_mul_mul_same Sᴴ
      rwa [Matrix.conjTranspose_conjTranspose] at this
    exact (Complex.nonneg_iff.1 hpsd.trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at htr_nn
  linarith

private def ptrYQuadMat (F : Matrix (c × Ω) (c × Ω) ℂ) (η : Ω → ℂ) : Matrix c c ℂ :=
  Matrix.of fun i j => ∑ ω : Ω, ∑ ω' : Ω, star (η ω) * (Fᴴ * F) (i, ω) (j, ω') * η ω'

private theorem ptrYQuadMat_quad (F : Matrix (c × Ω) (c × Ω) ℂ) (η : Ω → ℂ) (z : c → ℂ) :
    star z ⬝ᵥ (ptrYQuadMat F η *ᵥ z) =
      ((∑ p : c × Ω, ‖(F *ᵥ (fun q : c × Ω => z q.1 * η q.2)) p‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star z ⬝ᵥ (ptrYQuadMat F η *ᵥ z) =
      star (fun q : c × Ω => z q.1 * η q.2) ⬝ᵥ
        ((Fᴴ * F) *ᵥ (fun q : c × Ω => z q.1 * η q.2)) := by
    simp only [ptrYQuadMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j : c, ∑ ω : Ω, ∑ ω' : Ω,
            star (z i) * (star (η ω) * (Fᴴ * F) (i, ω) (j, ω') * η ω' * z j)
        = ∑ ω : Ω, ∑ j : c, ∑ ω' : Ω,
            star (z i) * (star (η ω) * (Fᴴ * F) (i, ω) (j, ω') * η ω' * z j) :=
          Finset.sum_comm
      _ = ∑ ω : Ω, ∑ j : c, ∑ ω' : Ω,
            star (z i * η ω) * ((Fᴴ * F) (i, ω) (j, ω') * (z j * η ω')) := by
          refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun ω' _ => by rw [star_mul']; ring
  rw [h1]
  have h2 : star (fun q : c × Ω => z q.1 * η q.2) ⬝ᵥ
        ((Fᴴ * F) *ᵥ (fun q : c × Ω => z q.1 * η q.2)) =
      star (F *ᵥ (fun q : c × Ω => z q.1 * η q.2)) ⬝ᵥ
        (F *ᵥ (fun q : c × Ω => z q.1 * η q.2)) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [h2]
  simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]

private theorem ptrYQuadMat_posSemidef (F : Matrix (c × Ω) (c × Ω) ℂ) (η : Ω → ℂ) :
    (ptrYQuadMat F η).PosSemidef := by
  have hHerm : (ptrYQuadMat F η).IsHermitian := by
    ext i j
    simp only [ptrYQuadMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul',
      star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
    have h := congrFun (congrFun (Matrix.posSemidef_conjTranspose_mul_self F).isHermitian.eq
      (i, ω)) (j, ω')
    simp only [Matrix.conjTranspose_apply] at h
    rw [h]; ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z => ?_
  rw [ptrYQuadMat_quad, Complex.zero_le_real]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem ptrY_quad_eq_trace_mul (D : Matrix c c ℂ) (F : Matrix (c × Ω) (c × Ω) ℂ)
    (η : Ω → ℂ) :
    star η ⬝ᵥ (ptrY D (Fᴴ * F) *ᵥ η) = (D * ptrYQuadMat F η).trace := by
  set G := Fᴴ * F
  change star η ⬝ᵥ (ptrY D G *ᵥ η) = (D * ptrYQuadMat F η).trace
  have hL : star η ⬝ᵥ (ptrY D G *ᵥ η) =
      ∑ ω : Ω, ∑ ω' : Ω, ∑ i : c, ∑ j : c, star (η ω) * (D j i * G (i, ω) (j, ω')) * η ω' := by
    simp only [ptrY, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR : (D * ptrYQuadMat F η).trace =
      ∑ j : c, ∑ i : c, ∑ ω : Ω, ∑ ω' : Ω,
        D j i * (star (η ω) * G (i, ω) (j, ω') * η ω') := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptrYQuadMat, Matrix.of_apply,
      Finset.mul_sum, G]
  rw [hL, hR]
  calc ∑ ω : Ω, ∑ ω' : Ω, ∑ i : c, ∑ j : c, star (η ω) * (D j i * G (i, ω) (j, ω')) * η ω'
      = ∑ ω : Ω, ∑ i : c, ∑ j : c, ∑ ω' : Ω,
          D j i * (star (η ω) * G (i, ω) (j, ω') * η ω') := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        calc ∑ ω' : Ω, ∑ i : c, ∑ j : c, star (η ω) * (D j i * G (i, ω) (j, ω')) * η ω'
            = ∑ i : c, ∑ ω' : Ω, ∑ j : c, star (η ω) * (D j i * G (i, ω) (j, ω')) * η ω' :=
              Finset.sum_comm
          _ = ∑ i : c, ∑ j : c, ∑ ω' : Ω, D j i * (star (η ω) * G (i, ω) (j, ω') * η ω') := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω' _ => by ring
    _ = ∑ i : c, ∑ ω : Ω, ∑ j : c, ∑ ω' : Ω,
          D j i * (star (η ω) * G (i, ω) (j, ω') * η ω') := Finset.sum_comm
    _ = ∑ i : c, ∑ j : c, ∑ ω : Ω, ∑ ω' : Ω,
          D j i * (star (η ω) * G (i, ω) (j, ω') * η ω') :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j : c, ∑ i : c, ∑ ω : Ω, ∑ ω' : Ω,
          D j i * (star (η ω) * G (i, ω) (j, ω') * η ω') := Finset.sum_comm

/-- For any `D ⪰ 0`, `G = Fᴴ * F`, and vector `η : Ω → ℂ`,
`Re ⟨η, ptrY D G η⟩ ≤ (Tr D).re * (2 * max_{z ∈ sphereNet c} ‖F *ᵥ (z ⊗ η)‖²)`. -/
theorem ptrY_quad_le_trace_mul_net [Nonempty c] {D : Matrix c c ℂ} (hD : D.PosSemidef)
    (F : Matrix (c × Ω) (c × Ω) ℂ) (η : Ω → ℂ) :
    (star η ⬝ᵥ (ptrY D (Fᴴ * F) *ᵥ η)).re ≤
      D.trace.re *
        (2 * (sphereNet c).sup' (sphereNet_nonempty (ι := c)) fun z =>
          ∑ p : c × Ω, ‖(F *ᵥ (fun q => WithLp.ofLp z q.1 * η q.2)) p‖ ^ 2) := by
  have hM := ptrYQuadMat_posSemidef F η
  rw [ptrY_quad_eq_trace_mul]
  refine (trace_mul_posSemidef_le_norm hD hM).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Complex.nonneg_iff.1 hD.trace_nonneg).1
  have hnet := norm_le_two_sup_net hM.isHermitian
  refine hnet.trans_eq ?_
  congr 1
  refine Finset.sup'_congr (sphereNet_nonempty (ι := c)) rfl fun z _ => ?_
  change |(star (WithLp.ofLp z) ⬝ᵥ (ptrYQuadMat F η *ᵥ WithLp.ofLp z)).re| = _
  rw [ptrYQuadMat_quad, Complex.ofReal_re, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Crude bound `Re ⟨η, ptrY D G η⟩ ≤ (Tr D).re * ‖F‖² * ‖η‖²` (for the bad-trace tail in FL36). -/
theorem ptrY_quad_le_trace_mul_norm_sq {D : Matrix c c ℂ} (hD : D.PosSemidef)
    (F : Matrix (c × Ω) (c × Ω) ℂ) (η : Ω → ℂ) :
    (star η ⬝ᵥ (ptrY D (Fᴴ * F) *ᵥ η)).re ≤
      D.trace.re * ‖F‖ ^ 2 * ∑ ω, ‖η ω‖ ^ 2 := by
  rcases isEmpty_or_nonempty c with hc | hc
  · have htr : D.trace.re = 0 := by simp [Matrix.trace, Finset.univ_eq_empty]
    have h0 : ptrY D (Fᴴ * F) = 0 := by ext ω ω'; simp [ptrY, Finset.univ_eq_empty]
    rw [htr, h0]; simp
  · have hM := ptrYQuadMat_posSemidef F η
    rw [ptrY_quad_eq_trace_mul, mul_assoc]
    refine (trace_mul_posSemidef_le_norm hD hM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Complex.nonneg_iff.1 hD.trace_nonneg).1
    obtain ⟨x, hx, hxq⟩ := exists_unit_abs_reQuad_eq_norm hM.isHermitian
    rw [← hxq]
    change |(star (WithLp.ofLp x) ⬝ᵥ (ptrYQuadMat F η *ᵥ WithLp.ofLp x)).re| ≤ _
    rw [ptrYQuadMat_quad, Complex.ofReal_re,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hF := TC.sum_norm_sq_mulVec_le F (fun q : c × Ω => WithLp.ofLp x q.1 * η q.2)
    refine hF.trans_eq ?_
    congr 1
    simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have hx1 : ∑ i : c, ‖WithLp.ofLp x i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
    rw [hx1, one_mul]

/-- Four-term polarization of `|e_j⟩⟨w|` into rank-one PSD projectors `|q_α⟩⟨q_α|` with `|c_α| ≤ 1`
and `star q_α ⬝ᵥ q_α = 1` (`sampling.tex` line 398). -/
theorem rankOne_polarize (j : c) {w : c → ℂ} (hw : star w ⬝ᵥ w = 1) :
    ∃ (coeff : Fin 4 → ℂ) (q : Fin 4 → c → ℂ),
      (∀ α, ‖coeff α‖ ≤ 1) ∧
      (∀ α, star (q α) ⬝ᵥ q α = 1) ∧
      Matrix.vecMulVec (Pi.single j (1 : ℂ)) (star w) =
        ∑ α : Fin 4, coeff α • Matrix.vecMulVec (q α) (star (q α)) := by
  classical
  let e : c → ℂ := Pi.single j (1 : ℂ)
  have he : star e ⬝ᵥ e = 1 := by
    simp [e, dotProduct, Pi.single_apply]
  let v : Fin 4 → c → ℂ := fun α => e + (Complex.I ^ (α : ℕ)) • w
  let ns : Fin 4 → ℝ := fun α => ∑ x : c, ‖v α x‖ ^ 2
  let q : Fin 4 → c → ℂ := fun α =>
    if ns α = 0 then e else (((Real.sqrt (ns α))⁻¹ : ℝ) : ℂ) • v α
  let coeff : Fin 4 → ℂ := fun α => Complex.I ^ (α : ℕ) * (((ns α / 4 : ℝ) : ℂ))
  have hns_nn : ∀ α, 0 ≤ ns α := fun α => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hns_le : ∀ α, ns α ≤ 4 := by
    intro α
    have hpt : ∀ x : c, ‖v α x‖ ^ 2 ≤ 2 * (‖e x‖ ^ 2 + ‖w x‖ ^ 2) := by
      intro x
      have hi : ‖Complex.I ^ (α : ℕ)‖ = 1 := by rw [norm_pow, Complex.norm_I, one_pow]
      have htri : ‖v α x‖ ≤ ‖e x‖ + ‖w x‖ := by
        calc ‖e x + Complex.I ^ (α : ℕ) * w x‖
            ≤ ‖e x‖ + ‖Complex.I ^ (α : ℕ) * w x‖ := norm_add_le _ _
          _ = ‖e x‖ + ‖w x‖ := by rw [norm_mul, hi, one_mul]
      nlinarith [sq_nonneg (‖e x‖ - ‖w x‖), norm_nonneg (v α x)]
    calc ns α ≤ ∑ x : c, 2 * (‖e x‖ ^ 2 + ‖w x‖ ^ 2) := Finset.sum_le_sum fun x _ => hpt x
      _ = 2 * ((∑ x : c, ‖e x‖ ^ 2) + (∑ x : c, ‖w x‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * (1 + 1) := by
          have h1 : ∑ x : c, ‖e x‖ ^ 2 = 1 := by
            have := congrArg Complex.re he
            simpa [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
              ← Complex.ofReal_pow, Complex.ofReal_re] using this
          have h2 : ∑ x : c, ‖w x‖ ^ 2 = 1 := by
            have := congrArg Complex.re hw
            simpa [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
              ← Complex.ofReal_pow, Complex.ofReal_re] using this
          rw [h1, h2]
      _ = 4 := by norm_num
  refine ⟨coeff, q, ?_, ?_, ?_⟩
  · intro α
    have hi : ‖Complex.I ^ (α : ℕ)‖ = 1 := by rw [norm_pow, Complex.norm_I, one_pow]
    simp only [coeff, norm_mul, hi, one_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (div_nonneg (hns_nn α) (by norm_num))]
    linarith [hns_le α]
  · intro α
    dsimp only [q]
    split_ifs with h0
    · exact he
    · have hpos : 0 < ns α := lt_of_le_of_ne (hns_nn α) (Ne.symm h0)
      have hsv : star (v α) ⬝ᵥ v α = ((ns α : ℝ) : ℂ) := by
        simp [ns, dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
      rw [star_smul, smul_dotProduct, dotProduct_smul, hsv]
      simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      rw [← mul_assoc]
      have hreal : (Real.sqrt (ns α))⁻¹ * (Real.sqrt (ns α))⁻¹ * ns α = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      exact_mod_cast hreal
  · ext x y
    have hterm : ∀ α : Fin 4,
        (coeff α • Matrix.vecMulVec (q α) (star (q α))) x y =
          (4 : ℂ)⁻¹ * (Complex.I ^ (α : ℕ) * (v α x * star (v α y))) := by
      intro α
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, coeff, q]
      split_ifs with h0
      · have hv0 : v α = 0 := by
          funext a
          have ha : ‖v α a‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0 a (Finset.mem_univ a)
          exact norm_eq_zero.1 (sq_eq_zero_iff.1 ha)
        simp [h0, hv0]
      · have hpos : 0 < ns α := lt_of_le_of_ne (hns_nn α) (Ne.symm h0)
        simp only [Pi.smul_apply, star_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (ns α))⁻¹ : ℝ) * ((Real.sqrt (ns α))⁻¹ : ℝ) * ns α = 1 := by
          rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
        have hsqC : ((((Real.sqrt (ns α))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ns α))⁻¹ : ℝ) : ℂ) *
            ((ns α : ℝ) : ℂ)) = 1 := by exact_mod_cast hsq
        calc Complex.I ^ (α : ℕ) * ((ns α / 4 : ℝ) : ℂ) *
              ((((Real.sqrt (ns α))⁻¹ : ℝ) : ℂ) * v α x *
                ((((Real.sqrt (ns α))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v α y)))
            = (4 : ℂ)⁻¹ * (Complex.I ^ (α : ℕ) * (v α x * (starRingEnd ℂ) (v α y))) *
                ((((Real.sqrt (ns α))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ns α))⁻¹ : ℝ) : ℂ) *
                  ((ns α : ℝ) : ℂ)) := by push_cast; ring
          _ = (4 : ℂ)⁻¹ * (Complex.I ^ (α : ℕ) * (v α x * (starRingEnd ℂ) (v α y))) := by
              rw [hsqC, mul_one]
    simp only [Matrix.sum_apply, hterm, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Fin.sum_univ_four]
    dsimp only [v, e]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      pow_zero, pow_one, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_mul', Complex.star_def, Complex.conj_I,
      show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq,
      map_neg, map_one]
    ring_nf
    simp only [Complex.I_sq]
    ring

end ExternalY

/-! ### The signed sums `F_t`, `F(Y)`, `FYExt`, and `signedFTestMat` -/

section DefsF

section OnCfg

variable {k L : ℕ} {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

/-- **`F_t = ∑_{s < t, s ∈ A, r s = none} 2 x_s o_s J_s(R) E_{st}`** (`app:signed`, line 313)
on any configuration space `TC.Cfg X R L (Lab2 k ⊕ Lab2 k)`. -/
def FtCfg (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (t : Fin L) (r : SampleSeq L des) :
    CMatrix (TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  ∑ s ∈ Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r s = none),
    (2 : ℂ) • (slotSignOpCfg (k := k) (X := X) (R := R) s *
      envRegOp (X := X) (R := R) s (ordPairOp (pat s) 1) *
      Ji ℛ des pat a s r .ref *
      EstSample ℛ des pat a s t r)

/-- **`F(Y) = ∑_{s ∈ A, r s = none} 2 x_s o_s J_s(R) R_s Φ_{v_s Y} R_s`** (`app:signed`, line 366)
for a register address `Y : TC.Addr L`. -/
def FYCfg (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ)
    (Y : TC.Addr L) (r : SampleSeq L des) :
    CMatrix (TC.Cfg X R L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  ∑ s ∈ Finset.univ.filter (fun s : Fin L => pat s = false ∧ r s = none),
    (2 : ℂ) • (slotSignOpCfg (k := k) (X := X) (R := R) s *
      envRegOp (X := X) (R := R) s (ordPairOp (pat s) 1) *
      Ji ℛ des pat a s r .ref *
      sampleE ℛ (.slotOut s) Y (Cv des pat a s r))

theorem FtCfg_dependsBefore (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) (t : Fin L) :
    Records.DependsBefore t (fun r : SampleSeq L des => FtCfg oL rL hoL hrL des pat a t r) := by
  intro r r' h
  dsimp only
  unfold FtCfg
  have hfilt : Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r s = none) =
      Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r' s = none) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => and_congr_right fun hst => by rw [h s hst]
  rw [hfilt]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hst : s < t := (Finset.mem_filter.1 hs).2.2.1
  have hsub : ∀ j : Fin L, j < s → r j = r' j := fun j hjs => h j (lt_trans hjs hst)
  have hJ : Ji (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL) des pat a s r .ref =
      Ji (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL) des pat a s r' .ref :=
    Ji_dependsBefore (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
      des pat a s .ref r r' hsub
  have hE : EstSample (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL) des pat a s t r =
      EstSample (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL) des pat a s t r' :=
    EstSample_dependsBefore (TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
      des pat a s t r r' hsub
  rw [hJ, hE]

private theorem norm_envRegOp_ordPairOp_one_le {k L : ℕ} {X R : Type}
    [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] (s : Fin L) (b : Bool) :
    ‖envRegOp (X := X) (R := R) s (ordPairOp (k := k) b 1)‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  rw [one_pow, one_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hmul : (envRegOp (X := X) (R := R) s (ordPairOp (k := k) b 1) *ᵥ v) ω =
      ordPairOp (k := k) b 1 (ω.2.2 s) (ω.2.2 s) * v ω := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω]
    · simp [envRegOp_apply]
    · intro ω' _ hne
      rw [envRegOp_apply]
      split_ifs with heq
      · have hne_s : ω.2.2 s ≠ ω'.2.2 s := fun hs => hne <| by
          rcases ω with ⟨x, r, e⟩; rcases ω' with ⟨x', r', e'⟩
          dsimp only at heq hs
          obtain ⟨rfl, rfl, hf⟩ := heq
          refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
          by_cases hj : j = s
          · subst hj; exact hs.symm
          · have := congrFun hf j; simp [hj] at this; exact this.symm
        rw [ordPairOp_apply]
        cases h1 : ordPart (ω.2.2 s) <;> cases h2 : ordPart (ω'.2.2 s) <;> simp
        rename_i p₁ p₂
        rcases p₁ with ⟨b₁, f₁, u₁, v₁⟩; rcases p₂ with ⟨b₂, f₂, u₂, v₂⟩
        by_cases hc : b₁ = b ∧ b₂ = b ∧ f₁ = f₂
        · rcases hc with ⟨rfl, rfl, rfl⟩
          have hpair : (u₁, v₁) ≠ (u₂, v₂) := fun hp => by
            apply hne_s
            cases hw1 : ω.2.2 s with | none => simp [ordPart, hw1] at h1 | some l1 =>
              cases hw2 : ω'.2.2 s with | none => simp [ordPart, hw2] at h2 | some l2 =>
                cases l1 <;> cases l2 <;> rename_i a1 a2 <;> cases a1 <;> cases a2 <;>
                  simp [ordPart, hw1, hw2] at h1 h2
                all_goals simp_all
          simp [Matrix.one_apply_ne hpair]
        · by_cases hb1 : b₁ = b <;> by_cases hb2 : b₂ = b <;> by_cases hf1 : f₁ = f₂ <;> simp [hb1, hb2, hf1] at hc ⊢
      · simp
    · intro h; exact absurd (Finset.mem_univ ω) h
  rw [hmul, norm_mul, mul_pow]
  have h01 : ‖ordPairOp (k := k) b 1 (ω.2.2 s) (ω.2.2 s)‖ ≤ 1 := by
    rw [ordPairOp_apply]
    cases ordPart (ω.2.2 s) with
    | none => simp
    | some p =>
      rcases p with ⟨b', f', u, v'⟩
      dsimp only
      split_ifs <;> simp
  have h01_sq : ‖ordPairOp (k := k) b 1 (ω.2.2 s) (ω.2.2 s)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (ordPairOp (k := k) b 1 (ω.2.2 s) (ω.2.2 s))]
  exact mul_le_of_le_one_left (sq_nonneg _) h01_sq

theorem norm_FtCfg_le (oL : TC.Lens X (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (pat : Fin L → Bool) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (t : Fin L) (r : SampleSeq L des) :
    ‖FtCfg oL rL hoL hrL des pat a t r‖ ≤ 200 * (L : ℝ) := by
  let ℛ := TC.Regs.cfg (L := L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hRv : ‖Rv des pat a t r‖ ≤ 5 / 2 := by linarith [norm_Rv_le des pat a ha hlam0 hbd t r]
  have hterm : ∀ s ∈ Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r s = none),
      ‖(2 : ℂ) • (slotSignOpCfg (k := k) (X := X) (R := R) s *
        envRegOp (X := X) (R := R) s (ordPairOp (pat s) 1) *
        Ji ℛ des pat a s r .ref *
        EstSample ℛ des pat a s t r)‖ ≤ 200 := by
    intro s hs
    have hst : s ≠ t := ne_of_lt (Finset.mem_filter.1 hs).2.2.1
    have h1 : ‖slotSignOpCfg (k := k) (X := X) (R := R) s‖ ≤ 1 := norm_slotSignOpCfg_le s
    have h2 : ‖envRegOp (X := X) (R := R) s (ordPairOp (k := k) (pat s) 1)‖ ≤ 1 :=
      norm_envRegOp_ordPairOp_one_le (k := k) s (pat s)
    have h3 : ‖Ji ℛ des pat a s r .ref‖ ≤ 15 :=
      norm_Ji_le_fifteen ℛ des pat a ha hlam0 hlam8 hbd s r (by simp)
    have h4 : ‖EstSample ℛ des pat a s t r‖ ≤ 25 / 4 := by
      rw [EstSample, sampleE]
      have hRvs : ‖Rv des pat a s r‖ ≤ 5 / 2 := by
        linarith [norm_Rv_le des pat a ha hlam0 hbd s r]
      have hRop : ‖ℛ.op1 (.slotOut s) (normWeight (Cv des pat a s r))‖ ≤ 5 / 2 :=
        (LAppBellWordsAux.norm_op1_le ℛ _ _).trans hRvs
      have hB : ‖ℛ.bellAt (.slotOut s) (.slotOut t)‖ ≤ 1 :=
        LAppBellWordsAux.norm_bellAt_le_one ℛ (by simpa [TC.Addr.slotOut.injEq] using hst)
      calc ‖ℛ.op1 (.slotOut s) (normWeight (Cv des pat a s r)) *
              ℛ.bellAt (.slotOut s) (.slotOut t) *
              ℛ.op1 (.slotOut s) (normWeight (Cv des pat a s r))‖
          ≤ ‖ℛ.op1 (.slotOut s) (normWeight (Cv des pat a s r))‖ *
              ‖ℛ.bellAt (.slotOut s) (.slotOut t)‖ *
              ‖ℛ.op1 (.slotOut s) (normWeight (Cv des pat a s r))‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (5 / 2) * 1 * (5 / 2) := by gcongr
        _ = 25 / 4 := by norm_num
    rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hmul : ‖slotSignOpCfg (k := k) (X := X) (R := R) s *
        envRegOp (X := X) (R := R) s (ordPairOp (pat s) 1) *
        Ji ℛ des pat a s r .ref *
        EstSample ℛ des pat a s t r‖ ≤ 1 * 1 * 15 * (25 / 4) := by
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul ?_ h4 (norm_nonneg _) (by positivity)
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
      exact (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
    linarith
  calc ‖FtCfg oL rL hoL hrL des pat a t r‖
      ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r s = none),
          ‖(2 : ℂ) • (slotSignOpCfg (k := k) (X := X) (R := R) s *
            envRegOp (X := X) (R := R) s (ordPairOp (pat s) 1) *
            Ji ℛ des pat a s r .ref *
            EstSample ℛ des pat a s t r)‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r s = none),
          (200 : ℝ) := Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter (fun s : Fin L => pat s = false ∧ s < t ∧ r s = none)).card : ℝ) *
          200 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) * 200 := by
        gcongr
        exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
    _ = 200 * (L : ℝ) := by ring

end OnCfg

section OnOut

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]

/-- **`F_t`** (`app:signed`, line 313) on `LC.OmegaOut P R (Lab2 k) (Lab2 k)`. -/
abbrev FtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  FtCfg oL rL hoL hrL des P.pattern a t r

/-- **`F(Y)`** (`app:signed`, line 366) on `LC.OmegaOut P R (Lab2 k) (Lab2 k)`. -/
abbrev FYSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (Y : TC.Addr P.L) (r : SampleSeq P.L des) :
    CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  FYCfg oL rL hoL hrL des P.pattern a Y r

/-- **`F(Y)` with external register `Y : TC.Dat k`** (first factor of `TC.Dat k × LC.OmegaOut`). -/
def FYExt (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (r : SampleSeq P.L des) :
    Matrix (TC.Dat k × LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))
           (TC.Dat k × LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) ℂ :=
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
    (2 : ℂ) •
      (((1 : CMatrix (TC.Dat k)) ⊗ₖ
          (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
            ℛ.op1 (.slotOut s) (Rv des P.pattern a s r))) *
        bellExt ℛ (.slotOut s) *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ ℛ.op1 (.slotOut s) (Rv des P.pattern a s r)))

/-- `G(Y) = F(Y)ᴴ F(Y)` (`app:signed`, line 379). -/
def GExt (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (r : SampleSeq P.L des) :
    Matrix (TC.Dat k × LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k))
           (TC.Dat k × LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) ℂ :=
  (FYExt P R oL rL hoL hrL des a r)ᴴ * FYExt P R oL rL hoL hrL des a r

/-- The single-direction operator `∑_{s ∈ A, r s = none} 2 x_s o_s J_s(R) R_s Z_{v_s} R_s`
(used both for `A_{j, w}` with `Z = |j⟩⟨w|` and for the polarized `T_q` with `Z = |q⟩⟨q|`). -/
def signedFTestMat (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (Z : CMatrix (TC.Dat k)) (r : SampleSeq P.L des) :
    CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
    (2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
      ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Z * Rv des P.pattern a s r))

theorem commute_ordSideOp_FtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    Commute (ordSideOp P R k t) (FtSample P R oL rL hoL hrL des a t r) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  change Commute (ordSideOp P R k t) (∑ s ∈ _, _)
  refine Commute.sum_right _ _ _ fun s hs => ?_
  have hst : s ≠ t := ne_of_lt (Finset.mem_filter.1 hs).2.2.1
  refine Commute.smul_right ?_ _
  have hc1 : Commute (ordSideOp P R k t) (slotSignOp P R s) :=
    envRegOp_commute hst.symm _ _
  have hc2 : Commute (ordSideOp P R k t) (envRegOp (X := Out × P.Junk) (R := R) s
      (ordPairOp (P.pattern s) 1)) :=
    envRegOp_commute hst.symm _ _
  have hc3 : Commute (ordSideOp P R k t) (Ji ℛ des P.pattern a s r .ref) :=
    (commute_Ji_envRegOp_of_ne P oL rL hoL hrL des P.pattern a hst
      (by simp) ⟨by simp, by simp⟩ r (ordPairOp (P.pattern t) 1)).symm
  have hc4 : Commute (ordSideOp P R k t) (EstSample ℛ des P.pattern a s t r) :=
    commute_ordSideOp_EstSample P oL rL hoL hrL des P.pattern a t hst r
  exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4

theorem commute_op1_slotIn_FtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (A : CMatrix (TC.Dat k)) :
    Commute ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 (.slotIn t) A)
      (FtSample P R oL rL hoL hrL des a t r) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  change Commute (ℛ.op1 (.slotIn t) A) (∑ s ∈ _, _)
  refine Commute.sum_right _ _ _ fun s hs => ?_
  have hst : s ≠ t := ne_of_lt (Finset.mem_filter.1 hs).2.2.1
  refine Commute.smul_right ?_ _
  have hc1 : Commute (ℛ.op1 (.slotIn t) A) (slotSignOp P R s) :=
    commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp [hst.symm], by simp⟩ A _
  have hc2 : Commute (ℛ.op1 (.slotIn t) A) (envRegOp (X := Out × P.Junk) (R := R) s
      (ordPairOp (P.pattern s) 1)) :=
    commute_op1_envRegOp_of_ne P oL rL hoL hrL ⟨by simp [hst.symm], by simp⟩ A _
  have hc3 : Commute (ℛ.op1 (.slotIn t) A) (Ji ℛ des P.pattern a s r .ref) := by
    rw [Ji, sampleJ_eq ℛ (by simp)]
    refine Commute.smul_right ?_ _
    have hCu := ℛ.op1_commute (by simp [TC.Addr.slotIn.injEq, hst.symm] :
      TC.Addr.slotIn t ≠ TC.Addr.slotIn s) A (Cu des P.pattern a s r)
    have hB : Commute (ℛ.op1 (.slotIn t) A) (ℛ.bellAt .ref (.slotIn s)) := by
      rw [ℛ.bellAt_eq_sum_pauli (by simp : TC.Addr.ref ≠ TC.Addr.slotIn s)]
      refine Commute.smul_right (Commute.sum_right _ _ _ fun M _ => ?_) _
      exact (ℛ.op1_commute (by simp) A _).mul_right
        (ℛ.op1_commute (by simp [TC.Addr.slotIn.injEq, hst.symm]) A _)
    have hO : Commute (ℛ.op1 (.slotIn t) A) (ℛ.op2 .ref (.slotIn s) 1) := by
      rw [ℛ.op2_one (by simp)]
      exact (ℛ.op1_commute (by simp) A _).mul_right
        (ℛ.op1_commute (by simp [TC.Addr.slotIn.injEq, hst.symm]) A _)
    exact (hCu.mul_right (hB.sub_right (hO.smul_right _))).mul_right hCu
  have hc4 : Commute (ℛ.op1 (.slotIn t) A) (EstSample ℛ des P.pattern a s t r) := by
    rw [EstSample, sampleE]
    have hR := ℛ.op1_commute (by simp : TC.Addr.slotIn t ≠ TC.Addr.slotOut s) A
      (normWeight (Cv des P.pattern a s r))
    have hB : Commute (ℛ.op1 (.slotIn t) A) (ℛ.bellAt (.slotOut s) (.slotOut t)) := by
      rw [ℛ.bellAt_eq_sum_pauli (by simp [TC.Addr.slotOut.injEq, hst])]
      refine Commute.smul_right (Commute.sum_right _ _ _ fun M _ => ?_) _
      exact (ℛ.op1_commute (by simp) A _).mul_right (ℛ.op1_commute (by simp) A _)
    exact (hR.mul_right hB).mul_right hR
  exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4

theorem commute_envRegOp_FtSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (t j : Fin P.L) (hj : j ≠ t)
    (hjt : P.pattern j = true ∨ t ≤ j) (r : SampleSeq P.L des)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (envRegOp (X := Out × P.Junk) (R := R) j M)
      (FtSample P R oL rL hoL hrL des a t r) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  change Commute (envRegOp (X := Out × P.Junk) (R := R) j M) (∑ s ∈ _, _)
  refine Commute.sum_right _ _ _ fun s hs => ?_
  have ⟨hsA, hst, _⟩ := (Finset.mem_filter.1 hs).2
  have hjs : j ≠ s := by
    intro h; subst h
    rcases hjt with h1 | h2
    · rw [hsA] at h1; cases h1
    · exact not_lt.2 h2 hst
  refine Commute.smul_right ?_ _
  have hc1 := envRegOp_commute (X := Out × P.Junk) (R := R) hjs M (ordSignOp k)
  have hc2 := envRegOp_commute (X := Out × P.Junk) (R := R) hjs M (ordPairOp (P.pattern s) 1)
  have hc3 := (commute_Ji_envRegOp_of_ne P oL rL hoL hrL des P.pattern a hjs.symm
    (by simp : TC.Addr.ref ≠ TC.Addr.slotIn s) ⟨by simp, by simp⟩ r M).symm
  have hc4 := (commute_EstSample_envRegOp_of_ne P oL rL hoL hrL des P.pattern a
    (ne_of_lt hst) hjs.symm hj.symm r M).symm
  exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4

theorem commute_ordSideOp_FYSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (t : Fin P.L) (ht : P.pattern t = true)
    (r : SampleSeq P.L des) :
    Commute (ordSideOp P R k t) (FYSample P R oL rL hoL hrL des a (.slotOut t) r) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  change Commute (ordSideOp P R k t) (∑ s ∈ _, _)
  refine Commute.sum_right _ _ _ fun s hs => ?_
  have hsA : P.pattern s = false := (Finset.mem_filter.1 hs).2.1
  have hst : s ≠ t := fun h => by subst h; rw [hsA] at ht; cases ht
  refine Commute.smul_right ?_ _
  have hc1 : Commute (ordSideOp P R k t) (slotSignOp P R s) :=
    envRegOp_commute hst.symm _ _
  have hc2 : Commute (ordSideOp P R k t) (envRegOp (X := Out × P.Junk) (R := R) s
      (ordPairOp (P.pattern s) 1)) :=
    envRegOp_commute hst.symm _ _
  have hc3 : Commute (ordSideOp P R k t) (Ji ℛ des P.pattern a s r .ref) :=
    (commute_Ji_envRegOp_of_ne P oL rL hoL hrL des P.pattern a hst
      (by simp) ⟨by simp, by simp⟩ r (ordPairOp (P.pattern t) 1)).symm
  have hc4 : Commute (ordSideOp P R k t)
      (sampleE ℛ (.slotOut s) (.slotOut t) (Cv des P.pattern a s r)) :=
    commute_ordSideOp_EstSample P oL rL hoL hrL des P.pattern a t hst r
  exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4

theorem commute_envRegOp_FYSample (oL : TC.Lens (Out × P.Junk) (TC.Dat k))
    (rL : TC.Lens R (TC.Dat k)) (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (t j : Fin P.L) (ht : P.pattern t = true)
    (hj : P.pattern j = true) (hjt : j ≠ t) (r : SampleSeq P.L des)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (envRegOp (X := Out × P.Junk) (R := R) j M)
      (FYSample P R oL rL hoL hrL des a (.slotOut t) r) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  change Commute (envRegOp (X := Out × P.Junk) (R := R) j M) (∑ s ∈ _, _)
  refine Commute.sum_right _ _ _ fun s hs => ?_
  have hsA : P.pattern s = false := (Finset.mem_filter.1 hs).2.1
  have hst : s ≠ t := fun h => by subst h; rw [hsA] at ht; cases ht
  have hjs : j ≠ s := fun h => by subst h; rw [hsA] at hj; cases hj
  refine Commute.smul_right ?_ _
  have hc1 := envRegOp_commute (X := Out × P.Junk) (R := R) hjs M (ordSignOp k)
  have hc2 := envRegOp_commute (X := Out × P.Junk) (R := R) hjs M (ordPairOp (P.pattern s) 1)
  have hc3 := (commute_Ji_envRegOp_of_ne P oL rL hoL hrL des P.pattern a hjs.symm
    (by simp : TC.Addr.ref ≠ TC.Addr.slotIn s) ⟨by simp, by simp⟩ r M).symm
  have hc4 := (commute_EstSample_envRegOp_of_ne P oL rL hoL hrL des P.pattern a
    hst hjs.symm hjt.symm r M).symm
  exact ((hc1.mul_right hc2).mul_right hc3).mul_right hc4

private theorem norm_one_kron_le {c Ω : Type*} [Fintype c] [DecidableEq c]
    [Fintype Ω] [DecidableEq Ω] (A : Matrix Ω Ω ℂ) :
    ‖(1 : Matrix c c ℂ) ⊗ₖ A‖ ≤ ‖A‖ := by
  refine TC.norm_le_of_sum_norm_sq_le (norm_nonneg A) fun v => ?_
  have hrow : ∀ p : c × Ω, (((1 : Matrix c c ℂ) ⊗ₖ A) *ᵥ v) p =
      (A *ᵥ fun ω => v (p.1, ω)) p.2 := by
    intro ⟨i, ω⟩
    simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
  simp_rw [hrow, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => TC.sum_norm_sq_mulVec_le A (fun ω => v (i, ω))

theorem norm_FYExt_le (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) {lam : ℝ}
    (ha : 0 ≤ a) (hlam0 : 0 ≤ lam) (hlam8 : lam ≤ 1 / 8)
    (hbd : a * (P.L : ℝ) ≤ 2 * lam * (2 : ℝ) ^ k) (r : SampleSeq P.L des) :
    ‖FYExt P R oL rL hoL hrL des a r‖ ≤ 200 * (P.L : ℝ) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hterm : ∀ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
      ‖(2 : ℂ) •
        (((1 : CMatrix (TC.Dat k)) ⊗ₖ
            (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
              ℛ.op1 (.slotOut s) (Rv des P.pattern a s r))) *
          bellExt ℛ (.slotOut s) *
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ ℛ.op1 (.slotOut s) (Rv des P.pattern a s r)))‖ ≤ 200 := by
    intro s _
    have hRv : ‖Rv des P.pattern a s r‖ ≤ 5 / 2 := by
      linarith [norm_Rv_le des P.pattern a ha hlam0 hbd s r]
    have hRop : ‖ℛ.op1 (.slotOut s) (Rv des P.pattern a s r)‖ ≤ 5 / 2 :=
      (LAppBellWordsAux.norm_op1_le ℛ _ _).trans hRv
    have hL1 : ‖slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
        ℛ.op1 (.slotOut s) (Rv des P.pattern a s r)‖ ≤ 1 * 1 * 15 * (5 / 2) := by
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ hRop (norm_nonneg _) (by positivity))
      refine (norm_mul_le _ _).trans (mul_le_mul ?_
        (norm_Ji_le_fifteen ℛ des P.pattern a ha hlam0 hlam8 hbd s r (by simp))
        (norm_nonneg _) (by positivity))
      exact (norm_mul_le _ _).trans
        (mul_le_mul (norm_slotSignOpCfg_le s) (norm_ordSideOp_le P R s) (norm_nonneg _) zero_le_one)
    rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hmul : ‖((1 : CMatrix (TC.Dat k)) ⊗ₖ
          (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
            ℛ.op1 (.slotOut s) (Rv des P.pattern a s r))) *
        bellExt ℛ (.slotOut s) *
        ((1 : CMatrix (TC.Dat k)) ⊗ₖ ℛ.op1 (.slotOut s) (Rv des P.pattern a s r))‖ ≤
        (1 * 1 * 15 * (5 / 2)) * 1 * (5 / 2) := by
      refine (norm_mul_le _ _).trans (mul_le_mul ?_
        ((norm_one_kron_le _).trans hRop) (norm_nonneg _) (by positivity))
      refine (norm_mul_le _ _).trans (mul_le_mul
        ((norm_one_kron_le _).trans hL1) (norm_bellExt_le_one ℛ _) (norm_nonneg _) (by positivity))
    linarith
  calc ‖FYExt P R oL rL hoL hrL des a r‖
      ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none), _ :=
        norm_sum_le _ _
    _ ≤ ∑ _s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          (200 : ℝ) := Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none)).card : ℝ) *
          200 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P.L : ℝ) * 200 := by
        gcongr
        exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
    _ = 200 * (P.L : ℝ) := by ring

/-- **Exact identity `F(Y)(|z⟩ ⊗ η) = n⁻¹ ∑_j |j⟩ ⊗ A_{j, z̄} η`** (`sampling.tex` lines 394–397). -/
theorem FYExt_mulVec_kron (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
    (hoL : oL.Lawful) (hrL : rL.Lawful)
    (des : Design (TC.Dat k)) (a : ℝ) (r : SampleSeq P.L des)
    (z : TC.Dat k → ℂ) (η : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ p : TC.Dat k × LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k),
        ‖(FYExt P R oL rL hoL hrL des a r *ᵥ (fun q => z q.1 * η q.2)) p‖ ^ 2 =
      ((2 : ℝ) ^ k)⁻¹ ^ 2 *
        ∑ j : TC.Dat k, ∑ ω,
          ‖(signedFTestMat P R oL rL hoL hrL des a
              (Matrix.vecMulVec (Pi.single j (1 : ℂ)) (star (star z))) r *ᵥ η) ω‖ ^ 2 := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hpoint : ∀ (j : TC.Dat k) (ω : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)),
      (FYExt P R oL rL hoL hrL des a r *ᵥ (fun q => z q.1 * η q.2)) (j, ω) =
        (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ *
          (signedFTestMat P R oL rL hoL hrL des a
            (Matrix.vecMulVec (Pi.single j (1 : ℂ)) (star (star z))) r *ᵥ η) ω := by
    intro j ω
    have hterm : ∀ s : Fin P.L,
        ((((1 : CMatrix (TC.Dat k)) ⊗ₖ
            (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
              ℛ.op1 (.slotOut s) (Rv des P.pattern a s r))) *
          bellExt ℛ (.slotOut s) *
          ((1 : CMatrix (TC.Dat k)) ⊗ₖ ℛ.op1 (.slotOut s) (Rv des P.pattern a s r))) *ᵥ
          (fun q => z q.1 * η q.2)) (j, ω) =
        (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ *
          ((slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
            ℛ.op1 (.slotOut s) (Rv des P.pattern a s r *
              Matrix.vecMulVec (Pi.single j (1 : ℂ)) (star (star z)) *
              Rv des P.pattern a s r)) *ᵥ η) ω := by
      intro s
      rw [star_star, bellExt_eq_sum]
      set L := slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
        ℛ.op1 (.slotOut s) (Rv des P.pattern a s r)
      set RvO := ℛ.op1 (.slotOut s) (Rv des P.pattern a s r)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      congr 1
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec, Finset.sum_apply]
      have hmid :
          ∑ i : TC.Dat k, ((((1 : CMatrix (TC.Dat k)) ⊗ₖ L) *
              (∑ l : TC.Dat k,
                Matrix.single i l (1 : ℂ) ⊗ₖ ℛ.op1 (.slotOut s) (Matrix.single i l 1)) *
              ((1 : CMatrix (TC.Dat k)) ⊗ₖ RvO)) *ᵥ (fun q => z q.1 * η q.2)) (j, ω) =
          ((L * (∑ l : TC.Dat k, z l • ℛ.op1 (.slotOut s) (Matrix.single j l 1)) * RvO) *ᵥ η) ω := by
        have hstep1 : ∀ i : TC.Dat k,
            (((1 : CMatrix (TC.Dat k)) ⊗ₖ L) *
              (∑ l : TC.Dat k,
                Matrix.single i l (1 : ℂ) ⊗ₖ ℛ.op1 (.slotOut s) (Matrix.single i l 1)) *
              ((1 : CMatrix (TC.Dat k)) ⊗ₖ RvO)) =
            ∑ l : TC.Dat k,
              Matrix.single i l (1 : ℂ) ⊗ₖ
                (L * ℛ.op1 (.slotOut s) (Matrix.single i l 1) * RvO) := by
          intro i
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        simp_rw [hstep1, Matrix.sum_mulVec, Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec, Finset.sum_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
            Matrix.single_apply, true_and, Fintype.sum_prod_type, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_eq_single l]
          · simp only [ite_true, one_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          · intro i' _ hne; exact Finset.sum_eq_zero fun ω' _ => by simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ l) h
        · intro i _ hne
          refine Finset.sum_eq_zero fun l _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.single_apply,
            Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
            simp [hne, hne.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hmid]
      have hvec : Matrix.vecMulVec (Pi.single j (1 : ℂ)) z =
          ∑ l : TC.Dat k, z l • Matrix.single j l (1 : ℂ) := by
        ext a b
        simp only [Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.single_apply, smul_eq_mul, Pi.single_apply]
        by_cases ha : a = j
        · subst ha; simp [mul_comm]
        · rw [if_neg ha, zero_mul]
          exact (Finset.sum_eq_zero fun l _ => by simp [Ne.symm ha]).symm
      rw [hvec]
      have hlin : ∑ l : TC.Dat k, z l • ℛ.op1 (.slotOut s) (Matrix.single j l 1) =
          ℛ.op1 (.slotOut s) (∑ l : TC.Dat k, z l • Matrix.single j l 1) := by
        rw [ℛ.op1_sum]; refine Finset.sum_congr rfl fun l _ => (ℛ.op1_smul _ _ _).symm
      rw [hlin, show L * ℛ.op1 (.slotOut s) (∑ l : TC.Dat k, z l • Matrix.single j l 1) * RvO =
        slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
          (RvO * ℛ.op1 (.slotOut s) (∑ l : TC.Dat k, z l • Matrix.single j l 1) * RvO) by
            dsimp only [L, RvO]; simp only [Matrix.mul_assoc]]
      congr 2; dsimp only [RvO]; rw [← ℛ.op1_mul, ← ℛ.op1_mul]
    rw [FYExt, Matrix.sum_mulVec, Finset.sum_apply, signedFTestMat, Matrix.sum_mulVec,
      Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hterm s,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [hpoint j ω, norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), inv_pow]

end OnOut

end DefsF

/-! ### Arbitrary box-`B` supply model (`sampling.tex` lines 322, 579) -/

section BSlotModel

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]

/-- Protocol slot operators matching `LC.boxA2 S p 0 H Y θ` at `A` slots and arbitrary isometric
box-`B` operators (including arbitrary, possibly correlated, Bell-pair supplies stored in `P.Mem`
or in the non-`.ref` part of `R`) at `B` slots. -/
structure BSlotData (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (S : TC.Sectors k D) (p : ℝ) (H Y : LC.PIdx k) (θ : LC.Theta2 k) where
  /-- Slot operator at each slot `i : Fin P.L`. -/
  slotOps : Fin P.L → CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k))
  /-- Every `A` slot calls `LC.boxA2 S p 0 H Y θ`. -/
  hA_slot : ∀ i, P.pattern i = false →
    slotOps i = LC.slotOp P R (LC.boxA2 S p 0 H Y θ) 0 i
  /-- Every `B` slot is a partial isometry on blank register `i`. -/
  hB_iso : ∀ i, P.pattern i = true →
    (slotOps i)ᴴ * slotOps i = LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i
  /-- Every `B` slot commutes with every other environment register `j ≠ i`. -/
  hB_comm_env : ∀ i j, P.pattern i = true → j ≠ i →
    ∀ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (slotOps i) (envRegOp (X := Fin D × P.Mem) (R := R) j M)
  /-- Every `B` slot commutes with the reference register `.ref`. -/
  hB_comm_ref : ∀ i, P.pattern i = true → ∀ A : CMatrix (TC.Dat k),
    Commute (slotOps i)
      ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL
        TC.Lens.Lawful.empty hrL).op1 .ref A)
  /-- Every `B` slot writes only box-`B` labels (`Sum.inr _`) into register `i`. -/
  hB_side : ∀ i ω' ω, P.pattern i = true → slotOps i ω' ω ≠ 0 →
    ∃ l : LC.Lab2 k, ω'.2.2 i = some (Sum.inr l)

/-- Any standard isometric box `VB` induces a `BSlotData`. -/
def BSlotData.ofVB (P : TC.Protocol D In Out) (R : Type) [Fintype R] [DecidableEq R]
    (rL : TC.Lens R (TC.Dat k)) (hrL : rL.Lawful)
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1) :
    BSlotData P R rL hrL S p H Y θ where
  slotOps := LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB
  hA_slot i hi := by
    ext ω' ω
    simp only [LC.slotOp_apply]
    split_ifs with h
    · cases ω'.2.2 i with
      | none => rfl
      | some l =>
        cases l with
        | inl a => simp [TC.Protocol.slotKraus, hi]
        | inr b => simp [TC.Protocol.slotKraus, hi]
    · rfl
  hB_iso i _ :=
    LC.slotOp_adj_mul P _ _
      (LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H Y θ) hB i
  hB_comm_env i j _ hji M := (envRegOp_commute_slotOp P R _ _ hji M).symm
  hB_comm_ref i _ A := by
    ext ω' ω
    have hop : ∀ x y : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
          (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL
          TC.Lens.Lawful.empty hrL).op1 .ref A) x y =
        if x.1 = y.1 ∧ x.2.2 = y.2.2 then (rL.link x.2.1 y.2.1).elim 0 (fun p => A p.1 p.2)
        else 0 := by
      intro x y
      simp only [TC.Regs.op1_apply, TC.Regs.cfg, TC.cfgLens, TC.refEnvLens, TC.Lens.snd,
        TC.Lens.fst, TC.Lens.link]
      cases hgx : rL.get x.2.1 <;> cases hgy : rL.get y.2.1 <;>
        by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.2 = y.2.2 <;>
        simp only [h1, h2, hgx, hgy, true_and, false_and, and_true, and_false,
          Option.bind_none, Option.bind_some, Option.elim_none, Option.elim_some,
          Prod.mk.injEq, ite_true, ite_false, ite_self]
      all_goals
        try rfl
        try (rename_i v1 v2; by_cases hs : rL.set x.2.1 v2 = y.2.1 <;> simp [Prod.ext_iff, h1, h2, hs])
        try simp [Prod.ext_iff, h1, h2]
    simp only [Matrix.mul_apply, hop]
    have hL : ∑ x, LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i ω' x *
        (if x.1 = ω.1 ∧ x.2.2 = ω.2.2 then (rL.link x.2.1 ω.2.1).elim 0 (fun p => A p.1 p.2) else 0) =
        if ω'.1.2 = ω.1.2 ∧ Function.update ω'.2.2 i none = ω.2.2 then
          (ω'.2.2 i).elim 0 (fun l =>
            P.slotKraus (TC.krausOf (LC.boxA2 S p 0 H Y θ)) (TC.krausOf VB) i l ω'.1.1 ω.1.1) *
          (rL.link ω'.2.1 ω.2.1).elim 0 (fun p => A p.1 p.2)
        else 0 := by
      rw [Finset.sum_eq_single (ω.1, ω'.2.1, ω.2.2)]
      · simp only [LC.slotOp_apply, true_and, and_true, ite_true]
        split_ifs <;> simp
      · intro x _ hne
        simp only [LC.slotOp_apply]
        by_cases h1 : x.1 = ω.1 ∧ x.2.2 = ω.2.2
        · have hx2 : x.2.1 ≠ ω'.2.1 := fun heq => hne <| by
            rcases x with ⟨a, b, c⟩; dsimp only at h1 heq; exact Prod.ext h1.1 (Prod.ext heq h1.2)
          simp [h1, hx2.symm]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ∑ x,
        (if ω'.1 = x.1 ∧ ω'.2.2 = x.2.2 then (rL.link ω'.2.1 x.2.1).elim 0 (fun p => A p.1 p.2) else 0) *
        LC.slotOp P R (LC.boxA2 S p 0 H Y θ) VB i x ω =
        if ω'.1.2 = ω.1.2 ∧ Function.update ω'.2.2 i none = ω.2.2 then
          (rL.link ω'.2.1 ω.2.1).elim 0 (fun p => A p.1 p.2) *
          (ω'.2.2 i).elim 0 (fun l =>
            P.slotKraus (TC.krausOf (LC.boxA2 S p 0 H Y θ)) (TC.krausOf VB) i l ω'.1.1 ω.1.1)
        else 0 := by
      rw [Finset.sum_eq_single (ω'.1, ω.2.1, ω'.2.2)]
      · simp only [LC.slotOp_apply, true_and, and_true, ite_true]
        split_ifs <;> simp
      · intro x _ hne
        simp only [LC.slotOp_apply]
        by_cases h1 : ω'.1 = x.1 ∧ ω'.2.2 = x.2.2
        · have hx2 : x.2.1 ≠ ω.2.1 := fun heq => hne <| by
            rcases x with ⟨a, b, c⟩; dsimp only at h1 heq; exact Prod.ext h1.1.symm (Prod.ext heq h1.2.symm)
          simp [h1, hx2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    split_ifs <;> ring
  hB_side i ω' ω hi hne := by
    rw [LC.slotOp_apply] at hne
    split_ifs at hne with h
    · cases hl : ω'.2.2 i with
      | none => simp [hl] at hne
      | some l =>
        cases l with
        | inl a => simp [hl, TC.Protocol.slotKraus, hi] at hne
        | inr b => exact ⟨b, rfl⟩
    · simp at hne

section GenRuns

variable (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  {rL : TC.Lens R (TC.Dat k)} {hrL : rL.Lawful}
  {S : TC.Sectors k D} {p : ℝ} {H Y : LC.PIdx k} {θ : LC.Theta2 k}
  {Rec : Fin P.L → Type} [∀ j, Fintype (Rec j)]
  (dev : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec)
  (bs : BSlotData P R rL hrL S p H Y θ)

/-- Slot operator followed by a record-device measurement, for arbitrary `BSlotData`. -/
def genDevSlot (r : (j : Fin P.L) → Rec j) (j : Fin P.L) :
    CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) :=
  envRegOp (X := Fin D × P.Mem) (R := R) j (dev.kraus j r (r j)) * bs.slotOps j

/-- Record-projected history at time `t` for arbitrary `BSlotData`. -/
def genDevHistory (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) (t : ℕ) :
    LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  LC.historyWith P (genDevSlot P dev bs r) ψ t

/-- Record-projected output for arbitrary `BSlotData`. -/
def genDevFinal (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) :
    LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  LC.finalWith P (genDevSlot P dev bs r) ψ

/-- Unnormalized mass of record sequence `r` for arbitrary `BSlotData`. -/
def genDevMass (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) : ℝ :=
  ∑ ω, ‖genDevFinal P dev bs ψ r ω‖ ^ 2

theorem genDevMass_nonneg (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) :
    0 ≤ genDevMass P dev bs ψ r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def dummyVB (k D : ℕ) : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ :=
  let l₀ : LC.Lab2 k := LC.Lab2.ord 0 (fun _ => 0) (fun _ => 0)
  Matrix.of fun p d' => if p.1 = d' ∧ p.2 = l₀ then 1 else 0

private theorem dummyVB_iso (k D : ℕ) : (dummyVB k D)ᴴ * dummyVB k D = 1 := by
  let l₀ : LC.Lab2 k := LC.Lab2.ord 0 (fun _ => 0) (fun _ => 0)
  ext d₁ d₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dummyVB, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single d₁]
  · rw [Finset.sum_eq_single l₀]
    · by_cases h : d₁ = d₂ <;> simp [h, l₀]
    · intro l _ hl; simp [hl, l₀]
    · intro h; exact absurd (Finset.mem_univ l₀) h
  · intro d _ hd
    refine Finset.sum_eq_zero fun l _ => by simp [hd]
  · intro h; exact absurd (Finset.mem_univ d₁) h

private theorem BSlotData.slotOps_iso (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin P.L) :
    (bs.slotOps i)ᴴ * bs.slotOps i = LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i := by
  cases hi : P.pattern i
  · rw [bs.hA_slot i hi]
    have hEq : LC.slotOp P R (LC.boxA2 S p 0 H Y θ) 0 i =
        LC.slotOp P R (LC.boxA2 S p 0 H Y θ) (dummyVB k D) i := by
      ext ω' ω
      simp only [LC.slotOp_apply]
      split_ifs with h
      · cases ω'.2.2 i with
        | none => rfl
        | some l =>
          cases l with
          | inl a => simp [TC.Protocol.slotKraus, hi]
          | inr b => simp [TC.Protocol.slotKraus, hi]
      · rfl
    rw [hEq]
    exact LC.slotOp_adj_mul P _ _
      (LC.boxA2_iso S hp (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) H Y θ)
      (dummyVB_iso k D) i
  · exact bs.hB_iso i hi

private theorem BSlotData.slotOps_comm_env (i j : Fin P.L) (hji : j ≠ i)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (bs.slotOps i) (envRegOp (X := Fin D × P.Mem) (R := R) j M) := by
  cases hi : P.pattern i
  · rw [bs.hA_slot i hi]
    exact (envRegOp_commute_slotOp P R _ _ hji M).symm
  · exact bs.hB_comm_env i j hi hji M

private theorem BSlotData.slotOps_blank_mulVec (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin P.L)
    {w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ}
    (hw : ∀ ω, ω.2.2 i ≠ none → w ω = 0) :
    ∑ ω, ‖(bs.slotOps i *ᵥ w) ω‖ ^ 2 = ∑ ω, ‖w ω‖ ^ 2 := by
  have hiso := bs.slotOps_iso P hp i
  have hbw : LC.blankProj P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ w = w := by
    funext ω
    rw [LC.blankProj_mulVec_apply]
    split_ifs with h
    · rfl
    · exact (hw ω h).symm
  have hsq : ∀ v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ((∑ ω, ‖v ω‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => by
    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  apply Complex.ofReal_injective
  rw [hsq, hsq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hiso, hbw]

private theorem genDevHistory_congr (ψ : In × R → ℂ) {r r' : (j : Fin P.L) → Rec j} {t : ℕ}
    (h : ∀ j : Fin P.L, (j : ℕ) < t → r j = r' j) :
    genDevHistory P dev bs ψ r t = genDevHistory P dev bs ψ r' t := by
  refine LC.historyWith_congr P ψ fun j hj => ?_
  have hr : r j = r' j := h j hj
  have hkr : dev.kraus j r = dev.kraus j r' :=
    dev.adapted j r r' fun i hi => h i (lt_trans hi hj)
  simp only [genDevSlot, hr, hkr]

private theorem genDevHistory_blank_aux (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) :
    ∀ (t : ℕ) (j : Fin P.L), t ≤ (j : ℕ) → ∀ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
      ω.2.2 j ≠ none → genDevHistory P dev bs ψ r t ω = 0 := by
  intro t
  induction t with
  | zero =>
    intro j _ ω hω
    change LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ ω = 0
    simp only [LC.initVec]
    split_ifs with h
    · exact absurd (congrFun h j) hω
    · rfl
  | succ t ih =>
    intro j hj ω hω
    rw [genDevHistory]
    by_cases ht : t < P.L
    · rw [LC.historyWith_succ P _ ψ ht]
      have htj : (⟨t, ht⟩ : Fin P.L) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      let Pnone : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
        Matrix.diagonal fun c => if c = none then 1 else 0
      have hcomm1 : Commute (envRegOp (X := Fin D × P.Mem) (R := R) j Pnone)
          (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩) :=
        envRegOp_commute_midOp P R j ⟨t, ht⟩ Pnone
      have hcomm2 : Commute (envRegOp (X := Fin D × P.Mem) (R := R) j Pnone)
          (envRegOp (X := Fin D × P.Mem) (R := R) ⟨t, ht⟩ (dev.kraus ⟨t, ht⟩ r (r ⟨t, ht⟩))) :=
        envRegOp_commute htj.symm _ _
      have hcomm3 : Commute (envRegOp (X := Fin D × P.Mem) (R := R) j Pnone)
          (bs.slotOps ⟨t, ht⟩) :=
        (bs.slotOps_comm_env P ⟨t, ht⟩ j htj.symm Pnone).symm
      have hfix : envRegOp (X := Fin D × P.Mem) (R := R) j Pnone *ᵥ
          genDevHistory P dev bs ψ r t = genDevHistory P dev bs ψ r t := by
        funext ω'
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω']
        · simp only [envRegOp_apply, true_and, Pnone, Matrix.diagonal_apply_eq]
          by_cases hn : ω'.2.2 j = none
          · simp [hn]
          · simp [hn, ih j (by omega) ω' hn]
        · intro ω'' _ hne
          rw [envRegOp_apply]
          split_ifs with heq
          · have hns : ω'.2.2 j ≠ ω''.2.2 j := fun hs => hne <| by
              rcases ω' with ⟨a, b, c⟩; rcases ω'' with ⟨a', b', c'⟩
              dsimp only at heq hs; obtain ⟨rfl, rfl, hf⟩ := heq
              congr 2; funext i
              by_cases hi : i = j
              · subst hi; exact hs.symm
              · have := congrFun hf i; simp [hi] at this; exact this.symm
            simp [Pnone, Matrix.diagonal_apply_ne _ hns]
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hstep : envRegOp (X := Fin D × P.Mem) (R := R) j Pnone *ᵥ
          (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *ᵥ
            (genDevSlot P dev bs r ⟨t, ht⟩ *ᵥ genDevHistory P dev bs ψ r t)) =
          LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *ᵥ
            (genDevSlot P dev bs r ⟨t, ht⟩ *ᵥ genDevHistory P dev bs ψ r t) := by
        simp only [Matrix.mulVec_mulVec]
        rw [← Matrix.mul_assoc, hcomm1.eq, genDevSlot, Matrix.mul_assoc,
          ← Matrix.mul_assoc (envRegOp j Pnone), hcomm2.eq,
          Matrix.mul_assoc (envRegOp ⟨t, ht⟩ _), hcomm3.eq,
          ← Matrix.mul_assoc (envRegOp ⟨t, ht⟩ _), ← Matrix.mul_assoc (LC.midOp _ _ _ _ _),
          ← Matrix.mulVec_mulVec, hfix]
      have hval := congrFun hstep ω
      have hlhs : (envRegOp (X := Fin D × P.Mem) (R := R) j Pnone *ᵥ
          (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *ᵥ
            (genDevSlot P dev bs r ⟨t, ht⟩ *ᵥ genDevHistory P dev bs ψ r t))) ω = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun ω'' _ => ?_
        rw [envRegOp_apply]
        split_ifs with heq
        · by_cases hs : ω.2.2 j = ω''.2.2 j
          · simp [Pnone, Matrix.diagonal_apply, ← hs, hω]
          · simp [Pnone, Matrix.diagonal_apply, hs]
        · simp
      rw [hlhs] at hval
      exact hval.symm
    · rw [LC.historyWith_succ_of_le P _ ψ (le_of_not_gt ht)]; exact ih j (by omega) ω hω

private theorem norm_midOp_mulVec (j : Fin P.L)
    (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ ω, ‖(LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j *ᵥ w) ω‖ ^ 2 = ∑ ω, ‖w ω‖ ^ 2 := by
  have hu : (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j)ᴴ *
      LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j = 1 := by
    rw [LC.midOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      show (P.mid j)ᴴ * P.mid j = 1 from (P.mid_unitary j).1, Matrix.one_kronecker_one]
  apply Complex.ofReal_injective
  have hsq : ∀ v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ((∑ ω, ‖v ω‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => by
    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  rw [hsq, hsq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    show (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j)ᴴ * LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) j = 1 from hu,
    Matrix.one_mulVec]

private theorem norm_postOp_mulVec (w : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) :
    ∑ ω, ‖(LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ w) ω‖ ^ 2 = ∑ ω, ‖w ω‖ ^ 2 := by
  have hu : (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k))ᴴ *
      LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) = 1 := by
    rw [LC.postOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      show (P.post)ᴴ * P.post = 1 from P.post_iso, Matrix.one_kronecker_one]
  have hsq : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ),
      ∑ ω, ‖v ω‖ ^ 2 = (star v ⬝ᵥ v).re := fun v => by
    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]; norm_cast
  rw [hsq (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ w), hsq w,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]

open Classical in
private theorem sum_genDevHistory_norm_prefix (hp : p ∈ Set.Icc (0 : ℝ) 1) (ψ : In × R → ℂ)
    (r₀ : (j : Fin P.L) → Rec j) (t : ℕ) :
    ∀ (s : ℕ) (_ : t ≤ s) (_ : s ≤ P.L),
      ∑ r ∈ Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
          (∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j) ∧
          (∀ j : Fin P.L, s ≤ (j : ℕ) → r j = r₀ j)),
        ∑ ω, ‖genDevHistory P dev bs ψ r s ω‖ ^ 2 =
      ∑ ω, ‖genDevHistory P dev bs ψ r₀ t ω‖ ^ 2 := by
  classical
  intro s
  induction s with
  | zero =>
    intro ht _
    have h0 : t = 0 := by omega
    subst h0
    have hfilt : Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
        (∀ j : Fin P.L, (j : ℕ) < 0 → r j = r₀ j) ∧
        (∀ j : Fin P.L, 0 ≤ (j : ℕ) → r j = r₀ j)) = {r₀} := by
      ext r; simp [funext_iff]
    rw [hfilt, Finset.sum_singleton]
  | succ s ih =>
    intro ht hs
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have hfilt : Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
          (∀ j : Fin P.L, (j : ℕ) < s + 1 → r j = r₀ j) ∧
          (∀ j : Fin P.L, s + 1 ≤ (j : ℕ) → r j = r₀ j)) = {r₀} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; funext j
          by_cases hj : (j : ℕ) < s + 1
          · exact h1 j hj
          · exact h2 j (Nat.le_of_not_lt hj)
        · rintro rfl; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      rw [hfilt, Finset.sum_singleton]
    · have hts : t ≤ s := by omega
      have hsL : s < P.L := by omega
      let i : Fin P.L := ⟨s, hsL⟩
      let Fs := Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
        (∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j) ∧
        (∀ j : Fin P.L, s ≤ (j : ℕ) → r j = r₀ j))
      let Fs1 := Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
        (∀ j : Fin P.L, (j : ℕ) < t → r j = r₀ j) ∧
        (∀ j : Fin P.L, s + 1 ≤ (j : ℕ) → r j = r₀ j))
      have hsplit : ∑ r ∈ Fs1, ∑ ω, ‖genDevHistory P dev bs ψ r (s + 1) ω‖ ^ 2 =
          ∑ r ∈ Fs, ∑ x : Rec i,
            ∑ ω, ‖genDevHistory P dev bs ψ (Function.update r i x) (s + 1) ω‖ ^ 2 := by
        conv_rhs => rw [← Finset.sum_product']
        refine Finset.sum_nbij'
          (fun (r : (j : Fin P.L) → Rec j) => (Function.update r i (r₀ i), r i))
          (fun (p : ((j : Fin P.L) → Rec j) × Rec i) => Function.update p.1 i p.2)
          ?_ ?_ ?_ ?_ ?_
        · intro r hr
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hr).2
          refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩,
            Finset.mem_univ _⟩
          · intro j hj; dsimp only
            rw [Function.update_of_ne (fun heq => by subst heq; dsimp [i] at hj; omega)]
            exact h1 j hj
          · intro j hj; dsimp only
            by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji]
              exact h2 j (by have : (j : ℕ) ≠ s := fun h => hji (Fin.ext h); omega)
        · intro p hp
          obtain ⟨hp1, _⟩ := Finset.mem_product.1 hp
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hp1).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro j hj; dsimp only
            rw [Function.update_of_ne (fun heq => by subst heq; dsimp [i] at hj; omega)]
            exact h1 j hj
          · intro j hj; dsimp only
            rw [Function.update_of_ne (fun heq => by subst heq; dsimp [i] at hj; omega)]
            exact h2 j (by omega)
        · intro r _; dsimp only; funext j; by_cases hj : j = i <;> simp [hj]
        · intro p hp
          obtain ⟨hp1, _⟩ := Finset.mem_product.1 hp
          have hri : p.1 i = r₀ i := (Finset.mem_filter.1 hp1).2.2 i le_rfl
          dsimp only; apply Prod.ext
          · funext j; by_cases hj : j = i
            · subst hj; simp [hri]
            · simp [Function.update_of_ne hj]
          · simp
        · intro r _
          dsimp only
          have : Function.update (Function.update r i (r₀ i)) i (r i) = r := by
            funext j; by_cases hj : j = i <;> simp [hj]
          rw [this]
      have hcollapse : ∀ r : (j : Fin P.L) → Rec j,
          ∑ x : Rec i,
            ∑ ω, ‖genDevHistory P dev bs ψ (Function.update r i x) (s + 1) ω‖ ^ 2 =
          ∑ ω, ‖genDevHistory P dev bs ψ r s ω‖ ^ 2 := by
        intro r
        have hterm : ∀ x : Rec i,
            ∑ ω, ‖genDevHistory P dev bs ψ (Function.update r i x) (s + 1) ω‖ ^ 2 =
              ((dev.kraus i r x)ᴴ * dev.kraus i r x *
                regState (X := Fin D × P.Mem) (R := R) i
                  (bs.slotOps i *ᵥ genDevHistory P dev bs ψ r s)).trace.re := fun x => by
          rw [genDevHistory, LC.historyWith_succ P _ ψ hsL, norm_midOp_mulVec,
            genDevSlot, ← Matrix.mulVec_mulVec, norm_envRegOp_mulVec, Function.update_self]
          have had : dev.kraus i (Function.update r i x) = dev.kraus i r :=
            dev.adapted i (Function.update r i x) r
              (fun j hj => Function.update_of_ne (fun h => by subst h; exact lt_irrefl _ hj) x r)
          have hhd : genDevHistory P dev bs ψ (Function.update r i x) s = genDevHistory P dev bs ψ r s :=
            genDevHistory_congr P dev bs ψ (t := s)
              (r := Function.update r i x) (r' := r)
              (fun j hj => Function.update_of_ne (fun h => by subst h; exact lt_irrefl _ hj) x r)
          change ((dev.kraus i (Function.update r i x) x)ᴴ * dev.kraus i (Function.update r i x) x *
            regState i (bs.slotOps i *ᵥ genDevHistory P dev bs ψ (Function.update r i x) s)).trace.re = _
          rw [had, hhd]
        simp_rw [hterm]
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, dev.complete i r,
          Matrix.one_mul, trace_regState, Complex.ofReal_re]
        exact bs.slotOps_blank_mulVec P hp i (genDevHistory_blank_aux P dev bs ψ r s i le_rfl)
      change ∑ r ∈ Fs1, ∑ ω, ‖genDevHistory P dev bs ψ r (s + 1) ω‖ ^ 2 = _
      rw [hsplit]
      calc ∑ r ∈ Fs, ∑ x : Rec i,
              ∑ ω, ‖genDevHistory P dev bs ψ (Function.update r i x) (s + 1) ω‖ ^ 2
          = ∑ r ∈ Fs, ∑ ω, ‖genDevHistory P dev bs ψ r s ω‖ ^ 2 :=
            Finset.sum_congr rfl fun r _ => hcollapse r
        _ = ∑ ω, ‖genDevHistory P dev bs ψ r₀ t ω‖ ^ 2 := ih hts (by omega)

private theorem sum_initVec_normSq (ψ : In × R → ℂ) :
    ∑ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
        ‖LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ ω‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  have hsq : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ),
      ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => by
    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  apply Complex.ofReal_injective
  rw [hsq (LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ), hsq ψ]
  rw [dotProduct, dotProduct, Fintype.sum_prod_type (α₁ := Fin D × P.Mem),
    Fintype.sum_prod_type (α₁ := In)]
  simp_rw [Fintype.sum_prod_type (α₁ := R)]
  calc ∑ x : Fin D × P.Mem, ∑ r : R, ∑ κ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          star (LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ (x, r, κ)) *
            LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ (x, r, κ)
      = ∑ x : Fin D × P.Mem, ∑ r : R,
          star ((P.pre *ᵥ fun i => ψ (i, r)) x) * (P.pre *ᵥ fun i => ψ (i, r)) x := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single TC.Env.blank]
        · simp [LC.initVec, Matrix.mulVec, dotProduct]
        · intro κ _ hκ; simp [LC.initVec, hκ]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ r : R, star (P.pre *ᵥ fun i => ψ (i, r)) ⬝ᵥ (P.pre *ᵥ fun i => ψ (i, r)) := by
        rw [Finset.sum_comm]; rfl
    _ = ∑ r : R, star (fun i => ψ (i, r)) ⬝ᵥ (fun i => ψ (i, r)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec, P.pre_iso, Matrix.one_mulVec]
    _ = ∑ i : In, ∑ r : R, star (ψ (i, r)) * ψ (i, r) := by
        simp only [dotProduct]; exact Finset.sum_comm

private theorem genDevMass_sum_of_nonempty (hp : p ∈ Set.Icc (0 : ℝ) 1) (ψ : In × R → ℂ)
    (r₀ : (j : Fin P.L) → Rec j) :
    ∑ r, genDevMass P dev bs ψ r = ∑ x, ‖ψ x‖ ^ 2 := by
  classical
  have hfin : ∀ r, genDevMass P dev bs ψ r =
      ∑ ω, ‖genDevHistory P dev bs ψ r P.L ω‖ ^ 2 := fun r =>
    norm_postOp_mulVec P (genDevHistory P dev bs ψ r P.L)
  simp_rw [hfin]
  have h := sum_genDevHistory_norm_prefix P dev bs hp ψ r₀ 0 P.L (Nat.zero_le _) le_rfl
  have hfilt : Finset.univ.filter (fun r : (j : Fin P.L) → Rec j =>
      (∀ j : Fin P.L, (j : ℕ) < 0 → r j = r₀ j) ∧
      (∀ j : Fin P.L, P.L ≤ (j : ℕ) → r j = r₀ j)) = Finset.univ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd j.isLt (not_lt.2 hj)⟩
  rw [hfilt] at h
  rw [h, genDevHistory, LC.historyWith_zero, sum_initVec_normSq]

theorem genDevMass_sum (hp : p ∈ Set.Icc (0 : ℝ) 1) (ψ : In × R → ℂ) :
    ∑ r, genDevMass P dev bs ψ r = ∑ x, ‖ψ x‖ ^ 2 :=
  genDevMass_sum_of_nonempty P dev bs hp ψ (fun j => Classical.choice (dev.nonempty j))

/-- Law of the records of `dev` in a run with arbitrary `BSlotData`. -/
def genDevLaw (hp : p ∈ Set.Icc (0 : ℝ) 1) (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    Records P.L Rec :=
  Records.ofMass (genDevMass P dev bs ψ) (genDevMass_nonneg P dev bs ψ)
    ((genDevMass_sum P dev bs hp ψ).trans hψ)

theorem genDevLaw_prefixMass (hp : p ∈ Set.Icc (0 : ℝ) 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (t : ℕ) (r : (j : Fin P.L) → Rec j) :
    (genDevLaw P dev bs hp ψ hψ).prefixMass t r =
      ∑ ω, ‖genDevHistory P dev bs ψ r t ω‖ ^ 2 := by
  classical
  have hsum_eq : (genDevLaw P dev bs hp ψ hψ).prefixMass t r =
      ∑ r' ∈ Finset.univ.filter (fun r' : (j : Fin P.L) → Rec j =>
          ∀ j : Fin P.L, (j : ℕ) < t → r' j = r j),
        ∑ ω, ‖genDevHistory P dev bs ψ r' P.L ω‖ ^ 2 := by
    rw [Records.prefixMass, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r' _ => ?_
    by_cases hm : ∀ j : Fin P.L, (j : ℕ) < t → r' j = r j
    · rw [Set.indicator_of_mem (show r' ∈ Records.prefixSet t r from hm), if_pos hm,
        genDevLaw, Records.mass_ofMass, genDevMass, genDevFinal, LC.finalWith, norm_postOp_mulVec]; rfl
    · rw [Set.indicator_of_notMem (show r' ∉ Records.prefixSet t r from hm), if_neg hm]
  rw [hsum_eq]
  by_cases ht : t ≤ P.L
  · have h := sum_genDevHistory_norm_prefix P dev bs hp ψ r t P.L ht le_rfl
    have hfilt : Finset.univ.filter (fun r' : (j : Fin P.L) → Rec j =>
        (∀ j : Fin P.L, (j : ℕ) < t → r' j = r j) ∧
        (∀ j : Fin P.L, P.L ≤ (j : ℕ) → r' j = r j)) =
      Finset.univ.filter (fun r' : (j : Fin P.L) → Rec j =>
        ∀ j : Fin P.L, (j : ℕ) < t → r' j = r j) := by
      ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => absurd j.isLt (not_lt.2 hj)⟩⟩
    rwa [hfilt] at h
  · have hfilt : Finset.univ.filter (fun r' : (j : Fin P.L) → Rec j =>
        ∀ j : Fin P.L, (j : ℕ) < t → r' j = r j) = {r} := by
      ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; funext j; exact h j (lt_of_lt_of_le j.isLt (le_of_not_ge ht))
      · rintro rfl _ _; rfl
    have hconv : genDevHistory P dev bs ψ r t = genDevHistory P dev bs ψ r P.L := by
      have : ∀ d : ℕ, genDevHistory P dev bs ψ r (P.L + d) = genDevHistory P dev bs ψ r P.L := by
        intro d; induction d with
        | zero => rfl
        | succ d ih =>
          rw [← Nat.add_assoc, genDevHistory, LC.historyWith_succ_of_le P _ ψ (by omega)]
          exact ih
      simpa [Nat.add_sub_cancel' (le_of_not_ge ht)] using this (t - P.L)
    rw [hfilt, Finset.sum_singleton, hconv]

theorem genDevLaw_prefixMass_succ (hp : p ∈ Set.Icc (0 : ℝ) 1) (ψ : In × R → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : (j : Fin P.L) → Rec j) (x : Rec i) :
    (genDevLaw P dev bs hp ψ hψ).prefixMass ((i : ℕ) + 1) (Function.update r i x) =
      ((dev.kraus i r x)ᴴ * dev.kraus i r x *
        regState (X := Fin D × P.Mem) (R := R) i
          (bs.slotOps i *ᵥ genDevHistory P dev bs ψ r i)).trace.re := by
  rw [genDevLaw_prefixMass, genDevHistory, LC.historyWith_succ P _ ψ i.isLt,
    norm_midOp_mulVec, genDevSlot, ← Matrix.mulVec_mulVec, norm_envRegOp_mulVec,
    Function.update_self]
  have had : dev.kraus i (Function.update r i x) = dev.kraus i r :=
    dev.adapted i (Function.update r i x) r
      (fun j hj => Function.update_of_ne (fun h => by subst h; exact lt_irrefl _ hj) x r)
  have hhd : genDevHistory P dev bs ψ (Function.update r i x) i = genDevHistory P dev bs ψ r i :=
    genDevHistory_congr P dev bs ψ (t := i)
      (r := Function.update r i x) (r' := r)
      (fun j hj => Function.update_of_ne (fun h => by subst h; exact lt_irrefl _ hj) x r)
  change ((dev.kraus i (Function.update r i x) x)ᴴ * dev.kraus i (Function.update r i x) x *
    regState i (bs.slotOps i *ᵥ genDevHistory P dev bs ψ (Function.update r i x) i)).trace.re = _
  rw [had, hhd]

/-- Sample-projected history for arbitrary `BSlotData`. -/
abbrev genRecHistory (des : Design (TC.Dat k)) (ψ : In × R → ℂ)
    (r : SampleSeq P.L des) (t : ℕ) : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  genDevHistory P (sampleDevice P.L des) bs ψ r t

/-- Sample-projected output for arbitrary `BSlotData`. -/
abbrev genRecFinal (des : Design (TC.Dat k)) (ψ : In × R → ℂ)
    (r : SampleSeq P.L des) : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ :=
  genDevFinal P (sampleDevice P.L des) bs ψ r

/-- Sample law for arbitrary `BSlotData`. -/
abbrev genRecordLaw (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) : Records P.L (fun _ => SampleRec des) :=
  genDevLaw P (sampleDevice P.L des) bs hp ψ hψ

theorem genDevHistory_ofVB (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) (t : ℕ) :
    genDevHistory P dev (BSlotData.ofVB P R rL hrL S hp H Y θ VB hB) ψ r t =
      devHistory P dev (LC.boxA2 S p 0 H Y θ) VB ψ r t :=
  rfl

theorem genDevFinal_ofVB (VB : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (hB : VBᴴ * VB = 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec j) :
    genDevFinal P dev (BSlotData.ofVB P R rL hrL S hp H Y θ VB hB) ψ r =
      devFinal P dev (LC.boxA2 S p 0 H Y θ) VB ψ r :=
  rfl

private def envPartial {X : Type} [Fintype X] [DecidableEq X]
    {Rec' : Fin P.L → Type} [∀ j, Fintype (Rec' j)]
    (dev' : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec')
    (r : (j : Fin P.L) → Rec' j) (t : ℕ) : CMatrix (TC.Cfg X R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  Matrix.of fun ω' ω =>
    if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 then
      ∏ j : Fin P.L, (if (j : ℕ) < t then dev'.kraus j r (r j) else 1) (ω'.2.2 j) (ω.2.2 j)
    else 0

private theorem envPartial_zero {X : Type} [Fintype X] [DecidableEq X]
    {Rec' : Fin P.L → Type} [∀ j, Fintype (Rec' j)]
    (dev' : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec') (r : (j : Fin P.L) → Rec' j) :
    envPartial P (R := R) (X := X) dev' r 0 = 1 := by
  ext ω' ω
  simp only [envPartial, Matrix.of_apply, Nat.not_lt_zero, ite_false, Matrix.one_apply]
  by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
  · rw [if_pos h12]
    have hprod : (∏ j : Fin P.L, (1 : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (ω'.2.2 j) (ω.2.2 j)) =
        if ω'.2.2 = ω.2.2 then 1 else 0 := by
      by_cases he : ω'.2.2 = ω.2.2
      · rw [if_pos he, he]; simp
      · rw [if_neg he]
        obtain ⟨j, hj⟩ := Function.ne_iff.1 he
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply_ne hj])
    simp only [Matrix.one_apply] at hprod
    rw [hprod]
    by_cases he : ω'.2.2 = ω.2.2
    · simp [he, Prod.ext h12.1 (Prod.ext h12.2 he)]
    · simp [he, show ω' ≠ ω from fun h => he (congrArg (fun x => x.2.2) h)]
  · rw [if_neg h12, if_neg]
    intro h; exact h12 ⟨congrArg Prod.fst h, congrArg (fun x => x.2.1) h⟩

private theorem envPartial_succ {X : Type} [Fintype X] [DecidableEq X]
    {Rec' : Fin P.L → Type} [∀ j, Fintype (Rec' j)]
    (dev' : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec') (r : (j : Fin P.L) → Rec' j)
    {t : ℕ} (ht : t < P.L) :
    envPartial P (R := R) (X := X) dev' r (t + 1) =
      envRegOp (X := X) (R := R) ⟨t, ht⟩ (dev'.kraus ⟨t, ht⟩ r (r ⟨t, ht⟩)) *
        envPartial P (R := R) (X := X) dev' r t := by
  let i : Fin P.L := ⟨t, ht⟩
  ext ω' ω
  simp only [Matrix.mul_apply, envRegOp_apply, envPartial, Matrix.of_apply]
  have hrow : ∑ x : TC.Cfg X R P.L (LC.Lab2 k ⊕ LC.Lab2 k),
      (if ω'.1 = x.1 ∧ ω'.2.1 = x.2.1 ∧
          Function.update ω'.2.2 i none = Function.update x.2.2 i none then
        dev'.kraus i r (r i) (ω'.2.2 i) (x.2.2 i) else 0) *
      (if x.1 = ω.1 ∧ x.2.1 = ω.2.1 then
        ∏ j : Fin P.L, (if (j : ℕ) < t then dev'.kraus j r (r j) else 1) (x.2.2 j) (ω.2.2 j)
      else 0) =
      if ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1 then
        ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
          dev'.kraus i r (r i) (ω'.2.2 i) c *
          ∏ j : Fin P.L, (if (j : ℕ) < t then dev'.kraus j r (r j) else 1)
            (Function.update ω'.2.2 i c j) (ω.2.2 j)
      else 0 := by
    by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
    · rw [if_pos h12]
      have hsub : ∑ x : TC.Cfg X R P.L (LC.Lab2 k ⊕ LC.Lab2 k),
          (if ω'.1 = x.1 ∧ ω'.2.1 = x.2.1 ∧
              Function.update ω'.2.2 i none = Function.update x.2.2 i none then
            dev'.kraus i r (r i) (ω'.2.2 i) (x.2.2 i) else 0) *
          (if x.1 = ω.1 ∧ x.2.1 = ω.2.1 then
            ∏ j : Fin P.L, (if (j : ℕ) < t then dev'.kraus j r (r j) else 1) (x.2.2 j) (ω.2.2 j)
          else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : TC.Cfg X R P.L (LC.Lab2 k ⊕ LC.Lab2 k) =>
            x.1 = ω'.1 ∧ x.2.1 = ω.2.1 ∧
              Function.update x.2.2 i none = Function.update ω'.2.2 i none),
            dev'.kraus i r (r i) (ω'.2.2 i) (x.2.2 i) *
            ∏ j : Fin P.L, (if (j : ℕ) < t then dev'.kraus j r (r j) else 1)
              (x.2.2 j) (ω.2.2 j) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x.1 = ω'.1 ∧ x.2.1 = ω.2.1 ∧
            Function.update x.2.2 i none = Function.update ω'.2.2 i none
        · have hx1 : ω'.1 = x.1 ∧ ω'.2.1 = x.2.1 ∧
              Function.update ω'.2.2 i none = Function.update x.2.2 i none :=
            ⟨hx.1.symm, h12.2.trans (hx.2.1.symm), hx.2.2.symm⟩
          have hx2 : x.1 = ω.1 ∧ x.2.1 = ω.2.1 := ⟨hx.1.trans h12.1, hx.2.1⟩
          rw [if_pos hx, if_pos hx1, if_pos hx2]
        · have hx1 : ¬ (ω'.1 = x.1 ∧ ω'.2.1 = x.2.1 ∧
              Function.update ω'.2.2 i none = Function.update x.2.2 i none) := by
            intro h
            exact hx ⟨h.1.symm, h.2.1.symm.trans h12.2, h.2.2.symm⟩
          simp [hx, hx1]
      rw [hsub]
      refine Finset.sum_nbij'
        (fun x => x.2.2 i)
        (fun c => (ω'.1, ω'.2.1, Function.update ω'.2.2 i c))
        (fun _ _ => Finset.mem_univ _)
        (fun c _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, h12.2, by
          simp [Function.update_idem]⟩)
        (fun x hx => by
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hx).2
          rcases x with ⟨a, b, e⟩; dsimp only at h1 h2 h3
          refine Prod.ext h1.symm (Prod.ext (h12.2.trans h2.symm) (funext fun j => ?_))
          by_cases hj : j = i
          · subst hj; simp
          · have := congrFun h3 j; simpa [hj] using this.symm)
        (fun c _ => by simp)
        (fun x hx => by
          have h3 := (Finset.mem_filter.1 hx).2.2.2
          have hupd : Function.update ω'.2.2 i (x.2.2 i) = x.2.2 := by
            funext j; by_cases hj : j = i
            · subst hj; simp
            · have := congrFun h3 j; simpa [hj] using this.symm
          dsimp only; rw [hupd])
    · rw [if_neg h12]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : ω'.1 = x.1 ∧ ω'.2.1 = x.2.1 ∧ Function.update ω'.2.2 i none = Function.update x.2.2 i none
      · by_cases h2 : x.1 = ω.1 ∧ x.2.1 = ω.2.1
        · exact absurd ⟨h1.1.trans h2.1, h1.2.1.trans h2.2⟩ h12
        · simp [h1, h2]
      · simp [h1]
  rw [hrow]
  by_cases h12 : ω'.1 = ω.1 ∧ ω'.2.1 = ω.2.1
  · rw [if_pos h12, if_pos h12]
    rw [Finset.sum_eq_single (ω.2.2 i)]
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [i, Function.update_self, Nat.lt_succ_self, ite_true, lt_irrefl, ite_false,
        Matrix.one_apply_eq, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ ⟨t, ht⟩ := (Finset.mem_erase.1 hj).1
      rw [Function.update_of_ne hji]
      by_cases hlt : (j : ℕ) < t
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · have hgt : ¬ (j : ℕ) < t + 1 := by
          intro h; exact hji (Fin.ext (by dsimp; omega))
        simp [hlt, hgt]
    · intro c _ hne
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · simp
      · simp [i, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h12, if_neg h12]

private theorem envPartial_commute_envRegOp {X : Type} [Fintype X] [DecidableEq X]
    {Rec' : Fin P.L → Type} [∀ j, Fintype (Rec' j)]
    (dev' : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec') (r : (j : Fin P.L) → Rec' j)
    (t : ℕ) {j : Fin P.L} (hj : t ≤ (j : ℕ)) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (envPartial P (R := R) (X := X) dev' r t) (envRegOp (X := X) (R := R) j M) := by
  induction t with
  | zero => rw [envPartial_zero]; exact Commute.one_left _
  | succ t ih =>
    have ht : t < P.L := by omega
    rw [envPartial_succ P dev' r ht]
    have hne : (⟨t, ht⟩ : Fin P.L) ≠ j := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    exact (envRegOp_commute hne _ _).mul_left (ih (by omega))

private theorem envPartial_commute_midOp {Rec' : Fin P.L → Type} [∀ j, Fintype (Rec' j)]
    (dev' : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec') (r : (j : Fin P.L) → Rec' j)
    (t : ℕ) (i : Fin P.L) :
    Commute (envPartial P (R := R) (X := Fin D × P.Mem) dev' r t)
      (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i) := by
  induction t with
  | zero => rw [envPartial_zero]; exact Commute.one_left _
  | succ t ih =>
    by_cases ht : t < P.L
    · rw [envPartial_succ P dev' r ht]
      exact (envRegOp_commute_midOp P R ⟨t, ht⟩ i _).mul_left ih
    · have : envPartial P (R := R) (X := Fin D × P.Mem) dev' r (t + 1) =
          envPartial P (R := R) (X := Fin D × P.Mem) dev' r t := by
        ext ω' ω; simp only [envPartial, Matrix.of_apply]
        split_ifs with h
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hj : (j : ℕ) < t := lt_of_lt_of_le j.isLt (le_of_not_gt ht)
          simp [hj, Nat.lt_succ_of_lt hj]
        · rfl
      rw [this]; exact ih

private theorem envPartial_commute_slotOps {Rec' : Fin P.L → Type} [∀ j, Fintype (Rec' j)]
    (dev' : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec') (r : (j : Fin P.L) → Rec' j)
    (t : ℕ) {i : Fin P.L} (hi : t ≤ (i : ℕ)) :
    Commute (envPartial P (R := R) (X := Fin D × P.Mem) dev' r t) (bs.slotOps i) := by
  induction t with
  | zero => rw [envPartial_zero]; exact Commute.one_left _
  | succ t ih =>
    have ht : t < P.L := by omega
    rw [envPartial_succ P dev' r ht]
    have hne : (⟨t, ht⟩ : Fin P.L) ≠ i := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    exact (bs.slotOps_comm_env P i ⟨t, ht⟩ hne _).symm.mul_left (ih (by omega))

set_option maxHeartbeats 800000 in
private theorem genDevHistory_eq_envPartial {Rec' : Fin P.L → Type} [∀ j, Fintype (Rec' j)]
    (dev' : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec') (ψ : In × R → ℂ)
    (r : (j : Fin P.L) → Rec' j) :
    ∀ t : ℕ, genDevHistory P dev' bs ψ r t =
      envPartial P (R := R) (X := Fin D × P.Mem) dev' r t *ᵥ LC.historyWith P bs.slotOps ψ t := by
  intro t
  induction t with
  | zero =>
    rw [genDevHistory, LC.historyWith_zero, LC.historyWith_zero, envPartial_zero,
      Matrix.one_mulVec]
  | succ t ih =>
    rw [genDevHistory]
    by_cases ht : t < P.L
    · rw [LC.historyWith_succ P _ ψ ht, LC.historyWith_succ P _ ψ ht]
      let i : Fin P.L := ⟨t, ht⟩
      have hc_mid := envPartial_commute_midOp P (R := R) dev' r t i
      have hc_slot := envPartial_commute_slotOps P bs dev' r t (i := i) le_rfl
      have hc_mid_i : Commute (envRegOp (X := Fin D × P.Mem) (R := R) i (dev'.kraus i r (r i)))
          (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i) :=
        envRegOp_commute_midOp P R i i _
      rw [genDevSlot, show LC.historyWith P (genDevSlot P dev' bs r) ψ t = genDevHistory P dev' bs ψ r t from rfl,
        ih, envPartial_succ P dev' r ht]
      simp only [Matrix.mulVec_mulVec]
      congr 1
      dsimp only [i] at hc_mid hc_slot hc_mid_i
      calc LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *
              (envRegOp ⟨t, ht⟩ (dev'.kraus ⟨t, ht⟩ r (r ⟨t, ht⟩)) *
                bs.slotOps ⟨t, ht⟩ * envPartial P (R := R) (X := Fin D × P.Mem) dev' r t)
          = (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *
                envRegOp ⟨t, ht⟩ (dev'.kraus ⟨t, ht⟩ r (r ⟨t, ht⟩))) *
              (envPartial P (R := R) (X := Fin D × P.Mem) dev' r t * bs.slotOps ⟨t, ht⟩) := by
            rw [Matrix.mul_assoc (envRegOp _ _), hc_slot.symm.eq]; simp only [Matrix.mul_assoc]
        _ = envRegOp ⟨t, ht⟩ (dev'.kraus ⟨t, ht⟩ r (r ⟨t, ht⟩)) *
              ((LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ *
                envPartial P (R := R) (X := Fin D × P.Mem) dev' r t) * bs.slotOps ⟨t, ht⟩) := by
            rw [hc_mid_i.symm.eq]; simp only [Matrix.mul_assoc]
        _ = envRegOp ⟨t, ht⟩ (dev'.kraus ⟨t, ht⟩ r (r ⟨t, ht⟩)) *
              envPartial P (R := R) (X := Fin D × P.Mem) dev' r t *
              (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨t, ht⟩ * bs.slotOps ⟨t, ht⟩) := by
            rw [hc_mid.symm.eq]; simp only [Matrix.mul_assoc]
    · rw [LC.historyWith_succ_of_le P _ ψ (le_of_not_gt ht),
          LC.historyWith_succ_of_le P _ ψ (le_of_not_gt ht)]
      have he : envPartial P (R := R) (X := Fin D × P.Mem) dev' r (t + 1) =
          envPartial P (R := R) (X := Fin D × P.Mem) dev' r t := by
        ext ω' ω; simp only [envPartial, Matrix.of_apply]
        split_ifs with h
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hj : (j : ℕ) < t := lt_of_lt_of_le j.isLt (le_of_not_gt ht)
          simp [hj, Nat.lt_succ_of_lt hj]
        · rfl
      rw [he]; exact ih

theorem genDevFinal_eq (des : Design (TC.Dat k)) {Rec' : Fin P.L → Type}
    [∀ j, Fintype (Rec' j)] (dev' : RecDevice P.L (LC.Lab2 k ⊕ LC.Lab2 k) Rec')
    (ψ : In × R → ℂ) (r : (j : Fin P.L) → Rec' j) :
    genDevFinal P dev' bs ψ r =
      devOut P R dev' r *ᵥ LC.finalWith P bs.slotOps ψ := by
  rw [genDevFinal, LC.finalWith,
    show LC.historyWith P (genDevSlot P dev' bs r) ψ P.L = genDevHistory P dev' bs ψ r P.L from rfl,
    genDevHistory_eq_envPartial P bs dev' ψ r P.L, Matrix.mulVec_mulVec,
    show LC.finalWith P bs.slotOps ψ = LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
      LC.historyWith P bs.slotOps ψ P.L from rfl, Matrix.mulVec_mulVec]
  refine congrArg (· *ᵥ LC.historyWith P bs.slotOps ψ P.L) ?_
  ext ω' ω
  simp only [Matrix.mul_apply, LC.postOp, Matrix.kroneckerMap_apply, Matrix.one_apply,
    envPartial, devOut, Matrix.of_apply]
  trans if ω'.2.1 = ω.2.1 then
      P.post ω'.1 ω.1 * ∏ j : Fin P.L, (dev'.kraus j r (r j)) (ω'.2.2 j) (ω.2.2 j)
    else 0
  · rw [Finset.sum_eq_single (ω.1, ω'.2.1, ω'.2.2)]
    · by_cases h : ω'.2.1 = ω.2.1
      · simp [h, Fin.isLt, Prod.ext_iff, mul_comm]
      · simp [h]
    · intro x _ hx
      by_cases h1 : ω'.2 = x.2
      · have h2 : x.1 ≠ ω.1 := fun he => hx (Prod.ext he h1.symm)
        simp [h1, h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · symm
    rw [Finset.sum_eq_single (ω'.1, ω.2.1, ω.2.2)]
    · by_cases h : ω'.2.1 = ω.2.1
      · simp [h, Fin.isLt, Prod.ext_iff, mul_comm]
      · simp [h]
    · intro x _ hx
      by_cases h1 : ω'.1 = x.1 ∧ ω'.2.1 = x.2.1
      · have h2 : x.2 ≠ ω.2 := fun he => hx (Prod.ext h1.1.symm (he.trans Prod.mk.eta.symm))
        simp [h1, h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem genRecHistory_blank (des : Design (TC.Dat k)) (ψ : In × R → ℂ)
    (r : SampleSeq P.L des) (i : Fin P.L) :
    ∀ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k), ω.2.2 i ≠ none →
      genRecHistory P bs des ψ r i ω = 0 :=
  genDevHistory_blank_aux P (sampleDevice P.L des) bs ψ r i i le_rfl

private theorem genRecordLaw_sum_u (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des)
    (ku : Fin des.K) :
    ∑ kv, (genRecordLaw P bs des hp ψ hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i (some (ku, kv))) =
      2⁻¹ * (des.povm ku * QIT.partialTraceB
        (envPairState P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i))).trace.re := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  set w := bs.slotOps i *ᵥ genRecHistory P bs des ψ r i
  have hterm : ∀ kv : Fin des.K,
      (genRecordLaw P bs des hp ψ hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i (some (ku, kv))) =
      2⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i w).trace.re := by
    intro kv
    rw [genDevLaw_prefixMass_succ P (sampleDevice P.L des) bs hp ψ hψ i r (some (ku, kv))]
    have hK : (sampleDevice P.L des).kraus i r (some (ku, kv)) =
        regKraus des (some (ku, kv)) := rfl
    have hmat : (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) =
        ordPairOp (P.pattern i) ((2 : ℂ)⁻¹ • (des.povm ku ⊗ₖ des.povm kv)) +
          ordPairOp (!P.pattern i) ((2 : ℂ)⁻¹ • (des.povm ku ⊗ₖ des.povm kv)) := by
      ext c₁ c₂
      rw [regKraus_some_conjTranspose_mul]
      simp only [Matrix.add_apply, ordPairOp_apply]
      cases h1 : ordPart c₁ with
      | none => simp
      | some p₁ =>
        rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
        cases h2 : ordPart c₂ with
        | none => simp
        | some p₂ =>
          rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
          cases s₁ <;> cases s₂ <;> cases P.pattern i <;>
            by_cases hf : f₁ = f₂ <;>
            simp [hf, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, mul_assoc]
    have hother : (ordPairOp (!P.pattern i) ((2 : ℂ)⁻¹ • (des.povm ku ⊗ₖ des.povm kv)) *
        regState (X := Fin D × P.Mem) (R := R) i w).trace = 0 := by
      have hw_side : ∀ ω, ω.2.2 i ≠ none →
          (∃ l : LC.Lab2 k, ω.2.2 i = some (if P.pattern i then Sum.inr l else Sum.inl l)) ∨
          w ω = 0 := by
        intro ω _
        by_cases h0 : w ω = 0
        · exact Or.inr h0
        · left
          rw [show w ω = ∑ ω', bs.slotOps i ω ω' * genRecHistory P bs des ψ r i ω' from rfl] at h0
          obtain ⟨ω', _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
          have hS : bs.slotOps i ω ω' ≠ 0 := left_ne_zero_of_mul hne
          cases hpat : P.pattern i
          · rw [bs.hA_slot i hpat, LC.slotOp_apply] at hS
            split_ifs at hS with hc
            · cases hl : ω.2.2 i with
              | none => simp [hl] at hS
              | some l =>
                cases l with
                | inl a => exact ⟨a, rfl⟩
                | inr b => simp [hl, TC.Protocol.slotKraus, hpat] at hS
            · simp at hS
          · obtain ⟨b, hb⟩ := bs.hB_side i ω ω' hpat hS
            exact ⟨b, hb⟩
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, regState, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ =>
        Finset.sum_eq_zero fun ω _ => ?_
      by_cases hn : ω.2.2 i = none
      · rw [if_pos hn]
        by_cases h0 : ordPairOp (!P.pattern i) ((2 : ℂ)⁻¹ • (des.povm ku ⊗ₖ des.povm kv)) c₁ c₂ = 0
        · simp [h0]
        · have hwc : w (ω.1, ω.2.1, Function.update ω.2.2 i c₂) = 0 := by
            have hc_ne : c₂ ≠ none := fun hc => by
              rw [ordPairOp_apply, hc] at h0
              cases ordPart c₁ <;> simp [ordPart] at h0
            rcases hw_side (ω.1, ω.2.1, Function.update ω.2.2 i c₂) (by simpa using hc_ne) with ⟨l, hl⟩ | hz
            · dsimp only at hl; rw [Function.update_self] at hl
              rw [ordPairOp_apply, hl] at h0
              cases hpat : P.pattern i <;> rw [hpat] at h0
              · cases c₁ with
                | none => simp [ordPart] at h0
                | some l₁ =>
                  cases l₁ with
                  | inl a₁ => cases l <;> cases a₁ <;> simp [ordPart] at h0
                  | inr a₁ => cases l <;> cases a₁ <;> simp [ordPart] at h0
              · cases c₁ with
                | none => simp [ordPart] at h0
                | some l₁ =>
                  cases l₁ with
                  | inl a₁ => cases l <;> cases a₁ <;> simp [ordPart] at h0
                  | inr a₁ => cases l <;> cases a₁ <;> simp [ordPart] at h0
            · exact hz
          simp [hwc]
      · simp [hn]
    rw [hK, hmat, Matrix.add_mul, Matrix.trace_add, hother, add_zero,
      trace_ordPairOp_mul_regState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
  congr 2
  have hsum : ∑ kv : Fin des.K, des.povm ku ⊗ₖ des.povm kv =
      des.povm ku ⊗ₖ (1 : CMatrix (TC.Dat k)) := by
    ext ⟨u, v⟩ ⟨u', v'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    have h := congrFun (congrFun des.povm_sum v) v'
    rw [Matrix.sum_apply] at h; rw [h]
  rw [hsum]
  symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, QIT.partialTraceB, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single v]
  · simp
  · intro v' _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem genRecordLaw_sum_v (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (i : Fin P.L) (r : SampleSeq P.L des)
    (kv : Fin des.K) :
    ∑ ku, (genRecordLaw P bs des hp ψ hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i (some (ku, kv))) =
      2⁻¹ * (des.povm kv * QIT.partialTraceA
        (envPairState P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i))).trace.re := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  set w := bs.slotOps i *ᵥ genRecHistory P bs des ψ r i
  have hterm : ∀ ku : Fin des.K,
      (genRecordLaw P bs des hp ψ hψ).prefixMass ((i : ℕ) + 1)
        (Function.update r i (some (ku, kv))) =
      2⁻¹ * ((des.povm ku ⊗ₖ des.povm kv) * envPairState P i w).trace.re := by
    intro ku
    rw [genDevLaw_prefixMass_succ P (sampleDevice P.L des) bs hp ψ hψ i r (some (ku, kv))]
    have hK : (sampleDevice P.L des).kraus i r (some (ku, kv)) =
        regKraus des (some (ku, kv)) := rfl
    have hmat : (regKraus des (some (ku, kv)))ᴴ * regKraus des (some (ku, kv)) =
        ordPairOp (P.pattern i) ((2 : ℂ)⁻¹ • (des.povm ku ⊗ₖ des.povm kv)) +
          ordPairOp (!P.pattern i) ((2 : ℂ)⁻¹ • (des.povm ku ⊗ₖ des.povm kv)) := by
      ext c₁ c₂
      rw [regKraus_some_conjTranspose_mul]
      simp only [Matrix.add_apply, ordPairOp_apply]
      cases h1 : ordPart c₁ with
      | none => simp
      | some p₁ =>
        rcases p₁ with ⟨s₁, f₁, u₁, v₁⟩
        cases h2 : ordPart c₂ with
        | none => simp
        | some p₂ =>
          rcases p₂ with ⟨s₂, f₂, u₂, v₂⟩
          cases s₁ <;> cases s₂ <;> cases P.pattern i <;>
            by_cases hf : f₁ = f₂ <;>
            simp [hf, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, mul_assoc]
    have hother : (ordPairOp (!P.pattern i) ((2 : ℂ)⁻¹ • (des.povm ku ⊗ₖ des.povm kv)) *
        regState (X := Fin D × P.Mem) (R := R) i w).trace = 0 := by
      have hw_side : ∀ ω, ω.2.2 i ≠ none →
          (∃ l : LC.Lab2 k, ω.2.2 i = some (if P.pattern i then Sum.inr l else Sum.inl l)) ∨
          w ω = 0 := by
        intro ω _
        by_cases h0 : w ω = 0
        · exact Or.inr h0
        · left
          rw [show w ω = ∑ ω', bs.slotOps i ω ω' * genRecHistory P bs des ψ r i ω' from rfl] at h0
          obtain ⟨ω', _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
          have hS : bs.slotOps i ω ω' ≠ 0 := left_ne_zero_of_mul hne
          cases hpat : P.pattern i
          · rw [bs.hA_slot i hpat, LC.slotOp_apply] at hS
            split_ifs at hS with hc
            · cases hl : ω.2.2 i with
              | none => simp [hl] at hS
              | some l =>
                cases l with
                | inl a => exact ⟨a, rfl⟩
                | inr b => simp [hl, TC.Protocol.slotKraus, hpat] at hS
            · simp at hS
          · obtain ⟨b, hb⟩ := bs.hB_side i ω ω' hpat hS
            exact ⟨b, hb⟩
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, regState, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ =>
        Finset.sum_eq_zero fun ω _ => ?_
      by_cases hn : ω.2.2 i = none
      · rw [if_pos hn]
        by_cases h0 : ordPairOp (!P.pattern i) ((2 : ℂ)⁻¹ • (des.povm ku ⊗ₖ des.povm kv)) c₁ c₂ = 0
        · simp [h0]
        · have hwc : w (ω.1, ω.2.1, Function.update ω.2.2 i c₂) = 0 := by
            have hc_ne : c₂ ≠ none := fun hc => by
              rw [ordPairOp_apply, hc] at h0
              cases ordPart c₁ <;> simp [ordPart] at h0
            rcases hw_side (ω.1, ω.2.1, Function.update ω.2.2 i c₂) (by simpa using hc_ne) with ⟨l, hl⟩ | hz
            · dsimp only at hl; rw [Function.update_self] at hl
              rw [ordPairOp_apply, hl] at h0
              cases hpat : P.pattern i <;> rw [hpat] at h0
              · cases c₁ with
                | none => simp [ordPart] at h0
                | some l₁ =>
                  cases l₁ with
                  | inl a₁ => cases l <;> cases a₁ <;> simp [ordPart] at h0
                  | inr a₁ => cases l <;> cases a₁ <;> simp [ordPart] at h0
              · cases c₁ with
                | none => simp [ordPart] at h0
                | some l₁ =>
                  cases l₁ with
                  | inl a₁ => cases l <;> cases a₁ <;> simp [ordPart] at h0
                  | inr a₁ => cases l <;> cases a₁ <;> simp [ordPart] at h0
            · exact hz
          simp [hwc]
      · simp [hn]
    rw [hK, hmat, Matrix.add_mul, Matrix.trace_add, hother, add_zero,
      trace_ordPairOp_mul_regState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
  congr 2
  have hsum : ∑ ku : Fin des.K, des.povm ku ⊗ₖ des.povm kv =
      (1 : CMatrix (TC.Dat k)) ⊗ₖ des.povm kv := by
    ext ⟨u, v⟩ ⟨u', v'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
    have h := congrFun (congrFun des.povm_sum u) u'
    rw [Matrix.sum_apply] at h; rw [h]
  rw [hsum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, QIT.partialTraceA, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ u' : TC.Dat k, ∑ v' : TC.Dat k,
        (if u = u' then (1 : ℂ) else 0) * des.povm kv v v' * envPairState P i w (u', v') (u, v)
      = ∑ u : TC.Dat k, ∑ v : TC.Dat k, ∑ v' : TC.Dat k,
          des.povm kv v v' * envPairState P i w (u, v') (u, v) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ v : TC.Dat k, ∑ v' : TC.Dat k, ∑ u : TC.Dat k,
          des.povm kv v v' * envPairState P i w (u, v') (u, v) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ v : TC.Dat k, ∑ v' : TC.Dat k,
          des.povm kv v v' * ∑ u : TC.Dat k, envPairState P i w (u, v') (u, v) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.mul_sum]

private theorem gen_trace_povm_mul_im_zero (des : Design (TC.Dat k)) (j : Fin des.K)
    {ρ : CMatrix (TC.Dat k)} (hρ : ρ.IsHermitian) :
    (des.povm j * ρ).trace.im = 0 := by
  have h : (des.povm j * ρ).trace = star (des.povm j * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
      (des.povm_posSemidef j).isHermitian.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.1 h.symm

private theorem shadow_second_conj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (des : Design ι) {ρ : CMatrix ι} (hρ : ρ.PosSemidef) (y : ι → ℂ) :
    ∑ kv : Fin des.K,
        ((Fintype.card ι : ℝ) * des.w kv * (star (des.g kv) ⬝ᵥ (ρ *ᵥ des.g kv)).re) *
        (star y ⬝ᵥ (shadow (star (des.g kv)) *ᵥ y)).re ^ 2 ≤
      3 * (star y ⬝ᵥ y).re ^ 2 * ρ.trace.re := by
  have hρt : ρᵀ.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hρ.isHermitian.transpose fun z => by
      rw [← Design.quad_star z ρ]
      exact hρ.dotProduct_mulVec_nonneg (star z)
  have hsec := des.conj.shadow_second hρt y
  have hterm : ∀ kv : Fin des.K,
      (star (des.conj.g kv) ⬝ᵥ (ρᵀ *ᵥ des.conj.g kv)).re =
        (star (des.g kv) ⬝ᵥ (ρ *ᵥ des.g kv)).re := fun kv => by
    change (star (star (des.g kv)) ⬝ᵥ (ρᵀ *ᵥ star (des.g kv))).re = _
    have hq := Design.quad_star (des.g kv) ρᵀ
    rw [Matrix.transpose_transpose] at hq
    exact congrArg Complex.re hq
  rw [Matrix.trace_transpose] at hsec
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun kv _ => by
    change _ = ((Fintype.card ι : ℝ) * des.w kv *
      (star (des.conj.g kv) ⬝ᵥ (ρᵀ *ᵥ des.conj.g kv)).re) *
      (star y ⬝ᵥ (shadow (des.conj.g kv) *ᵥ y)).re ^ 2
    rw [hterm kv]; rfl)) hsec

private def genCondM (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (isV : Bool) (mask : Fin P.L → Bool) (i : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (TC.Dat k) :=
  if mask i then
    let pair := envPairState P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i)
    let M := if isV then
      (if P.pattern i then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair)
    else QIT.partialTraceB pair
    (((2 * (genRecordLaw P bs des hp ψ hψ).prefixMass i r)⁻¹ : ℝ) : ℂ) • M
  else 0

private theorem genCondM_posSemidef (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (isV : Bool) (mask : Fin P.L → Bool) (i : Fin P.L) (r : SampleSeq P.L des) :
    (genCondM P bs des hp ψ hψ isV mask i r).PosSemidef := by
  dsimp only [genCondM]
  split_ifs with hm hv hpat
  · have hQ := QIT.partialTraceA_posSemidef (envPairState_posSemidef P i
      (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i))
    have hQt : (QIT.partialTraceA (envPairState P i
        (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i)))ᵀ.PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQ.isHermitian.transpose fun y => by
        rw [← Design.quad_star y]; exact hQ.dotProduct_mulVec_nonneg (star y)
    exact hQt.smul (Complex.zero_le_real.2
      (inv_nonneg.2 (mul_nonneg (by norm_num) ((genRecordLaw P bs des hp ψ hψ).prefixMass_nonneg i r))))
  · exact (QIT.partialTraceA_posSemidef (envPairState_posSemidef P i _)).smul
      (Complex.zero_le_real.2
        (inv_nonneg.2 (mul_nonneg (by norm_num) ((genRecordLaw P bs des hp ψ hψ).prefixMass_nonneg i r))))
  · exact (QIT.partialTraceB_posSemidef (envPairState_posSemidef P i _)).smul
      (Complex.zero_le_real.2
        (inv_nonneg.2 (mul_nonneg (by norm_num) ((genRecordLaw P bs des hp ψ hψ).prefixMass_nonneg i r))))
  · exact Matrix.PosSemidef.zero

private theorem shadow_mean_u_step (des : Design (TC.Dat k))
    (f : SampleRec des → ℝ) (ρu : CMatrix (TC.Dat k)) (hρu : ρu.IsHermitian)
    (hsu : ∀ ku : Fin des.K, ∑ kv : Fin des.K, f (some (ku, kv)) = 2⁻¹ * (des.povm ku * ρu).trace.re) :
    ∑ x : SampleRec des, (f x : ℂ) • (match x with | none => 0 | some (ku, _) => shadow (des.g ku)) =
      (2⁻¹ : ℂ) • ρu := by
  rw [Fintype.sum_option]
  simp only [smul_zero, zero_add, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_smul]
  have hsu' : ∀ ku : Fin des.K, (∑ kv : Fin des.K, (f (some (ku, kv)) : ℂ)) =
      ((2⁻¹ * (des.povm ku * ρu).trace.re : ℝ) : ℂ) := fun ku => by
    rw [← Complex.ofReal_sum]; exact congrArg Complex.ofReal (hsu ku)
  simp_rw [hsu']
  have hterm : ∀ ku : Fin des.K,
      ((2⁻¹ * (des.povm ku * ρu).trace.re : ℝ) : ℂ) • shadow (des.g ku) =
        (2⁻¹ : ℂ) • (((Fintype.card (TC.Dat k) : ℂ) * des.w ku *
          (star (des.g ku) ⬝ᵥ (ρu *ᵥ des.g ku))) • shadow (des.g ku)) := fun ku => by
    rw [smul_smul, ← des.trace_povm_mul ρu ku]; congr 1
    rw [Complex.ofReal_mul, show ((2⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) by norm_num]; congr 1
    exact Complex.ext (Complex.ofReal_re _)
      ((Complex.ofReal_im _).trans (gen_trace_povm_mul_im_zero des ku hρu).symm)
  simp_rw [hterm]; rw [← Finset.smul_sum, des.shadow_mean ρu]

private theorem shadow_mean_v_step (des : Design (TC.Dat k)) (b : Bool)
    (f : SampleRec des → ℝ) (ρv : CMatrix (TC.Dat k)) (hρv : ρv.IsHermitian)
    (hsv : ∀ kv : Fin des.K, ∑ ku : Fin des.K, f (some (ku, kv)) = 2⁻¹ * (des.povm kv * ρv).trace.re) :
    ∑ x : SampleRec des, (f x : ℂ) •
        (match x with
        | none => 0
        | some (_, kv) => if b then shadow (star (des.g kv)) else shadow (des.g kv)) =
      (2⁻¹ : ℂ) • (if b then ρvᵀ else ρv) := by
  rw [Fintype.sum_option]
  simp only [smul_zero, zero_add, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hsv' : ∀ kv : Fin des.K, (∑ ku : Fin des.K, (f (some (ku, kv)) : ℂ)) =
      ((2⁻¹ * (des.povm kv * ρv).trace.re : ℝ) : ℂ) := fun kv => by
    rw [← Complex.ofReal_sum]; exact congrArg Complex.ofReal (hsv kv)
  simp_rw [hsv']
  have hcoef : ∀ kv : Fin des.K,
      ((2⁻¹ * (des.povm kv * ρv).trace.re : ℝ) : ℂ) =
        (2⁻¹ : ℂ) * ((Fintype.card (TC.Dat k) : ℂ) * des.w kv *
          (star (des.g kv) ⬝ᵥ (ρv *ᵥ des.g kv))) := fun kv => by
    rw [← des.trace_povm_mul ρv kv, Complex.ofReal_mul,
      show ((2⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) by norm_num]; congr 1
    exact Complex.ext (Complex.ofReal_re _)
      ((Complex.ofReal_im _).trans (gen_trace_povm_mul_im_zero des kv hρv).symm)
  simp_rw [hcoef]; simp_rw [mul_smul (2⁻¹ : ℂ)]; rw [← Finset.smul_sum]; congr 1
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact des.shadow_mean ρv
  · simp only [↓reduceIte]; exact des.shadow_mean_conj ρv

private theorem gen_condExp_vec_false (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (mask : Fin P.L → Bool) (i : Fin P.L) (hm : mask i = true)
    (y : TC.Dat k → ℂ) (r : SampleSeq P.L des)
    (hpm : (genRecordLaw P bs des hp ψ hψ).prefixMass i r ≠ 0) :
    (genRecordLaw P bs des hp ψ hψ).condExp i
        (fun r' => (star y ⬝ᵥ (maskedEst des P.pattern false mask i (r' i) *ᵥ y)).re) r =
      (star y ⬝ᵥ (genCondM P bs des hp ψ hψ false mask i r *ᵥ y)).re := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  let law := genRecordLaw P bs des hp ψ hψ
  change law.condExp i _ r = _
  have hf_adapt : Records.DependsUpTo (Rec := fun _ : Fin P.L => SampleRec des) i
      (fun r' => (star y ⬝ᵥ (maskedEst des P.pattern false mask i (r' i) *ᵥ y)).re) :=
    fun r₁ r₂ h => by simp only [h i le_rfl]
  rw [law.condExp_eq_sum_update hf_adapt r]
  have hsum_eq : ∑ x : SampleRec des, law.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
      (star y ⬝ᵥ (maskedEst des P.pattern false mask i (Function.update r i x i) *ᵥ y)).re =
      (star y ⬝ᵥ ((∑ x : SampleRec des,
        (law.prefixMass ((i : ℕ) + 1) (Function.update r i x) : ℂ) •
          maskedEst des P.pattern false mask i x) *ᵥ y)).re := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Function.update_self, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  rw [hsum_eq]
  have hmean : ∑ x : SampleRec des,
      (law.prefixMass ((i : ℕ) + 1) (Function.update r i x) : ℂ) •
        maskedEst des P.pattern false mask i x =
      (2⁻¹ : ℂ) • QIT.partialTraceB (envPairState P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i)) := by
    have hm_eq : ∀ x, maskedEst des P.pattern false mask i x =
        (match x with | none => 0 | some (ku, _) => shadow (des.g ku)) := fun x => by
      cases x <;> simp [maskedEst, hm, estU]
    simp_rw [hm_eq]
    exact shadow_mean_u_step des (fun x => law.prefixMass ((i : ℕ) + 1) (Function.update r i x))
      _ (QIT.partialTraceB_posSemidef (envPairState_posSemidef P i _)).isHermitian
      (fun ku => genRecordLaw_sum_u P bs des hp ψ hψ i r ku)
  rw [hmean]
  simp only [genCondM, hm, ite_true, Bool.false_eq_true, ite_false, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  rw [show (2⁻¹ : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_inv]; ring

private lemma genCondM_true_eval (b : Bool) (pm : ℝ) (pat : Bool)
    (pair : CMatrix (TC.Dat k × TC.Dat k)) (h : b = true) :
    (if b then
      let M := if true then
        (if pat then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair)
      else QIT.partialTraceB pair
      (((2 * pm)⁻¹ : ℝ) : ℂ) • M
    else 0) =
    (((2 * pm)⁻¹ : ℝ) : ℂ) • (if pat then (QIT.partialTraceA pair)ᵀ else QIT.partialTraceA pair) := by
  subst h; rfl

private lemma genCondM_true_eq (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (mask : Fin P.L → Bool) (i : Fin P.L) (hm : mask i = true) (r : SampleSeq P.L des) :
    genCondM P bs des hp ψ hψ true mask i r =
      (((2 * (genRecordLaw P bs des hp ψ hψ).prefixMass i r)⁻¹ : ℝ) : ℂ) •
        (if P.pattern i then
          (QIT.partialTraceA (envPairState P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i)))ᵀ
        else QIT.partialTraceA (envPairState P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i))) :=
  genCondM_true_eval (mask i) _ (P.pattern i) _ hm

private lemma gen_condExp_true_finish {pm : ℝ} {y : TC.Dat k → ℂ} {M : CMatrix (TC.Dat k)} :
    (star y ⬝ᵥ (((2⁻¹ : ℂ) • M) *ᵥ y)).re / pm =
      (star y ⬝ᵥ ((((2 * pm)⁻¹ : ℝ) : ℂ) • M) *ᵥ y).re := by
  rw [show (2⁻¹ : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_inv]
  ring

private theorem gen_condExp_vec_true (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (mask : Fin P.L → Bool) (i : Fin P.L) (hm : mask i = true)
    (y : TC.Dat k → ℂ) (r : SampleSeq P.L des)
    (_hpm : (genRecordLaw P bs des hp ψ hψ).prefixMass i r ≠ 0) :
    (genRecordLaw P bs des hp ψ hψ).condExp i
        (fun r' => (star y ⬝ᵥ (maskedEst des P.pattern true mask i (r' i) *ᵥ y)).re) r =
      (star y ⬝ᵥ (genCondM P bs des hp ψ hψ true mask i r *ᵥ y)).re := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  have hf_adapt : Records.DependsUpTo (Rec := fun _ : Fin P.L => SampleRec des) i
      (fun r' => (star y ⬝ᵥ (maskedEst des P.pattern true mask i (r' i) *ᵥ y)).re) :=
    fun r₁ r₂ h => by simp only [h i le_rfl]
  rw [(genRecordLaw P bs des hp ψ hψ).condExp_eq_sum_update hf_adapt r]
  have hsum_eq : ∑ x : SampleRec des,
      (genRecordLaw P bs des hp ψ hψ).prefixMass ((i : ℕ) + 1) (Function.update r i x) *
      (star y ⬝ᵥ (maskedEst des P.pattern true mask i (Function.update r i x i) *ᵥ y)).re =
      (star y ⬝ᵥ ((∑ x : SampleRec des,
        ((genRecordLaw P bs des hp ψ hψ).prefixMass ((i : ℕ) + 1) (Function.update r i x) : ℂ) •
          maskedEst des P.pattern true mask i x) *ᵥ y)).re := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Function.update_self, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  rw [hsum_eq]
  have hm_eq : ∀ x, maskedEst des P.pattern true mask i x =
      (match x with
      | none => 0
      | some (_, kv) => if P.pattern i then shadow (star (des.g kv)) else shadow (des.g kv)) :=
    fun x => by cases x <;> simp [maskedEst, hm, estV]
  have hmean : ∑ x : SampleRec des,
      ((genRecordLaw P bs des hp ψ hψ).prefixMass ((i : ℕ) + 1) (Function.update r i x) : ℂ) •
        maskedEst des P.pattern true mask i x =
      (2⁻¹ : ℂ) • (if P.pattern i then
        (QIT.partialTraceA (envPairState P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i)))ᵀ
      else QIT.partialTraceA (envPairState P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i))) := by
    simp_rw [hm_eq]
    exact shadow_mean_v_step des (P.pattern i)
      (fun x => (genRecordLaw P bs des hp ψ hψ).prefixMass ((i : ℕ) + 1) (Function.update r i x))
      _ (QIT.partialTraceA_posSemidef (envPairState_posSemidef P i _)).isHermitian
      (fun kv => genRecordLaw_sum_v P bs des hp ψ hψ i r kv)
  rw [hmean, genCondM_true_eq P bs des hp ψ hψ mask i hm r]
  exact gen_condExp_true_finish

private theorem gen_condExp_vec (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (isV : Bool) (mask : Fin P.L → Bool) (i : Fin P.L)
    (y : TC.Dat k → ℂ) (r : SampleSeq P.L des) :
    (genRecordLaw P bs des hp ψ hψ).condExp i
        (fun r' => (star y ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ y)).re) r =
      (star y ⬝ᵥ (genCondM P bs des hp ψ hψ isV mask i r *ᵥ y)).re := by
  by_cases hm : mask i = true
  · by_cases hpm : (genRecordLaw P bs des hp ψ hψ).prefixMass i r = 0
    · rw [(genRecordLaw P bs des hp ψ hψ).condExp_of_prefixMass_eq_zero hpm, genCondM, if_pos hm]
      simp [hpm]
    · cases isV
      · exact gen_condExp_vec_false P bs des hp ψ hψ mask i hm y r hpm
      · exact gen_condExp_vec_true P bs des hp ψ hψ mask i hm y r hpm
  · simp only [maskedEst, hm, ite_false, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re,
      genCondM]
    simp [Records.condExp]

private theorem gen_condExp_sq (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (isV : Bool) (mask : Fin P.L → Bool) (i : Fin P.L)
    {y : TC.Dat k → ℂ} (hy : ∑ a, ‖y a‖ ^ 2 ≤ 1) (r : SampleSeq P.L des) :
    (genRecordLaw P bs des hp ψ hψ).condExp i
        (fun r' => (star y ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ y)).re ^ 2) r ≤
      if mask i then (3 / 2 : ℝ) else 0 := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  let law := genRecordLaw P bs des hp ψ hψ
  have hpair_tr : (envPairState P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i)).trace.re ≤
      law.prefixMass i r :=
    (trace_envPairState_le P i _).trans_eq <| by
      rw [bs.slotOps_blank_mulVec P hp i (genRecHistory_blank P bs des ψ r i),
        genDevLaw_prefixMass]
  have hy_re : (star y ⬝ᵥ y).re ≤ 1 := by
    simpa [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hy
  have hy_nn : 0 ≤ (star y ⬝ᵥ y).re := by
    have : (star y ⬝ᵥ y).re = ∑ a, ‖y a‖ ^ 2 := by
      simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [this]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy_sq : (star y ⬝ᵥ y).re ^ 2 ≤ 1 := by nlinarith
  change law.condExp i _ r ≤ _
  by_cases hm : mask i = true
  · rw [if_pos hm]
    by_cases hpm : law.prefixMass i r = 0
    · rw [law.condExp_of_prefixMass_eq_zero hpm]; norm_num
    · have hpm_pos : 0 < law.prefixMass i r :=
        lt_of_le_of_ne (law.prefixMass_nonneg i r) (Ne.symm hpm)
      have hf_adapt : Records.DependsUpTo (Rec := fun _ : Fin P.L => SampleRec des) i
          (fun r' => (star y ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ y)).re ^ 2) :=
        fun r₁ r₂ h => by simp only [h i le_rfl]
      rw [law.condExp_eq_sum_update hf_adapt r]
      set pair := envPairState P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i)
      have hpair_psd := envPairState_posSemidef P i (bs.slotOps i *ᵥ genRecHistory P bs des ψ r i)
      have hsum_le : ∑ x : SampleRec des, law.prefixMass ((i : ℕ) + 1) (Function.update r i x) *
          (star y ⬝ᵥ (maskedEst des P.pattern isV mask i (Function.update r i x i) *ᵥ y)).re ^ 2 ≤
          (3 / 2 : ℝ) * pair.trace.re := by
        simp_rw [Function.update_self]
        rw [Fintype.sum_option]
        have hnone : maskedEst des P.pattern isV mask i none = 0 := by
          cases isV <;> simp [maskedEst, hm, estU, estV]
        rw [hnone, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, zero_pow two_ne_zero,
          mul_zero, zero_add, Fintype.sum_prod_type]
        cases isV
        · set ρu := QIT.partialTraceB pair
          have hρu := QIT.partialTraceB_posSemidef hpair_psd
          calc ∑ ku : Fin des.K, ∑ kv : Fin des.K,
                law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) *
                  (star y ⬝ᵥ (maskedEst des P.pattern false mask i (some (ku, kv)) *ᵥ y)).re ^ 2
              = 2⁻¹ * ∑ ku : Fin des.K,
                  ((Fintype.card (TC.Dat k) : ℝ) * des.w ku *
                    (star (des.g ku) ⬝ᵥ (ρu *ᵥ des.g ku)).re) *
                  (star y ⬝ᵥ (shadow (des.g ku) *ᵥ y)).re ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ku _ => ?_
                simp_rw [maskedEst, hm, Bool.false_eq_true, ite_true, ite_false, estU,
                  ← Finset.sum_mul]
                have htr : (des.povm ku * ρu).trace.re =
                    (Fintype.card (TC.Dat k) : ℝ) * des.w ku * (star (des.g ku) ⬝ᵥ (ρu *ᵥ des.g ku)).re := by
                  rw [des.trace_povm_mul ρu ku]
                  rw [show ((Fintype.card (TC.Dat k) : ℂ) * (des.w ku : ℂ)) =
                    (((Fintype.card (TC.Dat k) : ℝ) * des.w ku : ℝ) : ℂ) by push_cast; rfl,
                    Complex.re_ofReal_mul]
                rw [genRecordLaw_sum_u P bs des hp ψ hψ i r ku, htr]; ring
            _ ≤ 2⁻¹ * (3 * (star y ⬝ᵥ y).re ^ 2 * ρu.trace.re) :=
                mul_le_mul_of_nonneg_left (des.shadow_second hρu y) (by norm_num)
            _ ≤ (3 / 2 : ℝ) * pair.trace.re := by
                rw [QIT.partialTraceB_trace]
                have htr_nn : 0 ≤ pair.trace.re := (Complex.nonneg_iff.1 hpair_psd.trace_nonneg).1
                nlinarith
        · set ρv := QIT.partialTraceA pair
          have hρv := QIT.partialTraceA_posSemidef hpair_psd
          rw [Finset.sum_comm]
          cases hpat : P.pattern i
          · calc ∑ kv : Fin des.K, ∑ ku : Fin des.K,
                  law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) *
                    (star y ⬝ᵥ (maskedEst des P.pattern true mask i (some (ku, kv)) *ᵥ y)).re ^ 2
                = 2⁻¹ * ∑ kv : Fin des.K,
                    ((Fintype.card (TC.Dat k) : ℝ) * des.w kv *
                      (star (des.g kv) ⬝ᵥ (ρv *ᵥ des.g kv)).re) *
                    (star y ⬝ᵥ (shadow (des.g kv) *ᵥ y)).re ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun kv _ => ?_
                  simp_rw [maskedEst, hm, ite_true, estV, hpat, Bool.false_eq_true, ite_false,
                    ← Finset.sum_mul]
                  have htr : (des.povm kv * ρv).trace.re =
                      (Fintype.card (TC.Dat k) : ℝ) * des.w kv * (star (des.g kv) ⬝ᵥ (ρv *ᵥ des.g kv)).re := by
                    rw [des.trace_povm_mul ρv kv]
                    rw [show ((Fintype.card (TC.Dat k) : ℂ) * (des.w kv : ℂ)) =
                      (((Fintype.card (TC.Dat k) : ℝ) * des.w kv : ℝ) : ℂ) by push_cast; rfl,
                      Complex.re_ofReal_mul]
                  rw [genRecordLaw_sum_v P bs des hp ψ hψ i r kv, htr]; ring
              _ ≤ 2⁻¹ * (3 * (star y ⬝ᵥ y).re ^ 2 * ρv.trace.re) :=
                  mul_le_mul_of_nonneg_left (des.shadow_second hρv y) (by norm_num)
              _ ≤ (3 / 2 : ℝ) * pair.trace.re := by
                  rw [QIT.partialTraceA_trace]
                  have htr_nn : 0 ≤ pair.trace.re := (Complex.nonneg_iff.1 hpair_psd.trace_nonneg).1
                  nlinarith
          · calc ∑ kv : Fin des.K, ∑ ku : Fin des.K,
                  law.prefixMass ((i : ℕ) + 1) (Function.update r i (some (ku, kv))) *
                    (star y ⬝ᵥ (maskedEst des P.pattern true mask i (some (ku, kv)) *ᵥ y)).re ^ 2
                = 2⁻¹ * ∑ kv : Fin des.K,
                    ((Fintype.card (TC.Dat k) : ℝ) * des.w kv *
                      (star (des.g kv) ⬝ᵥ (ρv *ᵥ des.g kv)).re) *
                    (star y ⬝ᵥ (shadow (star (des.g kv)) *ᵥ y)).re ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun kv _ => ?_
                  simp_rw [maskedEst, hm, ite_true, estV, hpat, ite_true, ← Finset.sum_mul]
                  have htr : (des.povm kv * ρv).trace.re =
                      (Fintype.card (TC.Dat k) : ℝ) * des.w kv * (star (des.g kv) ⬝ᵥ (ρv *ᵥ des.g kv)).re := by
                    rw [des.trace_povm_mul ρv kv]
                    rw [show ((Fintype.card (TC.Dat k) : ℂ) * (des.w kv : ℂ)) =
                      (((Fintype.card (TC.Dat k) : ℝ) * des.w kv : ℝ) : ℂ) by push_cast; rfl,
                      Complex.re_ofReal_mul]
                  rw [genRecordLaw_sum_v P bs des hp ψ hψ i r kv, htr]
                  simp only [mul_assoc]
              _ ≤ 2⁻¹ * (3 * (star y ⬝ᵥ y).re ^ 2 * ρv.trace.re) :=
                  mul_le_mul_of_nonneg_left (shadow_second_conj des hρv y) (by norm_num)
              _ ≤ (3 / 2 : ℝ) * pair.trace.re := by
                  rw [QIT.partialTraceA_trace]
                  have htr_nn : 0 ≤ pair.trace.re := (Complex.nonneg_iff.1 hpair_psd.trace_nonneg).1
                  nlinarith
      rw [div_eq_inv_mul]
      calc (law.prefixMass i r)⁻¹ * _ ≤ (law.prefixMass i r)⁻¹ * ((3 / 2 : ℝ) * pair.trace.re) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hpm_pos.le)
        _ ≤ (law.prefixMass i r)⁻¹ * ((3 / 2 : ℝ) * law.prefixMass i r) := by
            gcongr
        _ = 3 / 2 := by field_simp [hpm_pos.ne']
  · rw [if_neg hm]
    by_cases hpm : law.prefixMass i r = 0
    · rw [law.condExp_of_prefixMass_eq_zero hpm]
    · have h0 : (fun r' : SampleSeq P.L des =>
          (star y ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ y)).re ^ 2) = fun _ => 0 := by
        funext r'; simp [maskedEst, hm]
      rw [h0, law.condExp_eq_sum_update (Records.dependsUpTo_const i 0) r]; simp

/-- `Good`-sample tail bound for arbitrary `BSlotData` (`LAppGoodSamples.bad_mass_le_exp` only
uses `pairState`-free properties of `sampleDevice`, so it holds for arbitrary `B` supplies). -/
theorem gen_bad_mass_le_exp (des : Design (TC.Dat k)) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ψ : In × R → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : P.L ≤ 2 * HP.m)
    {K : ℝ} (hK : 40 ≤ K) :
    (genRecordLaw P bs des hp ψ hψ).law.toOuterMeasure (Good des P.pattern HP.T₀ K)ᶜ ≤
      ENNReal.ofReal (10 * Real.exp (-(1 / 16 : ℝ) * K * HP.b)) := by
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  let law := genRecordLaw P bs des hp ψ hψ
  let condM := genCondM P bs des hp ψ hψ
  have hcondM_psd := genCondM_posSemidef P bs des hp ψ hψ
  have hcondExp_vec := gen_condExp_vec P bs des hp ψ hψ
  have hcondExp_sq : ∀ (isV : Bool) (mask : Fin P.L → Bool) (i : Fin P.L)
      {y : TC.Dat k → ℂ} (_ : ∑ a, ‖y a‖ ^ 2 ≤ 1) (r : SampleSeq P.L des),
      law.condExp i (fun r' => (star y ⬝ᵥ (maskedEst des P.pattern isV mask i (r' i) *ᵥ y)).re ^ 2) r ≤
        if mask i then (3 / 2 : ℝ) else 0 :=
    fun isV mask i _ hy r => gen_condExp_sq P bs des hp ψ hψ isV mask i hy r
  let t : ℝ := K * HP.T₀ / 2
  have ht : 0 ≤ t := by
    dsimp [t, TC.HighParams.T₀]
    exact div_nonneg (mul_nonneg (by linarith)
      (mul_nonneg (le_trans zero_le_one (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) HP.n_le_b)) (by positivity))) (by norm_num)
  let σ2 : ℝ := 3 * (HP.b * (4 : ℝ) ^ k)
  have hσ : (3 / 2 : ℝ) * (P.L : ℝ) ≤ σ2 := by
    have hL' : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
    rw [HP.hm] at hL'; dsimp [σ2]; linarith
  let B : Bool → (Fin P.L → Bool) → Set (SampleSeq P.L des) := fun isV mask =>
    {r | ∃ s : ℕ, ¬ (((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤
      maskedSi des P.pattern isV mask s r)}
  have hB_le : ∀ (isV : Bool) (mask : Fin P.L → Bool),
      law.law.toOuterMeasure (B isV mask) ≤
        ENNReal.ofReal (2 * ((sphereNet (TC.Dat k)).card : ℝ) *
          Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
    intro isV mask
    let ev (z : EuclideanSpace ℂ (TC.Dat k)) : Set (SampleSeq P.L des) :=
      {r | ∃ j : Fin P.L,
        t ≤ |∑ i ∈ Finset.Iic j,
          ((star (WithLp.ofLp z) ⬝ᵥ (maskedEst des P.pattern isV mask i (r i) *ᵥ WithLp.ofLp z)).re -
            law.condExp i (fun r' => (star (WithLp.ofLp z) ⬝ᵥ
              (maskedEst des P.pattern isV mask i (r' i) *ᵥ WithLp.ofLp z)).re) r)|}
    have hsub : B isV mask ⊆ ⋃ z ∈ sphereNet (TC.Dat k), ev z := by
      rintro r ⟨s, hs⟩
      have hneg_le_zero : ((-(2 * t) : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ 0 := by
        rw [Matrix.le_iff, zero_sub, ← neg_smul, ← Complex.ofReal_neg, neg_neg]
        exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))
      have hs_pos : 0 < s := by
        rcases Nat.eq_zero_or_pos s with rfl | h
        · exact absurd (by rwa [maskedSi_zero]) hs
        · exact h
      have hL_pos : 0 < P.L := by
        rcases Nat.eq_zero_or_pos P.L with hL0 | h
        · exfalso
          have h0 : maskedSi des P.pattern isV mask s r = 0 :=
            Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
          exact hs (h0 ▸ hneg_le_zero)
        · exact h
      let j : Fin P.L := ⟨min s P.L - 1, by omega⟩
      have hfilt : Finset.univ.filter (fun i : Fin P.L => (i : ℕ) < s) = Finset.Iic j := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
          Fin.le_iff_val_le_val, j]; have := i.isLt; omega
      have hSi_eq : maskedSi des P.pattern isV mask s r =
          ∑ i ∈ Finset.Iic j, maskedEst des P.pattern isV mask i (r i) := by
        rw [maskedSi, hfilt]
      let Q : CMatrix (TC.Dat k) := ∑ i ∈ Finset.Iic j, condM isV mask i r
      have hQ_psd : Q.PosSemidef := Matrix.posSemidef_sum _ fun i _ => hcondM_psd isV mask i r
      have hnet : ∃ z ∈ sphereNet (TC.Dat k),
          t < |reQuad (maskedSi des P.pattern isV mask s r - Q) z| := by
        by_contra hcon; push Not at hcon
        have hlo := neg_le_of_net_sub (maskedSi_isHermitian des P.pattern isV mask s r) hQ_psd ht hcon
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hlo
        exact hs hlo
      obtain ⟨z, hz, hlt⟩ := hnet
      refine Set.mem_iUnion₂.2 ⟨z, hz, j, hlt.le.trans_eq ?_⟩
      congr 1; rw [reQuad_sub, hSi_eq]
      have hre_sum : ∀ f : Fin P.L → CMatrix (TC.Dat k),
          reQuad (∑ i ∈ Finset.Iic j, f i) z =
            ∑ i ∈ Finset.Iic j, (star (WithLp.ofLp z) ⬝ᵥ (f i *ᵥ WithLp.ofLp z)).re := fun f => by
        simp only [reQuad_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      rw [hre_sum, hre_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; exact (hcondExp_vec isV mask i (WithLp.ofLp z) r).symm
    have hterm : ∀ z ∈ sphereNet (TC.Dat k),
        law.law.toOuterMeasure (ev z) ≤
          ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
      intro z hz
      have hnorm_z : ∑ a, ‖WithLp.ofLp z a‖ ^ 2 ≤ 1 := by
        rw [← LAppGoodSamplesAux.re_star_dotProduct_self]
        have h1 : (star (WithLp.ofLp z) ⬝ᵥ WithLp.ofLp z).re = reQuad (1 : CMatrix (TC.Dat k)) z := by
          rw [reQuad_def, Matrix.one_mulVec]
        rw [h1, reQuad_one, norm_of_mem_sphereNet hz]; norm_num
      let f (i : Fin P.L) (r : SampleSeq P.L des) : ℝ :=
        (star (WithLp.ofLp z) ⬝ᵥ (maskedEst des P.pattern isV mask i (r i) *ᵥ WithLp.ofLp z)).re
      let V (i : Fin P.L) (_ : SampleSeq P.L des) : ℝ := if mask i then 3 / 2 else 0
      have hhadapt : ∀ i, Records.DependsUpTo i (f i) := fun i _ _ h => by simp [f, h i le_rfl]
      have hbd : ∀ i r, |f i r| ≤ (2 : ℝ) ^ k := fun i r =>
        (abs_re_quad_maskedEst_le des P.pattern isV mask i (r i) (WithLp.ofLp z)).trans <| by
          have := mul_le_mul_of_nonneg_left hnorm_z (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)
          simpa using this
      have hV : ∀ i r, law.condExp i (fun r' => f i r' ^ 2) r ≤ V i r := fun i r =>
        hcondExp_sq isV mask i hnorm_z r
      have hsum_V : ∀ (j : Fin P.L) (r : SampleSeq P.L des), ∑ i ∈ Finset.Iic j, V i r ≤ σ2 := by
        intro j r
        calc ∑ i ∈ Finset.Iic j, V i r
            ≤ ∑ i : Fin P.L, V i r := Finset.sum_le_univ_sum_of_nonneg fun i => by
                dsimp [V]; split_ifs <;> norm_num
          _ = (3 / 2 : ℝ) * ((Finset.univ.filter fun i : Fin P.L => mask i = true).card : ℝ) := by
                simp only [V]
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ (3 / 2 : ℝ) * (P.L : ℝ) := by
                gcongr
                exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
          _ ≤ σ2 := hσ
      have hfr := law.freedman_centered (f := f) (V := V) (M := (2 : ℝ) ^ k) t σ2 hhadapt hbd hV ht
      refine (MeasureTheory.measure_mono ?_).trans hfr
      intro r ⟨j, hj⟩; exact ⟨j, hj, hsum_V j r⟩
    calc law.law.toOuterMeasure (B isV mask)
        ≤ law.law.toOuterMeasure (⋃ z ∈ sphereNet (TC.Dat k), ev z) := MeasureTheory.measure_mono hsub
      _ ≤ ∑ z ∈ sphereNet (TC.Dat k), law.law.toOuterMeasure (ev z) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ sphereNet (TC.Dat k),
            ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (2 * ((sphereNet (TC.Dat k)).card : ℝ) *
            Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
  have h2t : 2 * t = K * HP.T₀ := by dsimp [t]; ring
  have hsub : (Good des P.pattern HP.T₀ K)ᶜ ⊆
      B false (inList P.pattern .uA) ∪ B false (inList P.pattern .uB) ∪
        B true (inList P.pattern .v) ∪
        B true (fun j => decide (P.pattern j = false)) ∪
        B true (fun j => decide (P.pattern j = true)) := by
    intro r hr; by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
    apply hr; refine ⟨fun ℓ s => ?_, fun b s => ?_⟩
    · rw [Si_eq_maskedSi, ← h2t]; cases ℓ
      · exact not_not.1 fun h => h1 ⟨s, h⟩
      · exact not_not.1 fun h => h2 ⟨s, h⟩
      · exact not_not.1 fun h => h3 ⟨s, h⟩
    · rw [SiVPart_eq_maskedSi, ← h2t]; cases b
      · exact not_not.1 fun h => h4 ⟨s, h⟩
      · exact not_not.1 fun h => h5 ⟨s, h⟩
  set q : ℝ := 2 * ((sphereNet (TC.Dat k)).card : ℝ) *
    Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3)))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hunion : law.law.toOuterMeasure (Good des P.pattern HP.T₀ K)ᶜ ≤ ENNReal.ofReal (5 * q) := by
    calc law.law.toOuterMeasure (Good des P.pattern HP.T₀ K)ᶜ
        ≤ law.law.toOuterMeasure _ := MeasureTheory.measure_mono hsub
      _ ≤ law.law.toOuterMeasure (B false (inList P.pattern .uA)) +
            law.law.toOuterMeasure (B false (inList P.pattern .uB)) +
            law.law.toOuterMeasure (B true (inList P.pattern .v)) +
            law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = false))) +
            law.law.toOuterMeasure (B true (fun j => decide (P.pattern j = true))) := by
          repeat' refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact le_rfl
      _ ≤ ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q +
            ENNReal.ofReal q + ENNReal.ofReal q := by
          exact add_le_add (add_le_add (add_le_add (add_le_add (hB_le _ _) (hB_le _ _))
            (hB_le _ _)) (hB_le _ _)) (hB_le _ _)
      _ = ENNReal.ofReal (5 * q) := by
          rw [← ENNReal.ofReal_add hq0 hq0, ← ENNReal.ofReal_add (by positivity) hq0,
            ← ENNReal.ofReal_add (by positivity) hq0, ← ENNReal.ofReal_add (by positivity) hq0]
          congr 1; ring
  refine hunion.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard : ((sphereNet (TC.Dat k)).card : ℝ) ≤ Real.exp (5 * (2 : ℝ) ^ k) := by
    simpa [LC.card_bits] using card_sphereNet_le_exp (TC.Dat k)
  have hexp : Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3))) ≤
      Real.exp (-(3 / 16 : ℝ) * K * HP.b) :=
    Real.exp_le_exp.2 (LAppGoodSamplesAux.freedman_exp_good_le_nine HP.b_pos (by linarith))
  have hcomb : ((sphereNet (TC.Dat k)).card : ℝ) *
      Real.exp (-(t ^ 2) / (2 * (σ2 + 2 * (2 : ℝ) ^ k * t / 3))) ≤
      Real.exp (-(1 / 16 : ℝ) * K * HP.b) := by
    calc _ ≤ Real.exp (5 * (2 : ℝ) ^ k) * Real.exp (-(3 / 16 : ℝ) * K * HP.b) :=
          mul_le_mul hcard hexp (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (5 * (2 : ℝ) ^ k + -(3 / 16 : ℝ) * K * HP.b) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 16 : ℝ) * K * HP.b) := by
          refine Real.exp_le_exp.2 ?_
          have := HP.n_le_b; have := HP.b_pos; nlinarith
  dsimp [q]; linarith

end GenRuns

end BSlotModel

/-! ### `F_extend` (`[H21]` (6), FL17) and `F_resolution` (`[H21]` (7)–(8), FL36) -/

section ExtendAndResolution

variable {k D : ℕ} {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
  (P : TC.Protocol D In Out) {R : Type} [Fintype R] [DecidableEq R]
  (oL : TC.Lens (Out × P.Junk) (TC.Dat k)) (rL : TC.Lens R (TC.Dat k))
  (hoL : oL.Lawful) (hrL : rL.Lawful)
  (des : Design (TC.Dat k))

private theorem op1_ne_out_lift_mul {X X' : Type} [Fintype X] [DecidableEq X]
    [Fintype X'] [DecidableEq X']
    (oL : TC.Lens X (TC.Dat k)) (oL' : TC.Lens X' (TC.Dat k))
    (hoL : oL.Lawful) (hoL' : oL'.Lawful)
    (A : Matrix X' X ℂ) {addr : TC.Addr P.L} (ha : addr ≠ .out) (M : CMatrix (TC.Dat k)) :
    (A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 addr M =
    (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL' rL hoL' hrL).op1 addr M *
      (A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) := by
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    TC.Regs.op1_apply, Fintype.sum_prod_type]
  have hlk : ∀ (X₀ : Type) [Fintype X₀] [DecidableEq X₀] (oL₀ : TC.Lens X₀ (TC.Dat k)) (hoL₀ : oL₀.Lawful)
      (a' a : X₀) (b' b : R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)),
      ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL₀ rL hoL₀ hrL).lens addr).link
        (a', b') (a, b) =
        if a' = a then (TC.refEnvLens rL addr).link b' b else none := by
    intro X₀ _ _ oL₀ hoL₀ a' a b' b
    change ((TC.cfgLens oL₀ rL addr).link (a', b') (a, b)) = _
    rw [TC.cfgLens_of_ne_out oL₀ rL ha]
    simp only [TC.Lens.link, TC.Lens.snd]
    cases h1 : (TC.refEnvLens rL addr).get b' <;> cases h2 : (TC.refEnvLens rL addr).get b <;>
      by_cases ha' : a' = a <;> simp [ha', h1, h2, Prod.mk.injEq]
  simp_rw [hlk]
  have hL : ∑ x₁ : X, ∑ r₁ : R, ∑ e₁ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
      (A x' x₁ * if (r', e') = (r₁, e₁) then 1 else 0) *
      ((if x₁ = x then (TC.refEnvLens rL addr).link (r₁, e₁) (r, e) else none).elim 0
        fun p => M p.1 p.2) =
      A x' x * ((TC.refEnvLens rL addr).link (r', e') (r, e) |>.elim 0 fun p => M p.1 p.2) := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single r']
      · rw [Finset.sum_eq_single e']
        · simp
        · intro e₁ _ he₁; simp [he₁.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r₁ _ hr₁; exact Finset.sum_eq_zero fun e₁ _ => by simp [hr₁.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x₁ _ hx₁
      exact Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => by simp [hx₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ x₁ : X', ∑ r₁ : R, ∑ e₁ : TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k),
      ((if x' = x₁ then (TC.refEnvLens rL addr).link (r', e') (r₁, e₁) else none).elim 0
        fun p => M p.1 p.2) *
      (A x₁ x * if (r₁, e₁) = (r, e) then 1 else 0) =
      ((TC.refEnvLens rL addr).link (r', e') (r, e) |>.elim 0 fun p => M p.1 p.2) *
        A x' x := by
    rw [Finset.sum_eq_single x']
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single e]
        · simp
        · intro e₁ _ he₁; simp [he₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r₁ _ hr₁; exact Finset.sum_eq_zero fun e₁ _ => by simp [hr₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x₁ _ hx₁
      exact Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => by simp [hx₁.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, mul_comm]

private theorem FtCfg_lift_mul {X X' : Type} [Fintype X] [DecidableEq X]
    [Fintype X'] [DecidableEq X']
    (oL : TC.Lens X (TC.Dat k)) (oL' : TC.Lens X' (TC.Dat k))
    (hoL : oL.Lawful) (hoL' : oL'.Lawful)
    (A : Matrix X' X ℂ) (a : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    (A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
      FtCfg oL rL hoL hrL des P.pattern a t r =
    FtCfg oL' rL hoL' hrL des P.pattern a t r *
      (A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let ℛ' := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL' rL hoL' hrL
  have hbell : ∀ {u v : TC.Addr P.L}, u ≠ .out → v ≠ .out → u ≠ v →
      (A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) * ℛ.bellAt u v =
      ℛ'.bellAt u v * (A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) := by
    intro u v hu hv huv
    rw [ℛ.bellAt_eq_sum_pauli huv, ℛ'.bellAt_eq_sum_pauli huv,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun M _ => ?_
    rw [← Matrix.mul_assoc, op1_ne_out_lift_mul P rL hrL oL oL' hoL hoL' A hu,
      Matrix.mul_assoc, op1_ne_out_lift_mul P rL hrL oL oL' hoL hoL' A hv, ← Matrix.mul_assoc]
  have hop2_one : ∀ {u v : TC.Addr P.L}, u ≠ .out → v ≠ .out → u ≠ v →
      (A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) * ℛ.op2 u v 1 =
      ℛ'.op2 u v 1 * (A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) := by
    intro u v hu hv huv
    rw [ℛ.op2_one huv, ℛ'.op2_one huv, ← Matrix.mul_assoc,
      op1_ne_out_lift_mul P rL hrL oL oL' hoL hoL' A hu, Matrix.mul_assoc,
      op1_ne_out_lift_mul P rL hrL oL oL' hoL hoL' A hv, ← Matrix.mul_assoc]
  unfold FtCfg
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hst : s ≠ t := ne_of_lt (Finset.mem_filter.1 hs).2.2.1
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  set K : Matrix (TC.Cfg X' R P.L (LC.Lab2 k ⊕ LC.Lab2 k))
      (TC.Cfg X R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ℂ :=
    A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
  have h1 : K * slotSignOpCfg (X := X) s = slotSignOpCfg (X := X') s * K :=
    kron_one_mul_envRegOp (R := R) A s (ordSignOp k)
  have h2 : K * envRegOp (X := X) (R := R) s (ordPairOp (k := k) (P.pattern s) 1) =
      envRegOp (X := X') (R := R) s (ordPairOp (k := k) (P.pattern s) 1) * K :=
    kron_one_mul_envRegOp (R := R) A s (ordPairOp (k := k) (P.pattern s) 1)
  have h3 : K * Ji ℛ des P.pattern a s r .ref = Ji ℛ' des P.pattern a s r .ref * K := by
    rw [Ji, Ji, sampleJ_eq ℛ (by simp), sampleJ_eq ℛ' (by simp), Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hC := op1_ne_out_lift_mul P rL hrL oL oL' hoL hoL' A (by simp : TC.Addr.slotIn s ≠ .out)
      (Cu des P.pattern a s r)
    have hB := hbell (by simp : TC.Addr.ref ≠ .out) (by simp : TC.Addr.slotIn s ≠ .out) (by simp : TC.Addr.ref ≠ .slotIn s)
    have hO := hop2_one (by simp : TC.Addr.ref ≠ .out) (by simp : TC.Addr.slotIn s ≠ .out) (by simp : TC.Addr.ref ≠ .slotIn s)
    set c0 : ℂ := ((4 : ℂ) ^ k)⁻¹
    set C₁ := ℛ.op1 (.slotIn s) (Cu des P.pattern a s r)
    set C₂ := ℛ'.op1 (.slotIn s) (Cu des P.pattern a s r)
    set M₁ := ℛ.bellAt .ref (.slotIn s) - c0 • ℛ.op2 .ref (.slotIn s) 1
    set M₂ := ℛ'.bellAt .ref (.slotIn s) - c0 • ℛ'.op2 .ref (.slotIn s) 1
    have hBO : K * M₁ = M₂ * K := by
      dsimp only [M₁, M₂]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hB, hO]
    calc K * (C₁ * M₁ * C₁)
        = (K * C₁) * M₁ * C₁ := by simp only [Matrix.mul_assoc]
      _ = (C₂ * K) * M₁ * C₁ := by rw [hC]
      _ = C₂ * (K * M₁) * C₁ := by simp only [Matrix.mul_assoc]
      _ = C₂ * (M₂ * K) * C₁ := by rw [hBO]
      _ = C₂ * M₂ * (K * C₁) := by simp only [Matrix.mul_assoc]
      _ = C₂ * M₂ * (C₂ * K) := by rw [hC]
      _ = (C₂ * M₂ * C₂) * K := by simp only [Matrix.mul_assoc]
  have h4 : K * EstSample ℛ des P.pattern a s t r = EstSample ℛ' des P.pattern a s t r * K := by
    rw [EstSample, EstSample, sampleE, sampleE]
    have hR := op1_ne_out_lift_mul P rL hrL oL oL' hoL hoL' A (by simp : TC.Addr.slotOut s ≠ .out)
      (normWeight (Cv des P.pattern a s r))
    have hB := hbell (by simp : TC.Addr.slotOut s ≠ .out) (by simp : TC.Addr.slotOut t ≠ .out)
      (by simpa [TC.Addr.slotOut.injEq] using hst)
    set R₁ := ℛ.op1 (.slotOut s) (normWeight (Cv des P.pattern a s r))
    set R₂ := ℛ'.op1 (.slotOut s) (normWeight (Cv des P.pattern a s r))
    set B₁ := ℛ.bellAt (.slotOut s) (.slotOut t)
    set B₂ := ℛ'.bellAt (.slotOut s) (.slotOut t)
    calc K * (R₁ * B₁ * R₁)
        = (K * R₁) * B₁ * R₁ := by simp only [Matrix.mul_assoc]
      _ = (R₂ * K) * B₁ * R₁ := by rw [hR]
      _ = R₂ * (K * B₁) * R₁ := by simp only [Matrix.mul_assoc]
      _ = R₂ * (B₂ * K) * R₁ := by rw [hB]
      _ = R₂ * B₂ * (K * R₁) := by simp only [Matrix.mul_assoc]
      _ = R₂ * B₂ * (R₂ * K) := by rw [hR]
      _ = (R₂ * B₂ * R₂) * K := by simp only [Matrix.mul_assoc]
  set s₁ := slotSignOpCfg (X := X) (R := R) (L := P.L) s
  set s₂ := slotSignOpCfg (X := X') (R := R) (L := P.L) s
  set o₁ := envRegOp (X := X) (R := R) s (ordPairOp (k := k) (P.pattern s) 1)
  set o₂ := envRegOp (X := X') (R := R) s (ordPairOp (k := k) (P.pattern s) 1)
  set j₁ := Ji ℛ des P.pattern a s r .ref
  set j₂ := Ji ℛ' des P.pattern a s r .ref
  set e₁ := EstSample ℛ des P.pattern a s t r
  set e₂ := EstSample ℛ' des P.pattern a s t r
  calc K * (s₁ * o₁ * j₁ * e₁)
      = (K * s₁) * o₁ * j₁ * e₁ := by simp only [Matrix.mul_assoc]
    _ = (s₂ * K) * o₁ * j₁ * e₁ := by rw [h1]
    _ = s₂ * (K * o₁) * j₁ * e₁ := by simp only [Matrix.mul_assoc]
    _ = s₂ * (o₂ * K) * j₁ * e₁ := by rw [h2]
    _ = s₂ * o₂ * (K * j₁) * e₁ := by simp only [Matrix.mul_assoc]
    _ = s₂ * o₂ * (j₂ * K) * e₁ := by rw [h3]
    _ = s₂ * o₂ * j₂ * (K * e₁) := by simp only [Matrix.mul_assoc]
    _ = s₂ * o₂ * j₂ * (e₂ * K) := by rw [h4]
    _ = (s₂ * o₂ * j₂ * e₂) * K := by simp only [Matrix.mul_assoc]

private theorem cfg_op1_slot_eq_envRegOp {X : Type} [Fintype X] [DecidableEq X]
    (oL : TC.Lens X (TC.Dat k)) (hoL : oL.Lawful) (s : Fin P.L)
    {u : TC.Addr P.L} (hu : u = .slotIn s ∨ u = .slotOut s) (A : CMatrix (TC.Dat k)) :
    ∃ M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 u A =
        envRegOp (X := X) (R := R) s M := by
  let f : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k) :=
    match u with
    | .slotIn _ => (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
    | .slotOut _ => (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
    | _ => TC.Lens.empty
  refine ⟨Matrix.of fun c' c => (f.link c' c).elim 0 fun p => A p.1 p.2, ?_⟩
  ext ⟨x', r', e'⟩ ⟨x, r, e⟩
  rw [TC.Regs.op1_apply, envRegOp_apply]
  have hlink : ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).lens u).link
      (x', r', e') (x, r, e) =
      if x' = x ∧ r' = r ∧ Function.update e' s none = Function.update e s none then
        f.link (e' s) (e s)
      else none := by
    have hpi : ∀ (g : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k)),
        ((TC.Lens.pi s g).snd.snd).link (x', r', e') (x, r, e) =
        if x' = x ∧ r' = r ∧ Function.update e' s none = Function.update e s none then
          g.link (e' s) (e s) else none := fun g => by
      simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi]
      cases h1 : g.get (e' s) <;> cases h2 : g.get (e s) <;> simp only [Option.bind_none,
        Option.bind_some, reduceCtorEq, ite_self, ite_false]
      rename_i v₁ v₂
      have heq : (Function.update e' s (g.set (e' s) v₂) = e) ↔
          (Function.update e' s none = Function.update e s none ∧ g.set (e' s) v₂ = e s) := by
        constructor
        · intro h; refine ⟨?_, by have := congrFun h s; simpa using this⟩
          funext j; by_cases hj : j = s
          · subst hj; simp
          · have := congrFun h j; simpa [Function.update_of_ne hj] using this
        · rintro ⟨h1', h2'⟩; funext j; by_cases hj : j = s
          · subst hj; simp [h2']
          · have := congrFun h1' j; simpa [Function.update_of_ne hj] using this
      simp only [Prod.mk.injEq, heq]
      by_cases hx : x' = x <;> by_cases hr : r' = r <;>
        by_cases hu' : Function.update e' s none = Function.update e s none <;>
        by_cases hs : g.set (e' s) v₂ = e s <;> simp [hx, hr, hu', hs, h1, h2]
    rcases hu with rfl | rfl
    · exact hpi f
    · exact hpi f
  rw [hlink]
  by_cases h : x' = x ∧ r' = r ∧ Function.update e' s none = Function.update e s none <;>
    simp [h]

private theorem commute_op1_envRegOp_of_ne_cfg {X : Type} [Fintype X] [DecidableEq X]
    (oL : TC.Lens X (TC.Dat k)) (hoL : oL.Lawful)
    {u : TC.Addr P.L} {j : Fin P.L} (h : u ≠ .slotIn j ∧ u ≠ .slotOut j)
    (A : CMatrix (TC.Dat k)) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 u A)
      (envRegOp (X := X) (R := R) j M) := by
  cases u with
  | out =>
    rw [TC.Regs.cfg_op1_out]
    exact kron_one_mul_envRegOp (oL.op A) j M
  | ref =>
    rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp), TC.Regs.refEnv_op1_ref]
    ext ⟨x', r', e'⟩ ⟨x, r, e⟩
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, envRegOp_apply,
      Fintype.sum_prod_type]
    by_cases hx : x' = x
    · subst hx
      rw [Finset.sum_eq_single x']
      · simp only [true_and, one_mul]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single e']
          · simp only [true_and, one_mul]
            symm
            rw [Finset.sum_eq_single x']
            · simp only [true_and, one_mul]
              rw [Finset.sum_eq_single r']
              · simp only [true_and]
                rw [Finset.sum_eq_single e]
                · by_cases hu : Function.update e' j none = Function.update e j none <;> simp [hu, mul_comm]
                · intro e₁ _ he₁; simp [he₁, he₁.symm]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · intro r₁ _ hr₁; exact Finset.sum_eq_zero fun e₁ _ => by simp [hr₁.symm]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · intro x₁ _ hx₁; exact Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => by simp [hx₁.symm]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro e₁ _ he₁; simp [he₁.symm]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro r₁ _ hr₁; exact Finset.sum_eq_zero fun e₁ _ => by simp [hr₁]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro x₁ _ hx₁; exact Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => by simp [hx₁.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => ?_,
          Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun e₁ _ => ?_]
      · by_cases h1 : x' = x₁ <;> by_cases h2 : x₁ = x
        · exact absurd (h1.trans h2) hx
        · simp [h1, h2]
        · simp [h1]
        · simp [h1]
      · by_cases h1 : x' = x₁ <;> by_cases h2 : x₁ = x
        · exact absurd (h1.trans h2) hx
        · simp [h1, h2]
        · simp [h1]
        · simp [h1]
  | slotIn s =>
    have hsj : s ≠ j := fun he => h.1 (by rw [he])
    obtain ⟨N, hN⟩ := cfg_op1_slot_eq_envRegOp P rL hrL oL hoL s (Or.inl rfl) A
    rw [hN]; exact envRegOp_commute hsj N M
  | slotOut s =>
    have hsj : s ≠ j := fun he => h.2 (by rw [he])
    obtain ⟨N, hN⟩ := cfg_op1_slot_eq_envRegOp P rL hrL oL hoL s (Or.inr rfl) A
    rw [hN]; exact envRegOp_commute hsj N M

private theorem commute_op1_slotOps_cfg
    (S : TC.Sectors k D) {p : ℝ} (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (bs : BSlotData P R rL hrL S p H Y θ) (j : Fin P.L)
    {u : TC.Addr P.L} (hu : u = .ref ∨ ∃ s : Fin P.L, s ≠ j ∧ (u = .slotIn s ∨ u = .slotOut s))
    (A : CMatrix (TC.Dat k)) :
    Commute ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty rL TC.Lens.Lawful.empty hrL).op1 u A) (bs.slotOps j) := by
  rcases hu with rfl | ⟨s, hsj, hs⟩
  · cases hj : P.pattern j
    · rw [bs.hA_slot j hj]
      rw [TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp), TC.Regs.refEnv_op1_ref]
      ext ω' ω
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : ∑ ω₁, (((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ (rL.op A ⊗ₖ (1 : CMatrix (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))) ω' ω₁) *
            LC.slotOp P R (LC.boxA2 S p 0 H Y θ) 0 j ω₁ ω =
          rL.op A ω'.2.1 ω.2.1 * LC.slotOp P R (LC.boxA2 S p 0 H Y θ) 0 j (ω'.1, ω.2.1, ω'.2.2) ω := by
        rw [Finset.sum_eq_single (ω'.1, ω.2.1, ω'.2.2)]
        · simp [Matrix.kroneckerMap_apply]
        · intro ω₁ _ hne
          by_cases h1 : ω'.1 = ω₁.1
          · by_cases h2 : ω'.2.2 = ω₁.2.2
            · by_cases h3 : ω₁.2.1 = ω.2.1
              · exact absurd (by rcases ω₁ with ⟨x₁, r₁, e₁⟩; dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl) hne
              · rw [LC.slotOp_apply, if_neg (fun h => h3 h.2.1), mul_zero]
            · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h2]
          · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ ω₁, LC.slotOp P R (LC.boxA2 S p 0 H Y θ) 0 j ω' ω₁ *
            (((1 : CMatrix (Fin D × P.Mem)) ⊗ₖ (rL.op A ⊗ₖ (1 : CMatrix (TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))) ω₁ ω) =
          LC.slotOp P R (LC.boxA2 S p 0 H Y θ) 0 j ω' (ω.1, ω'.2.1, ω.2.2) * rL.op A ω'.2.1 ω.2.1 := by
        rw [Finset.sum_eq_single (ω.1, ω'.2.1, ω.2.2)]
        · simp [Matrix.kroneckerMap_apply]
        · intro ω₁ _ hne
          by_cases h1 : ω₁.1 = ω.1
          · by_cases h2 : ω₁.2.2 = ω.2.2
            · by_cases h3 : ω'.2.1 = ω₁.2.1
              · exact absurd (by rcases ω₁ with ⟨x₁, r₁, e₁⟩; dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl) hne
              · rw [LC.slotOp_apply, if_neg (fun h => h3 h.2.1), zero_mul]
            · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h2]
          · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR, mul_comm]; congr 1
      simp only [LC.slotOp_apply, and_true, true_and]

    · exact (bs.hB_comm_ref j hj A).symm
  · obtain ⟨M, hM⟩ := cfg_op1_slot_eq_envRegOp (X := Fin D × P.Mem) P rL hrL
      TC.Lens.empty TC.Lens.Lawful.empty s hs A
    rw [hM]; exact (bs.slotOps_comm_env P j s hsj M).symm

private theorem commute_FtCfg_envRegOp {X : Type} [Fintype X] [DecidableEq X]
    (oL : TC.Lens X (TC.Dat k)) (hoL : oL.Lawful)
    (a : ℝ) (t j : Fin P.L) (hjt : t < j) (r : SampleSeq P.L des)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) :
    Commute (FtCfg oL rL hoL hrL des P.pattern a t r) (envRegOp (X := X) (R := R) j M) := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  have hco : ∀ {u : TC.Addr P.L}, u ≠ .slotIn j → u ≠ .slotOut j → ∀ A,
      Commute (ℛ.op1 u A) (envRegOp (X := X) (R := R) j M) := fun hu1 hu2 A =>
    commute_op1_envRegOp_of_ne_cfg P rL hrL oL hoL ⟨hu1, hu2⟩ A M
  have hcb : ∀ {u v : TC.Addr P.L}, u ≠ .slotIn j → u ≠ .slotOut j →
      v ≠ .slotIn j → v ≠ .slotOut j → u ≠ v →
      Commute (ℛ.bellAt u v) (envRegOp (X := X) (R := R) j M) := fun hu1 hu2 hv1 hv2 huv => by
    rw [ℛ.bellAt_eq_sum_pauli huv]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun N _ => ?_) _
    exact (hco hu1 hu2 _).mul_left (hco hv1 hv2 _)
  unfold FtCfg
  refine Commute.sum_left _ _ _ fun s hs => Commute.smul_left ?_ _
  have hst : s < t := (Finset.mem_filter.1 hs).2.2.1
  have hsj : s ≠ j := ne_of_lt (lt_trans hst hjt)
  have htj : t ≠ j := ne_of_lt hjt
  have h1 : Commute (slotSignOpCfg s) (envRegOp (X := X) (R := R) j M) :=
    envRegOp_commute hsj _ M
  have h2 : Commute (envRegOp s (ordPairOp (P.pattern s) 1)) (envRegOp (X := X) (R := R) j M) :=
    envRegOp_commute hsj _ M
  have h3 : Commute (Ji ℛ des P.pattern a s r .ref) (envRegOp (X := X) (R := R) j M) := by
    rw [Ji, sampleJ_eq ℛ (by simp)]
    refine Commute.smul_left ?_ _
    have hcC := hco (u := .slotIn s) (by simpa [TC.Addr.slotIn.injEq] using hsj) (by simp) (Cu des P.pattern a s r)
    have hcB := hcb (u := .ref) (v := .slotIn s) (by simp) (by simp) (by simpa [TC.Addr.slotIn.injEq] using hsj) (by simp) (by simp)
    have hcO : Commute (ℛ.op2 .ref (.slotIn s) 1) (envRegOp (X := X) (R := R) j M) := by
      rw [ℛ.op2_one (by simp)]
      exact (hco (u := .ref) (by simp) (by simp) 1).mul_left
        (hco (u := .slotIn s) (by simpa [TC.Addr.slotIn.injEq] using hsj) (by simp) 1)
    exact (hcC.mul_left (hcB.sub_left (hcO.smul_left _))).mul_left hcC
  have h4 : Commute (EstSample ℛ des P.pattern a s t r) (envRegOp (X := X) (R := R) j M) := by
    rw [EstSample, sampleE_eq_pauli_sum ℛ (by simpa [TC.Addr.slotOut.injEq] using ne_of_lt hst)]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun N _ => ?_) _
    have hc1 := hco (u := .slotOut s) (by simp) (by simpa [TC.Addr.slotOut.injEq] using hsj) (Ds des P.pattern a s r (LC.pauli N))
    exact hc1.mul_left (hco (u := .slotOut t) (by simp) (by simpa [TC.Addr.slotOut.injEq] using htj) (LC.pauli N)ᵀ)
  exact ((h1.mul_left h2).mul_left h3).mul_left h4

private theorem commute_FtCfg_slotOps
    (S : TC.Sectors k D) {p : ℝ} (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (bs : BSlotData P R rL hrL S p H Y θ)
    (a : ℝ) (t j : Fin P.L) (hjt : t < j) (r : SampleSeq P.L des) :
    Commute (FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r) (bs.slotOps j) := by
  let ℛ := TC.Regs.cfg (X := Fin D × P.Mem) (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    TC.Lens.empty rL TC.Lens.Lawful.empty hrL
  have hcb : ∀ {u v : TC.Addr P.L},
      (u = .ref ∨ ∃ s, s ≠ j ∧ (u = .slotIn s ∨ u = .slotOut s)) →
      (v = .ref ∨ ∃ s, s ≠ j ∧ (v = .slotIn s ∨ v = .slotOut s)) →
      u ≠ v → Commute (ℛ.bellAt u v) (bs.slotOps j) := fun hu hv huv => by
    rw [ℛ.bellAt_eq_sum_pauli huv]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun N _ => ?_) _
    exact (commute_op1_slotOps_cfg P rL hrL S H Y θ bs j hu _).mul_left
      (commute_op1_slotOps_cfg P rL hrL S H Y θ bs j hv _)
  unfold FtCfg
  refine Commute.sum_left _ _ _ fun s hs => Commute.smul_left ?_ _
  have hst : s < t := (Finset.mem_filter.1 hs).2.2.1
  have hsj : s ≠ j := ne_of_lt (lt_trans hst hjt)
  have h1 : Commute (slotSignOpCfg s) (bs.slotOps j) :=
    (bs.slotOps_comm_env P j s hsj _).symm
  have h2 : Commute (envRegOp s (ordPairOp (P.pattern s) 1)) (bs.slotOps j) :=
    (bs.slotOps_comm_env P j s hsj _).symm
  have h3 : Commute (Ji ℛ des P.pattern a s r .ref) (bs.slotOps j) := by
    rw [Ji, sampleJ_eq ℛ (by simp)]
    refine Commute.smul_left ?_ _
    have hcC := commute_op1_slotOps_cfg P rL hrL S H Y θ bs j (Or.inr ⟨s, hsj, Or.inl rfl⟩)
      (Cu des P.pattern a s r)
    have hcB := hcb (Or.inl rfl) (Or.inr ⟨s, hsj, Or.inl rfl⟩) (by simp)
    have hcO : Commute (ℛ.op2 .ref (.slotIn s) 1) (bs.slotOps j) := by
      rw [ℛ.op2_one (by simp)]
      exact (commute_op1_slotOps_cfg P rL hrL S H Y θ bs j (Or.inl rfl) 1).mul_left
        (commute_op1_slotOps_cfg P rL hrL S H Y θ bs j (Or.inr ⟨s, hsj, Or.inl rfl⟩) 1)
    exact (hcC.mul_left (hcB.sub_left (hcO.smul_left _))).mul_left hcC
  have h4 : Commute (EstSample ℛ des P.pattern a s t r) (bs.slotOps j) := by
    rw [EstSample, sampleE]
    have hcR := commute_op1_slotOps_cfg P rL hrL S H Y θ bs j (Or.inr ⟨s, hsj, Or.inr rfl⟩)
      (normWeight (Cv des P.pattern a s r))
    have hcB := hcb (Or.inr ⟨s, hsj, Or.inr rfl⟩) (Or.inr ⟨t, ne_of_lt hjt, Or.inr rfl⟩)
      (by simpa [TC.Addr.slotOut.injEq] using ne_of_lt hst)
    exact (hcR.mul_left hcB).mul_left hcR
  exact ((h1.mul_left h2).mul_left h3).mul_left h4

private theorem genRecHistory_update_of_lt
    (S : TC.Sectors k D) {p : ℝ} (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (bs : BSlotData P R rL hrL S p H Y θ) (ψ : In × R → ℂ)
    (r : SampleSeq P.L des) (i : Fin P.L) (x : SampleRec des) :
    genRecHistory P bs des ψ (Function.update r i x) (i : ℕ) =
      genRecHistory P bs des ψ r (i : ℕ) :=
  genDevHistory_congr P (sampleDevice P.L des) bs ψ fun j hj =>
    Function.update_of_ne (show j ≠ i from fun h => by rw [h] at hj; exact Nat.lt_irrefl _ hj) x r

private theorem genRecHistory_succ_update
    (S : TC.Sectors k D) {p : ℝ} (H Y : LC.PIdx k) (θ : LC.Theta2 k)
    (bs : BSlotData P R rL hrL S p H Y θ) (ψ : In × R → ℂ)
    (r : SampleSeq P.L des) {s : ℕ} (hsL : s < P.L) (x : SampleRec des) :
    genRecHistory P bs des ψ (Function.update r ⟨s, hsL⟩ x) (s + 1) =
      LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) ⟨s, hsL⟩ *ᵥ
        (envRegOp (X := Fin D × P.Mem) (R := R) ⟨s, hsL⟩ (regKraus des x) *ᵥ
          (bs.slotOps ⟨s, hsL⟩ *ᵥ genRecHistory P bs des ψ r s)) := by
  rw [genRecHistory, genDevHistory, LC.historyWith_succ P _ ψ hsL, genDevSlot,
    Function.update_self]
  have hhd := genRecHistory_update_of_lt P rL hrL des S H Y θ bs ψ r ⟨s, hsL⟩ x
  have hk : (sampleDevice P.L des).kraus ⟨s, hsL⟩ (Function.update r ⟨s, hsL⟩ x) x =
      regKraus des x := rfl
  rw [hk]
  dsimp only [genRecHistory, genDevHistory] at hhd
  rw [hhd]; congr 1
  exact (Matrix.mulVec_mulVec _ _ _).symm

private theorem envStep_sum_normSq
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (bs : BSlotData P R rL hrL S p H Y θ)
    (M : CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k))) (i : Fin P.L)
    (hM_mid : M * LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i =
      LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i * M)
    (hM_env : ∀ N : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute M (envRegOp (X := Fin D × P.Mem) (R := R) i N))
    (hM_slot : Commute M (bs.slotOps i))
    (v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hv_blank : ∀ ω, ω.2.2 i ≠ none → v ω = 0) :
    ∑ x : SampleRec des,
      ∑ ω, ‖(M *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
        (envRegOp (X := Fin D × P.Mem) (R := R) i (regKraus des x) *ᵥ
          (bs.slotOps i *ᵥ v)))) ω‖ ^ 2 =
    ∑ ω, ‖(M *ᵥ v) ω‖ ^ 2 := by
  have hterm : ∀ x : SampleRec des,
      ∑ ω, ‖(M *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
        (envRegOp (X := Fin D × P.Mem) (R := R) i (regKraus des x) *ᵥ
          (bs.slotOps i *ᵥ v)))) ω‖ ^ 2 =
      ((regKraus des x)ᴴ * regKraus des x *
        regState (X := Fin D × P.Mem) (R := R) i (bs.slotOps i *ᵥ (M *ᵥ v))).trace.re := fun x => by
    have hmove : M *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
        (envRegOp i (regKraus des x) *ᵥ (bs.slotOps i *ᵥ v))) =
        LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
          (envRegOp i (regKraus des x) *ᵥ (bs.slotOps i *ᵥ (M *ᵥ v))) := by
      simp only [Matrix.mulVec_mulVec]; congr 1
      calc M * (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i * (envRegOp i (regKraus des x) * bs.slotOps i))
          = (M * LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i) * (envRegOp i (regKraus des x) * bs.slotOps i) := by
            simp only [Matrix.mul_assoc]
        _ = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i * ((M * envRegOp i (regKraus des x)) * bs.slotOps i) := by
            rw [hM_mid]; simp only [Matrix.mul_assoc]
        _ = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i * (envRegOp i (regKraus des x) * (M * bs.slotOps i)) := by
            rw [(hM_env (regKraus des x)).eq]; simp only [Matrix.mul_assoc]
        _ = LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i * (envRegOp i (regKraus des x) * (bs.slotOps i * M)) := by
            rw [hM_slot.eq]
    rw [hmove, norm_midOp_mulVec, norm_envRegOp_mulVec]
  simp_rw [hterm]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, regKraus_complete,
    Matrix.one_mul, trace_regState, Complex.ofReal_re]
  refine bs.slotOps_blank_mulVec P hp i fun ω hω => ?_
  let Pn : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    Matrix.diagonal fun c => if c = none then 1 else 0
  have hpn : envRegOp (X := Fin D × P.Mem) (R := R) i Pn *ᵥ v = v := by
    funext ω'; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω']
    · simp only [envRegOp_apply, true_and, Pn, Matrix.diagonal_apply_eq]
      by_cases hn : ω'.2.2 i = none
      · simp [hn]
      · simp [hn, hv_blank ω' hn]
    · intro ω'' _ hne; rw [envRegOp_apply]; split_ifs with heq
      · have hns : ω'.2.2 i ≠ ω''.2.2 i := fun hs => hne <| by
          rcases ω' with ⟨a1, b1, c1⟩; rcases ω'' with ⟨a2, b2, c2⟩
          dsimp only at heq hs; obtain ⟨rfl, rfl, hf⟩ := heq
          congr 2; funext j; by_cases hj : j = i
          · subst hj; exact hs.symm
          · have := congrFun hf j; simp [hj] at this; exact this.symm
        simp [Pn, Matrix.diagonal_apply_ne _ hns]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfix : (envRegOp i Pn *ᵥ (M *ᵥ v)) ω = (M *ᵥ v) ω :=
    congrFun (show envRegOp i Pn *ᵥ (M *ᵥ v) = M *ᵥ v by
      rw [Matrix.mulVec_mulVec, (hM_env Pn).symm.eq, ← Matrix.mulVec_mulVec, hpn]) ω
  have h0 : (envRegOp (X := Fin D × P.Mem) (R := R) i Pn *ᵥ (M *ᵥ v)) ω = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun ω'' _ => ?_
    rw [envRegOp_apply]; split_ifs with heq
    · by_cases hs : ω.2.2 i = ω''.2.2 i
      · simp [Pn, Matrix.diagonal_apply, ← hs, hω]
      · simp [Pn, Matrix.diagonal_apply_ne _ hs]
    · simp
  rw [h0] at hfix; exact hfix.symm

set_option maxHeartbeats 800000 in
private theorem sum_normSq_FtCfg_collapse
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (bs : BSlotData P R rL hrL S p H Y θ)
    (ψ : In × R → ℂ) (a : ℝ) (t : Fin P.L) (r₀ : SampleSeq P.L des)
    (s : ℕ) (hs_lo : (t : ℕ) + 1 ≤ s) (hs_hi : s ≤ P.L) :
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        (∀ j : Fin P.L, (j : ℕ) < (t : ℕ) + 1 → r j = r₀ j) ∧
        (∀ j : Fin P.L, s ≤ (j : ℕ) → r j = r₀ j)),
      ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
        (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
          genRecHistory P bs des ψ r s)) ω‖ ^ 2 =
    ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
      (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
        genRecHistory P bs des ψ r₀ ((t : ℕ) + 1))) ω‖ ^ 2 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases eq_or_lt_of_le hs_lo with heq | hlt
    · have hfilt : Finset.univ.filter (fun r : SampleSeq P.L des =>
          (∀ j : Fin P.L, (j : ℕ) < (t : ℕ) + 1 → r j = r₀ j) ∧
          (∀ j : Fin P.L, (t : ℕ) + 1 ≤ (j : ℕ) → r j = r₀ j)) = {r₀} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; funext j
          by_cases hj : (j : ℕ) < (t : ℕ) + 1
          · exact h1 j hj
          · exact h2 j (Nat.le_of_not_lt hj)
        · rintro rfl; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      rw [← heq, hfilt, Finset.sum_singleton]
    · have hsL : s < P.L := by omega
      let i : Fin P.L := ⟨s, hsL⟩
      have hti : t < i := Fin.mk_lt_mk.2 (by omega)
      have hstep : ∀ r : SampleSeq P.L des,
          ∑ x : SampleRec des,
            ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
                genRecHistory P bs des ψ (Function.update r i x) (s + 1))) ω‖ ^ 2 =
          ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
            (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
              genRecHistory P bs des ψ r s)) ω‖ ^ 2 := by
        intro r
        have hF_mid := FtCfg_lift_mul P rL hrL des TC.Lens.empty TC.Lens.empty
          TC.Lens.Lawful.empty TC.Lens.Lawful.empty (P.mid i) a t r₀
        have hF_env := fun x : SampleRec des => commute_FtCfg_envRegOp P rL hrL des
          (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k))
          TC.Lens.Lawful.empty a t i hti r₀ (regKraus des x)
        have hF_slot := commute_FtCfg_slotOps P rL hrL des S H Y θ bs a t i hti r₀
        have ho_mid := envRegOp_commute_midOp P R t i (ordPairOp (k := k) (P.pattern t) 1)
        have ho_env := fun x : SampleRec des => envRegOp_commute (X := Fin D × P.Mem) (R := R)
          (ne_of_lt hti) (ordPairOp (P.pattern t) 1) (regKraus des x)
        have ho_slot := (bs.slotOps_comm_env P i t (ne_of_lt hti) (ordPairOp (P.pattern t) 1)).symm
        have hmid_norm : ∀ v, ∑ ω, ‖(LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ v) ω‖ ^ 2 =
            ∑ ω, ‖v ω‖ ^ 2 := norm_midOp_mulVec P i
        have hterm : ∀ x : SampleRec des,
            ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
                genRecHistory P bs des ψ (Function.update r i x) (s + 1))) ω‖ ^ 2 =
            ∑ ω, ‖((FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *
              envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1)) *ᵥ
              (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                (envRegOp (X := Fin D × P.Mem) (R := R) i (regKraus des x) *ᵥ
                  (bs.slotOps i *ᵥ genRecHistory P bs des ψ r s)))) ω‖ ^ 2 := fun x => by
          rw [genRecHistory_succ_update P rL hrL des S H Y θ bs ψ r hsL x, Matrix.mulVec_mulVec]
        simp_rw [hterm]
        have hres := envStep_sum_normSq P rL hrL des S hp H Y θ bs
          (FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *
            envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1)) i
          (by rw [Matrix.mul_assoc, ho_mid.eq, ← Matrix.mul_assoc, LC.midOp, ← hF_mid, Matrix.mul_assoc])
          (fun N => (commute_FtCfg_envRegOp P rL hrL des TC.Lens.empty TC.Lens.Lawful.empty a t i hti r₀ N).mul_left
            (envRegOp_commute (ne_of_lt hti) (ordPairOp (P.pattern t) 1) N))
          (hF_slot.mul_left ho_slot)
          (genRecHistory P bs des ψ r s)
          (genDevHistory_blank_aux P (sampleDevice P.L des) bs ψ r s i le_rfl)
        simpa only [Matrix.mulVec_mulVec] using hres
      rw [← ih (by omega) (by omega)]
      symm
      calc ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              (∀ j : Fin P.L, (j : ℕ) < (t : ℕ) + 1 → r j = r₀ j) ∧
              (∀ j : Fin P.L, s ≤ (j : ℕ) → r j = r₀ j)),
            ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
              (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
                genRecHistory P bs des ψ r s)) ω‖ ^ 2
          = ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
              (∀ j : Fin P.L, (j : ℕ) < (t : ℕ) + 1 → r j = r₀ j) ∧
              (∀ j : Fin P.L, s ≤ (j : ℕ) → r j = r₀ j)),
            ∑ x : SampleRec des,
              ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
                (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
                  genRecHistory P bs des ψ (Function.update r i x) (s + 1))) ω‖ ^ 2 :=
            Finset.sum_congr rfl fun r _ => (hstep r).symm
        _ = _ := by
            rw [← Finset.sum_product']
            refine Finset.sum_nbij'
              (fun p => Function.update p.1 i p.2)
              (fun r => (Function.update r i (r₀ i), r i))
              (fun p hp => by
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
                refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
                · intro j hj; dsimp only
                  rw [Function.update_of_ne (fun h => by subst h; dsimp [i] at hj; omega)]
                  exact h1 j hj
                · intro j hj; dsimp only
                  rw [Function.update_of_ne (fun h => by subst h; dsimp [i] at hj; omega)]
                  exact h2 j (by omega))
              (fun r hr => by
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hr).2
                refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩,
                  Finset.mem_univ _⟩
                · intro j hj; dsimp only
                  rw [Function.update_of_ne (fun h => by subst h; dsimp [i] at hj; omega)]
                  exact h1 j hj
                · intro j hj; dsimp only
                  by_cases hji : j = i
                  · subst hji; simp
                  · rw [Function.update_of_ne hji]
                    exact h2 j (by have : (j : ℕ) ≠ s := fun h => hji (Fin.ext h); omega))
              (fun p hp => by
                have hri : p.1 i = r₀ i := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2.2 i le_rfl
                dsimp only
                apply Prod.ext
                · funext j; by_cases hj : j = i
                  · subst hj; simp [hri]
                  · simp [Function.update_of_ne hj]
                · simp)
              (fun r _ => by simp)
              (fun _ _ => rfl)

/-- Exact factor-`2` relation between the prefix vector `ξ(t)` (restricted by `o_t` right after
slot `t`) and the final vector `genRecFinal` (with `r t = none`, summed over `r_{>t}`). -/
theorem normSq_FtSample_prefix_eq
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (bs : BSlotData P R rL hrL S p H Y θ)
    (ψ : In × R → ℂ) (a : ℝ) (t : Fin P.L) (r₀ : SampleSeq P.L des)
    (hr₀ : ∀ j : Fin P.L, t ≤ j → r₀ j = none) :
    let ξ := envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
      (bs.slotOps t *ᵥ genRecHistory P bs des ψ r₀ t)
    ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ ξ) ω‖ ^ 2 =
      2 * ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          (∀ j : Fin P.L, j < t → r j = r₀ j) ∧ r t = none),
        ∑ ω, ‖(FtSample P R oL rL hoL hrL des a t r *ᵥ
          (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 := by
  intro ξ
  have hr₀_t : r₀ t = none := hr₀ t le_rfl
  have hfilt : Finset.univ.filter (fun r : SampleSeq P.L des =>
      (∀ j : Fin P.L, j < t → r j = r₀ j) ∧ r t = none) =
    Finset.univ.filter (fun r : SampleSeq P.L des =>
      (∀ j : Fin P.L, (j : ℕ) < (t : ℕ) + 1 → r j = r₀ j) ∧
      (∀ j : Fin P.L, P.L ≤ (j : ℕ) → r j = r₀ j)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, fun j hj => absurd j.isLt (not_lt.2 hj)⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
      · exact h1 j h
      · have : j = t := Fin.ext h; subst this; rw [h2, hr₀_t]
    · rintro ⟨h1, _⟩
      exact ⟨fun j hj => h1 j (Nat.lt_succ_of_lt hj), by rw [h1 t (Nat.lt_succ_self _), hr₀_t]⟩
  have hterm : ∀ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        (∀ j : Fin P.L, j < t → r j = r₀ j) ∧ r t = none),
      ∑ ω, ‖(FtSample P R oL rL hoL hrL des a t r *ᵥ
          (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 =
      ∑ ω, ‖(FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
          (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
            genRecHistory P bs des ψ r P.L)) ω‖ ^ 2 := by
    intro r hr
    have hdep : FtCfg oL rL hoL hrL des P.pattern a t r = FtCfg oL rL hoL hrL des P.pattern a t r₀ :=
      FtCfg_dependsBefore oL rL hoL hrL des P.pattern a t r r₀ (Finset.mem_filter.1 hr).2.1
    rw [FtSample, hdep, genRecFinal, genDevFinal, LC.finalWith,
      show LC.historyWith P (genDevSlot P (sampleDevice P.L des) bs r) ψ P.L =
        genRecHistory P bs des ψ r P.L from rfl]
    have hpost_F := FtCfg_lift_mul P rL hrL des TC.Lens.empty oL TC.Lens.Lawful.empty hoL P.post a t r₀
    have hpost_o := (kron_one_mul_envRegOp (R := R) P.post t (ordPairOp (k := k) (P.pattern t) 1)).symm
    have hmove : FtCfg oL rL hoL hrL des P.pattern a t r₀ *ᵥ
        (ordSideOp P R k t *ᵥ (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          genRecHistory P bs des ψ r P.L)) =
        LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        (FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
          (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
            genRecHistory P bs des ψ r P.L)) := by
      simp only [Matrix.mulVec_mulVec]
      congr 1
      rw [ordSideOp, LC.postOp, hpost_o, ← Matrix.mul_assoc, ← hpost_F, Matrix.mul_assoc]
    rw [show FtCfg oL rL hoL hrL des P.pattern a t r₀ *ᵥ
          (ordSideOp P R k t *ᵥ (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
            genRecHistory P bs des ψ r P.L)) =
        LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
          (FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
            (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
              genRecHistory P bs des ψ r P.L)) from hmove, norm_postOp_mulVec]
  rw [Finset.sum_congr rfl hterm, hfilt,
    sum_normSq_FtCfg_collapse P rL hrL des S hp H Y θ bs ψ a t r₀ P.L (by omega) le_rfl]
  have hstep : genRecHistory P bs des ψ r₀ ((t : ℕ) + 1) =
      LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
        (envRegOp (X := Fin D × P.Mem) (R := R) t (regKraus des none) *ᵥ
          (bs.slotOps t *ᵥ genRecHistory P bs des ψ r₀ t)) := by
    rw [genRecHistory, genDevHistory, LC.historyWith_succ P _ ψ t.isLt, genDevSlot,
      ← Matrix.mulVec_mulVec]
    have ht_eq : (⟨(t : ℕ), t.isLt⟩ : Fin P.L) = t := Fin.eta t t.isLt
    simp only [ht_eq, sampleDevice, hr₀_t, genRecHistory, genDevHistory]
  rw [hstep]
  have hF_mid := FtCfg_lift_mul P rL hrL des TC.Lens.empty TC.Lens.empty
    TC.Lens.Lawful.empty TC.Lens.Lawful.empty (P.mid t) a t r₀
  have ho_mid := envRegOp_commute_midOp P R (LA := LC.Lab2 k) (LB := LC.Lab2 k) t t
    (ordPairOp (P.pattern t) 1)
  have hmove : FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ
      (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
        (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
          (envRegOp t (regKraus des none) *ᵥ (bs.slotOps t *ᵥ genRecHistory P bs des ψ r₀ t)))) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *ᵥ
          (FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *ᵥ ξ)) := by
    simp only [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec]
    have hmat : FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *
          envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *
          LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *
          envRegOp t (regKraus des none) * bs.slotOps t =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *
            FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *
            envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *
            bs.slotOps t) := by
      set F₀ := FtCfg (X := Fin D × P.Mem) TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀
      set M₀ := LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t
      set O₀ := envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1)
      set K₀ := envRegOp (X := Fin D × P.Mem) (R := R) t (regKraus des none)
      have hOK : O₀ * K₀ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • O₀ := by
        dsimp only [O₀, K₀]
        rw [← envRegOp_mul, ordPairOp_mul_regKraus_none, envRegOp_smul]
      have hFM : F₀ * M₀ = M₀ * F₀ := hF_mid.symm
      calc F₀ * O₀ * M₀ * K₀ * bs.slotOps t
          = F₀ * (O₀ * M₀) * K₀ * bs.slotOps t := by simp only [Matrix.mul_assoc]
        _ = F₀ * (M₀ * O₀) * K₀ * bs.slotOps t := by rw [ho_mid.eq]
        _ = (F₀ * M₀) * (O₀ * K₀) * bs.slotOps t := by simp only [Matrix.mul_assoc]
        _ = M₀ * F₀ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • O₀) * bs.slotOps t := by
            rw [hFM, hOK]
        _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (M₀ * F₀ * O₀ * bs.slotOps t) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [show FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *
          (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *
            (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *
              (envRegOp t (regKraus des none) * bs.slotOps t))) =
        FtCfg TC.Lens.empty rL TC.Lens.Lawful.empty hrL des P.pattern a t r₀ *
          envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *
          LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) t *
          envRegOp t (regKraus des none) * bs.slotOps t by simp only [Matrix.mul_assoc],
      hmat]
    simp only [Matrix.smul_mulVec, Matrix.smul_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, ξ]
  rw [hmove]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    ← Finset.mul_sum, norm_midOp_mulVec]
  ring

private theorem ordPairOp_mul_slotIn_slotOut
    (b : Bool) (i : Fin P.L) (A B : CMatrix (TC.Dat k)) :
    envRegOp (X := Fin D × P.Mem) (R := R) i (ordPairOp b 1) *
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        TC.Lens.empty rL TC.Lens.Lawful.empty hrL).op1 (.slotIn i) A *
      (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        TC.Lens.empty rL TC.Lens.Lawful.empty hrL).op1 (.slotOut i) B =
    envRegOp (X := Fin D × P.Mem) (R := R) i (ordPairOp b (A ⊗ₖ B)) := by
  let fIn := (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
  let fOut := (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
  have h1 : (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty rL TC.Lens.Lawful.empty hrL).op1 (.slotIn i) A =
      envRegOp (X := Fin D × P.Mem) (R := R) i
        (Matrix.of fun c' c => (fIn.link c' c).elim 0 fun p => A p.1 p.2) := by
    ext ⟨x', r', e'⟩ ⟨x, r, e⟩
    rw [TC.Regs.op1_apply, envRegOp_apply]
    have hlink : ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        TC.Lens.empty rL TC.Lens.Lawful.empty hrL).lens (.slotIn i)).link (x', r', e') (x, r, e) =
        if x' = x ∧ r' = r ∧ Function.update e' i none = Function.update e i none then
          fIn.link (e' i) (e i) else none := by
      change (TC.Lens.pi i fIn).snd.snd.link (x', r', e') (x, r, e) = _
      simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi]
      cases h1' : fIn.get (e' i) <;> cases h2' : fIn.get (e i) <;> simp only [Option.bind_none,
        Option.bind_some, reduceCtorEq, ite_self, ite_false]
      rename_i v₁ v₂
      have heq : (Function.update e' i (fIn.set (e' i) v₂) = e) ↔
          (Function.update e' i none = Function.update e i none ∧ fIn.set (e' i) v₂ = e i) := by
        constructor
        · intro h; refine ⟨?_, by have := congrFun h i; simpa using this⟩
          funext j; by_cases hj : j = i
          · subst hj; simp
          · have := congrFun h j; simpa [Function.update_of_ne hj] using this
        · rintro ⟨h1'', h2''⟩; funext j; by_cases hj : j = i
          · subst hj; simp [h2'']
          · have := congrFun h1'' j; simpa [Function.update_of_ne hj] using this
      simp only [Prod.mk.injEq, heq]
      by_cases hx : x' = x <;> by_cases hr : r' = r <;>
        by_cases hu' : Function.update e' i none = Function.update e i none <;>
        by_cases hs : fIn.set (e' i) v₂ = e i <;>
        simp [hx, hr, h1', h2', heq, hu', hs, fIn] at *
      all_goals try exact absurd ⟨hu', hs⟩ (by tauto)
    rw [hlink]; by_cases h : x' = x ∧ r' = r ∧ Function.update e' i none = Function.update e i none <;> simp [h]
  have h2 : (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      TC.Lens.empty rL TC.Lens.Lawful.empty hrL).op1 (.slotOut i) B =
      envRegOp (X := Fin D × P.Mem) (R := R) i
        (Matrix.of fun c' c => (fOut.link c' c).elim 0 fun p => B p.1 p.2) := by
    ext ⟨x', r', e'⟩ ⟨x, r, e⟩
    rw [TC.Regs.op1_apply, envRegOp_apply]
    have hlink : ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        TC.Lens.empty rL TC.Lens.Lawful.empty hrL).lens (.slotOut i)).link (x', r', e') (x, r, e) =
        if x' = x ∧ r' = r ∧ Function.update e' i none = Function.update e i none then
          fOut.link (e' i) (e i) else none := by
      change (TC.Lens.pi i fOut).snd.snd.link (x', r', e') (x, r, e) = _
      simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi]
      cases h1' : fOut.get (e' i) <;> cases h2' : fOut.get (e i) <;> simp only [Option.bind_none,
        Option.bind_some, reduceCtorEq, ite_self, ite_false]
      rename_i v₁ v₂
      have heq : (Function.update e' i (fOut.set (e' i) v₂) = e) ↔
          (Function.update e' i none = Function.update e i none ∧ fOut.set (e' i) v₂ = e i) := by
        constructor
        · intro h; refine ⟨?_, by have := congrFun h i; simpa using this⟩
          funext j; by_cases hj : j = i
          · subst hj; simp
          · have := congrFun h j; simpa [Function.update_of_ne hj] using this
        · rintro ⟨h1'', h2''⟩; funext j; by_cases hj : j = i
          · subst hj; simp [h2'']
          · have := congrFun h1'' j; simpa [Function.update_of_ne hj] using this
      simp only [Prod.mk.injEq, heq]
      by_cases hx : x' = x <;> by_cases hr : r' = r <;>
        by_cases hu' : Function.update e' i none = Function.update e i none <;>
        by_cases hs : fOut.set (e' i) v₂ = e i <;>
        simp [hx, hr, h1', h2', heq, hu', hs, fOut] at *
      all_goals try exact absurd ⟨hu', hs⟩ (by tauto)
    rw [hlink]; by_cases h : x' = x ∧ r' = r ∧ Function.update e' i none = Function.update e i none <;> simp [h]
  rw [h1, h2, ← envRegOp_mul, ← envRegOp_mul]
  congr 1; ext c' c
  have hordPart_iff : ∀ {d : Option (LC.Lab2 k ⊕ LC.Lab2 k)} {s f u v},
      ordPart d = some (s, f, u, v) ↔ d = some (sideLab s (.ord f u v)) := by
    intro d s f u v; constructor
    · intro h
      cases d with
      | none => simp [ordPart] at h
      | some l =>
        cases l with
        | inl a => cases a <;> simp [ordPart, sideLab] at h ⊢; rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
        | inr a => cases a <;> simp [ordPart, sideLab] at h ⊢; rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
    · rintro rfl; exact ordPart_sideLab s f u v
  have hfIn_eq : ∀ (s : Bool) (f : Fin 2) (u v : TC.Dat k) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      (fIn.link (some (sideLab s (.ord f u v))) d).elim 0 (fun p => A p.1 p.2) =
        ∑ u' : TC.Dat k, if d = some (sideLab s (.ord f u' v)) then A u u' else 0 := by
    intro s f u v d
    cases d with
    | none =>
      cases s <;> simp [TC.Lens.link, fIn, sideLab, TC.Lens.option, TC.HasData.inField,
        TC.Lens.sum, LC.Lab2.uField]
    | some l =>
      cases l with
      | inl a =>
        cases a with
        | ord f' u' v' =>
          cases s
          · by_cases hfv : f' = f ∧ v' = v
            · rcases hfv with ⟨rfl, rfl⟩
              rw [Finset.sum_eq_single u']
              · simp [TC.Lens.link, fIn, sideLab, TC.Lens.option, TC.HasData.inField,
                  TC.Lens.sum, LC.Lab2.uField]
              · intro u'' _ hne; simp [sideLab, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero fun u'' _ => if_neg (by
                intro h; simp only [sideLab, Option.some.injEq, Sum.inl.injEq,
                  LC.Lab2.ord.injEq] at h
                exact hfv ⟨h.1, h.2.2⟩)]
              have : ¬(f = f' ∧ v = v') := fun ⟨h1', h2'⟩ => hfv ⟨h1'.symm, h2'.symm⟩
              simp [TC.Lens.link, fIn, sideLab, TC.Lens.option, TC.HasData.inField,
                TC.Lens.sum, LC.Lab2.uField, this]
          · simp [TC.Lens.link, fIn, sideLab, TC.Lens.option, TC.HasData.inField,
              TC.Lens.sum, LC.Lab2.uField]
        | mark => cases s <;> simp [TC.Lens.link, fIn, sideLab, TC.Lens.option,
            TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField]
        | bot => cases s <;> simp [TC.Lens.link, fIn, sideLab, TC.Lens.option,
            TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField]
        | unused => cases s <;> simp [TC.Lens.link, fIn, sideLab, TC.Lens.option,
            TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField]
      | inr a =>
        cases a with
        | ord f' u' v' =>
          cases s
          · simp [TC.Lens.link, fIn, sideLab, TC.Lens.option, TC.HasData.inField,
              TC.Lens.sum, LC.Lab2.uField]
          · by_cases hfv : f' = f ∧ v' = v
            · rcases hfv with ⟨rfl, rfl⟩
              rw [Finset.sum_eq_single u']
              · simp [TC.Lens.link, fIn, sideLab, TC.Lens.option, TC.HasData.inField,
                  TC.Lens.sum, LC.Lab2.uField]
              · intro u'' _ hne; simp [sideLab, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero fun u'' _ => if_neg (by
                intro h; simp only [sideLab, Option.some.injEq, Sum.inr.injEq,
                  LC.Lab2.ord.injEq] at h
                exact hfv ⟨h.1, h.2.2⟩)]
              have : ¬(f = f' ∧ v = v') := fun ⟨h1', h2'⟩ => hfv ⟨h1'.symm, h2'.symm⟩
              simp [TC.Lens.link, fIn, sideLab, TC.Lens.option, TC.HasData.inField,
                TC.Lens.sum, LC.Lab2.uField, this]
        | mark => cases s <;> simp [TC.Lens.link, fIn, sideLab, TC.Lens.option,
            TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField]
        | bot => cases s <;> simp [TC.Lens.link, fIn, sideLab, TC.Lens.option,
            TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField]
        | unused => cases s <;> simp [TC.Lens.link, fIn, sideLab, TC.Lens.option,
            TC.HasData.inField, TC.Lens.sum, LC.Lab2.uField]
  have hfOut_eq : ∀ (s : Bool) (f : Fin 2) (u v : TC.Dat k) (d : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      (fOut.link (some (sideLab s (.ord f u v))) d).elim 0 (fun p => B p.1 p.2) =
        ∑ v' : TC.Dat k, if d = some (sideLab s (.ord f u v')) then B v v' else 0 := by
    intro s f u v d
    cases d with
    | none =>
      cases s <;> simp [TC.Lens.link, fOut, sideLab, TC.Lens.option, TC.HasData.outField,
        TC.Lens.sum, LC.Lab2.vField]
    | some l =>
      cases l with
      | inl a =>
        cases a with
        | ord f' u' v' =>
          cases s
          · by_cases hfu : f' = f ∧ u' = u
            · rcases hfu with ⟨rfl, rfl⟩
              rw [Finset.sum_eq_single v']
              · simp [TC.Lens.link, fOut, sideLab, TC.Lens.option, TC.HasData.outField,
                  TC.Lens.sum, LC.Lab2.vField]
              · intro v'' _ hne; simp [sideLab, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero fun v'' _ => if_neg (by
                intro h; simp only [sideLab, Option.some.injEq, Sum.inl.injEq,
                  LC.Lab2.ord.injEq] at h
                exact hfu ⟨h.1, h.2.1⟩)]
              have : ¬(f = f' ∧ u = u') := fun ⟨h1', h2'⟩ => hfu ⟨h1'.symm, h2'.symm⟩
              simp [TC.Lens.link, fOut, sideLab, TC.Lens.option, TC.HasData.outField,
                TC.Lens.sum, LC.Lab2.vField, this]
          · simp [TC.Lens.link, fOut, sideLab, TC.Lens.option, TC.HasData.outField,
              TC.Lens.sum, LC.Lab2.vField]
        | mark => cases s <;> simp [TC.Lens.link, fOut, sideLab, TC.Lens.option,
            TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField]
        | bot => cases s <;> simp [TC.Lens.link, fOut, sideLab, TC.Lens.option,
            TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField]
        | unused => cases s <;> simp [TC.Lens.link, fOut, sideLab, TC.Lens.option,
            TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField]
      | inr a =>
        cases a with
        | ord f' u' v' =>
          cases s
          · simp [TC.Lens.link, fOut, sideLab, TC.Lens.option, TC.HasData.outField,
              TC.Lens.sum, LC.Lab2.vField]
          · by_cases hfu : f' = f ∧ u' = u
            · rcases hfu with ⟨rfl, rfl⟩
              rw [Finset.sum_eq_single v']
              · simp [TC.Lens.link, fOut, sideLab, TC.Lens.option, TC.HasData.outField,
                  TC.Lens.sum, LC.Lab2.vField]
              · intro v'' _ hne; simp [sideLab, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero fun v'' _ => if_neg (by
                intro h; simp only [sideLab, Option.some.injEq, Sum.inr.injEq,
                  LC.Lab2.ord.injEq] at h
                exact hfu ⟨h.1, h.2.1⟩)]
              have : ¬(f = f' ∧ u = u') := fun ⟨h1', h2'⟩ => hfu ⟨h1'.symm, h2'.symm⟩
              simp [TC.Lens.link, fOut, sideLab, TC.Lens.option, TC.HasData.outField,
                TC.Lens.sum, LC.Lab2.vField, this]
        | mark => cases s <;> simp [TC.Lens.link, fOut, sideLab, TC.Lens.option,
            TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField]
        | bot => cases s <;> simp [TC.Lens.link, fOut, sideLab, TC.Lens.option,
            TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField]
        | unused => cases s <;> simp [TC.Lens.link, fOut, sideLab, TC.Lens.option,
            TC.HasData.outField, TC.Lens.sum, LC.Lab2.vField]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  cases hc' : ordPart c' with
  | none =>
    simp only [ordPairOp_apply, hc', zero_mul, Finset.sum_const_zero]
  | some p' =>
    rcases p' with ⟨s', f', u', v'⟩
    have hc'_eq : c' = some (sideLab s' (.ord f' u' v')) := hordPart_iff.1 hc'
    subst hc'_eq
    have hfirst : ∀ x, ∑ y, ordPairOp b 1 (some (sideLab s' (.ord f' u' v'))) y *
        (fIn.link y x).elim 0 (fun p => A p.1 p.2) =
        if s' = b then ∑ u₁ : TC.Dat k, if x = some (sideLab s' (.ord f' u₁ v')) then A u' u₁ else 0
        else 0 := by
      intro x
      rw [Finset.sum_eq_single (some (sideLab s' (.ord f' u' v')))]
      · simp only [ordPairOp_apply, ordPart_sideLab, Matrix.one_apply_eq]
        by_cases hs' : s' = b
        · subst hs'; simp [hfIn_eq]
        · simp [hs']
      · intro y _ hy
        simp only [ordPairOp_apply, ordPart_sideLab]
        cases hpy : ordPart y with
        | none => simp
        | some py =>
          rcases py with ⟨sy, fy, uy, vy⟩
          have hy_eq : y = some (sideLab sy (.ord fy uy vy)) := hordPart_iff.1 hpy
          by_cases hcond : s' = b ∧ sy = b ∧ f' = fy
          · rcases hcond with ⟨rfl, rfl, rfl⟩
            have hne : (u', v') ≠ (uy, vy) := fun hp => hy (by rw [hy_eq, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2])
            simp [Matrix.one_apply_ne hne]
          · simp [hcond]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hfirst]
    by_cases hs' : s' = b
    · subst hs'
      simp only [ite_true]
      trans ∑ u₁ : TC.Dat k, ∑ v₁ : TC.Dat k,
          if c = some (sideLab s' (.ord f' u₁ v₁)) then A u' u₁ * B v' v₁ else 0
      · calc ∑ x, (∑ u₁, if x = some (sideLab s' (.ord f' u₁ v')) then A u' u₁ else 0) *
              (fOut.link x c).elim 0 (fun p => B p.1 p.2)
            = ∑ u₁, ∑ x, if x = some (sideLab s' (.ord f' u₁ v')) then
                A u' u₁ * (fOut.link x c).elim 0 (fun p => B p.1 p.2) else 0 := by
              simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
          _ = ∑ u₁, A u' u₁ * (fOut.link (some (sideLab s' (.ord f' u₁ v'))) c).elim 0 (fun p => B p.1 p.2) := by
              refine Finset.sum_congr rfl fun u₁ _ => by simp
          _ = ∑ u₁, ∑ v₁, if c = some (sideLab s' (.ord f' u₁ v₁)) then A u' u₁ * B v' v₁ else 0 := by
              refine Finset.sum_congr rfl fun u₁ _ => by
                rw [hfOut_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun v₁ _ => by split_ifs <;> ring
      · cases hc : ordPart c with
        | none =>
          rw [ordPairOp_apply, ordPart_sideLab, hc]
          refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun v₁ _ => ?_
          split_ifs with he
          · rw [he, ordPart_sideLab] at hc; cases hc
          · rfl
        | some p =>
          rcases p with ⟨s, f, u, v⟩
          have hc_eq : c = some (sideLab s (.ord f u v)) := hordPart_iff.1 hc
          subst hc_eq
          simp only [ordPairOp_apply, ordPart_sideLab]
          by_cases hsf : s = s' ∧ f' = f
          · rcases hsf with ⟨rfl, rfl⟩
            simp only [true_and, ite_true]
            rw [Finset.sum_eq_single u]
            · rw [Finset.sum_eq_single v]
              · simp
              · intro v₁ _ hne; cases s <;> simp [sideLab, hne, hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro u₁ _ hne; exact Finset.sum_eq_zero fun v₁ _ => by cases s <;> simp [sideLab, hne, hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [true_and, show ¬(s = s' ∧ f' = f) from hsf, ite_false]
            refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun v₁ _ => ?_
            split_ifs with he
            · cases s <;> cases s' <;>
                simp only [sideLab, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
                  LC.Lab2.ord.injEq, reduceCtorEq] at he hsf ⊢
              all_goals tauto
            · rfl
    · simp only [hs', ite_false, zero_mul, Finset.sum_const_zero]
      rw [ordPairOp_apply, ordPart_sideLab]
      cases ordPart c with
      | none => rfl
      | some p => rcases p with ⟨s, f, u, v⟩; simp [hs']

private lemma commute_ordSignOp_op1_slot_cfg
    {X : Type} [Fintype X] [DecidableEq X] (oL : TC.Lens X (TC.Dat k)) (hoL : oL.Lawful)
    (i : Fin P.L) {u : TC.Addr P.L} (hu : u = .slotIn i ∨ u = .slotOut i) (A : CMatrix (TC.Dat k)) :
    Commute (envRegOp (X := X) (R := R) i (ordSignOp k))
      ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 u A) := by
  let f : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k) :=
    match u with
    | .slotIn _ => (TC.HasData.inField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
    | .slotOut _ => (TC.HasData.outField (Lab := LC.Lab2 k ⊕ LC.Lab2 k) (k := k)).option
    | _ => TC.Lens.empty
  have h1 : (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).op1 u A =
      envRegOp (X := X) (R := R) i (f.op A) := by
    ext ⟨x', r', e'⟩ ⟨x, r, e⟩
    rw [TC.Regs.op1_apply, envRegOp_apply]
    have hlink : ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL).lens u).link
        (x', r', e') (x, r, e) =
        if x' = x ∧ r' = r ∧ Function.update e' i none = Function.update e i none then
          f.link (e' i) (e i)
        else none := by
      have hpi : ∀ (g : TC.Lens (Option (LC.Lab2 k ⊕ LC.Lab2 k)) (TC.Dat k)),
          ((TC.Lens.pi i g).snd.snd).link (x', r', e') (x, r, e) =
          if x' = x ∧ r' = r ∧ Function.update e' i none = Function.update e i none then
            g.link (e' i) (e i) else none := fun g => by
        simp only [TC.Lens.link, TC.Lens.snd, TC.Lens.pi]
        cases h1 : g.get (e' i) <;> cases h2 : g.get (e i) <;> simp only [ite_self]
        rename_i v₁ v₂
        have heq : (Function.update e' i (g.set (e' i) v₂) = e) ↔
            (Function.update e' i none = Function.update e i none ∧ g.set (e' i) v₂ = e i) := by
          constructor
          · intro h; refine ⟨?_, by have := congrFun h i; simpa using this⟩
            funext j; by_cases hj : j = i
            · subst hj; simp
            · have := congrFun h j; simpa [Function.update_of_ne hj] using this
          · rintro ⟨h1', h2'⟩; funext j; by_cases hj : j = i
            · subst hj; simp [h2']
            · have := congrFun h1' j; simpa [Function.update_of_ne hj] using this
        simp only [Prod.mk.injEq, heq]
        by_cases hx : x' = x <;> by_cases hr : r' = r <;>
          by_cases hu' : Function.update e' i none = Function.update e i none <;>
          by_cases hs : g.set (e' i) v₂ = e i <;> simp [hx, hr, hu', hs]
      rcases hu with rfl | rfl
      · exact hpi f
      · exact hpi f
    rw [hlink]
    by_cases hxr : x' = x ∧ r' = r ∧ Function.update e' i none = Function.update e i none
    · simp [hxr, TC.Lens.op_apply]
    · simp [hxr]
  have hcomm : Commute (ordSignOp k) (f.op A) := by
    show ordSignOp k * f.op A = f.op A * ordSignOp k
    ext c' c
    simp only [ordSignOp, Matrix.diagonal_mul, Matrix.mul_diagonal, TC.Lens.op_apply, TC.Lens.link]
    cases h' : f.get c' with
    | none => simp
    | some u' =>
      cases h : f.get c with
      | none => simp
      | some u₀ =>
        simp only [Option.elim_some]
        split_ifs with heq
        · cases c' with
          | none => rcases hu with rfl | rfl <;> simp [f, TC.Lens.option, TC.HasData.inField, TC.HasData.outField] at h'
          | some s' => cases c with
            | none => rcases hu with rfl | rfl <;> simp [f, TC.Lens.option, TC.HasData.inField, TC.HasData.outField] at h
            | some s =>
              rcases hu with rfl | rfl <;>
              · cases s' with
                | inl l' => cases l' <;> cases s with
                  | inl l => cases l <;>
                      simp [f, TC.Lens.option, TC.HasData.inField, TC.HasData.outField, TC.Lens.sum,
                        LC.Lab2.uField, LC.Lab2.vField, ordPart, sideLab] at heq ⊢ <;>
                      try (rcases heq with ⟨rfl, _, _⟩; rw [mul_comm])
                  | inr l => cases l <;>
                      simp [f, TC.Lens.option, TC.HasData.inField, TC.HasData.outField, TC.Lens.sum,
                        LC.Lab2.uField, LC.Lab2.vField, ordPart, sideLab] at heq ⊢
                | inr l' => cases l' <;> cases s with
                  | inl l => cases l <;>
                      simp [f, TC.Lens.option, TC.HasData.inField, TC.HasData.outField, TC.Lens.sum,
                        LC.Lab2.uField, LC.Lab2.vField, ordPart, sideLab] at heq ⊢
                  | inr l => cases l <;>
                      simp [f, TC.Lens.option, TC.HasData.inField, TC.HasData.outField, TC.Lens.sum,
                        LC.Lab2.uField, LC.Lab2.vField, ordPart, sideLab] at heq ⊢ <;>
                      try (rcases heq with ⟨rfl, _, _⟩; rw [mul_comm])
        · simp
  rw [Commute, SemiconjBy, h1, ← envRegOp_mul, ← envRegOp_mul, hcomm.eq]

private lemma commute_envRegOp_ordSignOp_ordPairOp
    {X : Type} [Fintype X] [DecidableEq X] (i : Fin P.L) (b : Bool)
    (M : CMatrix (TC.Dat k × TC.Dat k)) :
    envRegOp (X := X) (R := R) i (ordSignOp k) *
        envRegOp (X := X) (R := R) i (ordPairOp (k := k) b M) =
      envRegOp (X := X) (R := R) i (ordPairOp (k := k) b M) *
        envRegOp (X := X) (R := R) i (ordSignOp k) := by
  rw [← envRegOp_mul, ← envRegOp_mul, (commute_ordSignOp_ordPairOp b M).eq]

private lemma term_rearrange_slot
    (i t : Fin P.L) (hti : t < i)
    (Aref Ain Aout At : CMatrix (TC.Dat k)) :
    let ℛ₀ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty : TC.Lens (Fin D × P.Mem) (TC.Dat k)) rL TC.Lens.Lawful.empty hrL
    slotSignOpCfg (X := Fin D × P.Mem) (R := R) (L := P.L) i *
        envRegOp (X := Fin D × P.Mem) (R := R) i (ordPairOp (k := k) false 1) *
        (ℛ₀.op1 .ref Aref * ℛ₀.op1 (.slotIn i) Ain) *
        (ℛ₀.op1 (.slotOut i) Aout * ℛ₀.op1 (.slotOut t) At) =
      (ℛ₀.op1 .ref Aref * ℛ₀.op1 (.slotOut t) At) *
        envRegOp (X := Fin D × P.Mem) (R := R) i
          (ordPairOp (k := k) false (Ain ⊗ₖ Aout) * ordSignOp k) := by
  intro ℛ₀
  have hc_so := commute_envRegOp_ordSignOp_ordPairOp (k := k) (X := Fin D × P.Mem) (R := R) P i false
    (1 : CMatrix (TC.Dat k × TC.Dat k))
  have hc_s1 := (commute_op1_envRegOp_of_ne_cfg (X := Fin D × P.Mem) P rL hrL TC.Lens.empty
    TC.Lens.Lawful.empty (by simp : TC.Addr.ref ≠ .slotIn i ∧ TC.Addr.ref ≠ .slotOut i)
    Aref (ordSignOp k)).symm
  have hc_o1 := (commute_op1_envRegOp_of_ne_cfg (X := Fin D × P.Mem) P rL hrL TC.Lens.empty
    TC.Lens.Lawful.empty (by simp : TC.Addr.ref ≠ .slotIn i ∧ TC.Addr.ref ≠ .slotOut i)
    Aref (ordPairOp false 1)).symm
  have hc_s2 := (commute_op1_envRegOp_of_ne_cfg (X := Fin D × P.Mem) P rL hrL TC.Lens.empty
    TC.Lens.Lawful.empty
    (by simp [ne_of_lt hti] : TC.Addr.slotOut t ≠ .slotIn i ∧ TC.Addr.slotOut t ≠ .slotOut i)
    At (ordSignOp k)).symm
  have hc_o2 := (commute_op1_envRegOp_of_ne_cfg (X := Fin D × P.Mem) P rL hrL TC.Lens.empty
    TC.Lens.Lawful.empty
    (by simp [ne_of_lt hti] : TC.Addr.slotOut t ≠ .slotIn i ∧ TC.Addr.slotOut t ≠ .slotOut i)
    At (ordPairOp false 1)).symm
  have hcs_in := commute_ordSignOp_op1_slot_cfg (X := Fin D × P.Mem) P rL hrL TC.Lens.empty
    TC.Lens.Lawful.empty i (Or.inl rfl) Ain
  have hcs_out := commute_ordSignOp_op1_slot_cfg (X := Fin D × P.Mem) P rL hrL TC.Lens.empty
    TC.Lens.Lawful.empty i (Or.inr rfl) Aout
  have hc_out_t := ℛ₀.op1_commute
    (by simp [ne_of_gt hti] : TC.Addr.slotOut i ≠ .slotOut t) Aout At
  have hc_in_t := ℛ₀.op1_commute
    (by simp : TC.Addr.slotIn i ≠ .slotOut t) Ain At
  have hpair_eq := ordPairOp_mul_slotIn_slotOut P rL hrL false i Ain Aout
  set S : CMatrix (TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    envRegOp (X := Fin D × P.Mem) (R := R) i (ordSignOp k)
  set O : CMatrix (TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    envRegOp (X := Fin D × P.Mem) (R := R) i (ordPairOp (k := k) false 1)
  set Ref : CMatrix (TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) := ℛ₀.op1 .ref Aref
  set InM : CMatrix (TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) := ℛ₀.op1 (.slotIn i) Ain
  set OutM : CMatrix (TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) := ℛ₀.op1 (.slotOut i) Aout
  set T : CMatrix (TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) := ℛ₀.op1 (.slotOut t) At
  change S * O * (Ref * InM) * (OutM * T) =
    (Ref * T) * envRegOp i (ordPairOp false (Ain ⊗ₖ Aout) * ordSignOp k)
  have hSO : S * O = O * S := hc_so
  have hSRef : S * Ref = Ref * S := hc_s1.eq
  have hORef : O * Ref = Ref * O := hc_o1.eq
  have hSIn : S * InM = InM * S := hcs_in.eq
  have hSOut : S * OutM = OutM * S := hcs_out.eq
  have hST : S * T = T * S := hc_s2.eq
  have hOT : O * T = T * O := hc_o2.eq
  have hInT : InM * T = T * InM := hc_in_t.eq
  have hOutT : OutM * T = T * OutM := hc_out_t.eq
  have hP : O * InM * OutM =
      envRegOp (X := Fin D × P.Mem) (R := R) i (ordPairOp false (Ain ⊗ₖ Aout)) := hpair_eq
  calc S * O * (Ref * InM) * (OutM * T)
      = (S * O) * Ref * InM * OutM * T := by simp only [Matrix.mul_assoc]
    _ = O * (S * Ref) * InM * OutM * T := by rw [hSO]; simp only [Matrix.mul_assoc]
    _ = (O * Ref) * (S * InM) * OutM * T := by rw [hSRef]; simp only [Matrix.mul_assoc]
    _ = Ref * O * InM * (S * OutM) * T := by rw [hORef, hSIn]; simp only [Matrix.mul_assoc]
    _ = Ref * (O * InM * OutM) * (S * T) := by rw [hSOut]; simp only [Matrix.mul_assoc]
    _ = Ref * (O * InM * OutM * T) * S := by rw [hST]; simp only [Matrix.mul_assoc]
    _ = Ref * (O * InM * (OutM * T)) * S := by simp only [Matrix.mul_assoc]
    _ = Ref * (O * (InM * T) * OutM) * S := by rw [hOutT]; simp only [Matrix.mul_assoc]
    _ = Ref * ((O * T) * InM * OutM) * S := by rw [hInT]; simp only [Matrix.mul_assoc]
    _ = (Ref * T) * ((O * InM * OutM) * S) := by rw [hOT]; simp only [Matrix.mul_assoc]
    _ = (Ref * T) * (envRegOp (X := Fin D × P.Mem) (R := R) i (ordPairOp false (Ain ⊗ₖ Aout)) * S) := by
        rw [hP]
    _ = (Ref * T) * envRegOp i (ordPairOp false (Ain ⊗ₖ Aout) * ordSignOp k) := by
        rw [← envRegOp_mul]

set_option maxHeartbeats 2400000 in
/-- **`F_extend`** (plan §5.4, `[H21]` (6), FL17): for any `BSlotData`, any `B` slot `t`, and any
prefix `r₀`, extending `F_t` to `F(v_t)` on the unrestricted continuation (keeping `o_t` at slot `t`
and `r t = none`) can only increase the expected squared norm. -/
theorem F_extend
    (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (H Y : LC.PIdx k)
    (θ : LC.Theta2 k) (bs : BSlotData P R rL hrL S p H Y θ)
    (ψ : In × R → ℂ) (a : ℝ) (t : Fin P.L) (ht : P.pattern t = true)
    (r₀ : SampleSeq P.L des) :
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        (∀ j : Fin P.L, j < t → r j = r₀ j) ∧ r t = none),
      ∑ ω, ‖(FtSample P R oL rL hoL hrL des a t r *ᵥ
        (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 ≤
    ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
        (∀ j : Fin P.L, j < t → r j = r₀ j) ∧ r t = none),
      ∑ ω, ‖(FYSample P R oL rL hoL hrL des a (.slotOut t) r *ᵥ
        (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 := by
  let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
  let ℛ₀ := TC.Regs.cfg (X := Fin D × P.Mem) (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    TC.Lens.empty rL TC.Lens.Lawful.empty hrL
  let Fpart {X : Type} [Fintype X] [DecidableEq X]
      (oL' : TC.Lens X (TC.Dat k)) (hoL' : oL'.Lawful) (s : ℕ) (r : SampleSeq P.L des) :
      CMatrix (TC.Cfg X R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
    let ℛ' := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL' rL hoL' hrL
    ∑ u ∈ Finset.univ.filter (fun u : Fin P.L => P.pattern u = false ∧ (u : ℕ) < s ∧ r u = none),
      (2 : ℂ) • (slotSignOpCfg u * envRegOp u (ordPairOp (P.pattern u) 1) *
        Ji ℛ' des P.pattern a u r .ref *
        sampleE ℛ' (.slotOut u) (.slotOut t) (Cv des P.pattern a u r))
  have hFpart_dep : ∀ {X : Type} [Fintype X] [DecidableEq X]
      (oL' : TC.Lens X (TC.Dat k)) (hoL' : oL'.Lawful) (s : ℕ) {r r' : SampleSeq P.L des},
      (∀ u : Fin P.L, (u : ℕ) < s → r u = r' u) → Fpart oL' hoL' s r = Fpart oL' hoL' s r' := by
    intro X _ _ oL' hoL' s r r' h
    dsimp only [Fpart]
    have hfilt : Finset.univ.filter (fun u : Fin P.L => P.pattern u = false ∧ (u : ℕ) < s ∧ r u = none) =
        Finset.univ.filter (fun u : Fin P.L => P.pattern u = false ∧ (u : ℕ) < s ∧ r' u = none) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun _ => and_congr_right fun hu => by rw [h u hu]
    rw [hfilt]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hus : (u : ℕ) < s := (Finset.mem_filter.1 hu).2.2.1
    have hsub : ∀ j : Fin P.L, j < u → r j = r' j := fun j hju => h j (lt_trans hju hus)
    let ℛ' := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL' rL hoL' hrL
    exact congrArg (fun M => (2 : ℂ) • M) <| by
      rw [show Ji ℛ' des P.pattern a u r .ref = Ji ℛ' des P.pattern a u r' .ref from
          Ji_dependsBefore ℛ' des P.pattern a u .ref r r' hsub,
        show Cv des P.pattern a u r = Cv des P.pattern a u r' from
          Cv_dependsBefore des P.pattern a u r r' hsub]
  have hFpart_lift : ∀ {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
      (oL₁ : TC.Lens X (TC.Dat k)) (oL₂ : TC.Lens X' (TC.Dat k))
      (hoL₁ : oL₁.Lawful) (hoL₂ : oL₂.Lawful) (A : Matrix X' X ℂ) (s : ℕ) (r : SampleSeq P.L des),
      (A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) * Fpart oL₁ hoL₁ s r =
      Fpart oL₂ hoL₂ s r * (A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) := by
    intro X X' _ _ _ _ oL₁ oL₂ hoL₁ hoL₂ A s r
    let ℛ₁ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL₁ rL hoL₁ hrL
    let ℛ₂ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL₂ rL hoL₂ hrL
    have hbell : ∀ {u v : TC.Addr P.L}, u ≠ .out → v ≠ .out → u ≠ v →
        (A ⊗ₖ (1 : CMatrix _)) * ℛ₁.bellAt u v = ℛ₂.bellAt u v * (A ⊗ₖ (1 : CMatrix _)) := by
      intro u v hu hv huv
      rw [ℛ₁.bellAt_eq_sum_pauli huv, ℛ₂.bellAt_eq_sum_pauli huv,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun M _ => ?_
      rw [← Matrix.mul_assoc, op1_ne_out_lift_mul P rL hrL oL₁ oL₂ hoL₁ hoL₂ A hu,
        Matrix.mul_assoc, op1_ne_out_lift_mul P rL hrL oL₁ oL₂ hoL₁ hoL₂ A hv, ← Matrix.mul_assoc]
    have hop2_one : ∀ {u v : TC.Addr P.L}, u ≠ .out → v ≠ .out → u ≠ v →
        (A ⊗ₖ (1 : CMatrix _)) * ℛ₁.op2 u v 1 = ℛ₂.op2 u v 1 * (A ⊗ₖ (1 : CMatrix _)) := by
      intro u v hu hv huv
      rw [ℛ₁.op2_one huv, ℛ₂.op2_one huv, ← Matrix.mul_assoc,
        op1_ne_out_lift_mul P rL hrL oL₁ oL₂ hoL₁ hoL₂ A hu, Matrix.mul_assoc,
        op1_ne_out_lift_mul P rL hrL oL₁ oL₂ hoL₁ hoL₂ A hv, ← Matrix.mul_assoc]
    dsimp only [Fpart]; rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huA : P.pattern u = false := (Finset.mem_filter.1 hu).2.1
    have hut : u ≠ t := fun h => by rw [h, ht] at huA; cases huA
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    let L : Matrix (TC.Cfg X' R P.L (LC.Lab2 k ⊕ LC.Lab2 k))
        (TC.Cfg X R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) ℂ :=
      A ⊗ₖ (1 : CMatrix (R × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))
    have h1 : L * envRegOp (X := X) u (ordSignOp k) = envRegOp (X := X') u (ordSignOp k) * L :=
      kron_one_mul_envRegOp (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) A u (ordSignOp k)
    have h2 : L * envRegOp (X := X) u (ordPairOp (P.pattern u) 1) =
        envRegOp (X := X') u (ordPairOp (P.pattern u) 1) * L :=
      kron_one_mul_envRegOp (R := R) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) A u (ordPairOp (P.pattern u) 1)
    have h3 : L * Ji ℛ₁ des P.pattern a u r .ref = Ji ℛ₂ des P.pattern a u r .ref * L := by
      rw [Ji, Ji, sampleJ_eq ℛ₁ (by simp), sampleJ_eq ℛ₂ (by simp), Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have hC : L * ℛ₁.op1 (.slotIn u) (Cu des P.pattern a u r) =
          ℛ₂.op1 (.slotIn u) (Cu des P.pattern a u r) * L :=
        op1_ne_out_lift_mul P rL hrL oL₁ oL₂ hoL₁ hoL₂ A (by simp : TC.Addr.slotIn u ≠ .out)
          (Cu des P.pattern a u r)
      have hB : L * ℛ₁.bellAt .ref (.slotIn u) = ℛ₂.bellAt .ref (.slotIn u) * L :=
        hbell (by simp) (by simp) (by simp : TC.Addr.ref ≠ .slotIn u)
      have hO : L * ℛ₁.op2 .ref (.slotIn u) 1 = ℛ₂.op2 .ref (.slotIn u) 1 * L :=
        hop2_one (by simp) (by simp) (by simp : TC.Addr.ref ≠ .slotIn u)
      calc L * (ℛ₁.op1 (.slotIn u) (Cu des P.pattern a u r) *
              (ℛ₁.bellAt .ref (.slotIn u) - (4 ^ k : ℂ)⁻¹ • ℛ₁.op2 .ref (.slotIn u) 1) *
              ℛ₁.op1 (.slotIn u) (Cu des P.pattern a u r))
          = (L * ℛ₁.op1 (.slotIn u) (Cu des P.pattern a u r)) *
              (ℛ₁.bellAt .ref (.slotIn u) - (4 ^ k : ℂ)⁻¹ • ℛ₁.op2 .ref (.slotIn u) 1) *
              ℛ₁.op1 (.slotIn u) (Cu des P.pattern a u r) := by simp only [Matrix.mul_assoc]
        _ = ℛ₂.op1 (.slotIn u) (Cu des P.pattern a u r) *
              (L * (ℛ₁.bellAt .ref (.slotIn u) - (4 ^ k : ℂ)⁻¹ • ℛ₁.op2 .ref (.slotIn u) 1)) *
              ℛ₁.op1 (.slotIn u) (Cu des P.pattern a u r) := by
            rw [hC]; simp only [Matrix.mul_assoc]
        _ = ℛ₂.op1 (.slotIn u) (Cu des P.pattern a u r) *
              (ℛ₂.bellAt .ref (.slotIn u) - (4 ^ k : ℂ)⁻¹ • ℛ₂.op2 .ref (.slotIn u) 1) *
              (L * ℛ₁.op1 (.slotIn u) (Cu des P.pattern a u r)) := by
            rw [Matrix.mul_sub, Matrix.mul_smul, hB, hO, ← Matrix.smul_mul, ← Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hC]; simp only [Matrix.mul_assoc]
    have h4 : L * sampleE ℛ₁ (.slotOut u) (.slotOut t) (Cv des P.pattern a u r) =
        sampleE ℛ₂ (.slotOut u) (.slotOut t) (Cv des P.pattern a u r) * L := by
      rw [sampleE, sampleE]
      have hR : L * ℛ₁.op1 (.slotOut u) (normWeight (Cv des P.pattern a u r)) =
          ℛ₂.op1 (.slotOut u) (normWeight (Cv des P.pattern a u r)) * L :=
        op1_ne_out_lift_mul P rL hrL oL₁ oL₂ hoL₁ hoL₂ A (by simp : TC.Addr.slotOut u ≠ .out)
          (normWeight (Cv des P.pattern a u r))
      have hB : L * ℛ₁.bellAt (.slotOut u) (.slotOut t) = ℛ₂.bellAt (.slotOut u) (.slotOut t) * L :=
        hbell (by simp) (by simp) (by simp [TC.Addr.slotOut.injEq, hut])
      calc L * (ℛ₁.op1 (.slotOut u) (normWeight (Cv des P.pattern a u r)) *
              ℛ₁.bellAt (.slotOut u) (.slotOut t) *
              ℛ₁.op1 (.slotOut u) (normWeight (Cv des P.pattern a u r)))
          = (L * ℛ₁.op1 (.slotOut u) (normWeight (Cv des P.pattern a u r))) *
              ℛ₁.bellAt (.slotOut u) (.slotOut t) *
              ℛ₁.op1 (.slotOut u) (normWeight (Cv des P.pattern a u r)) := by simp only [Matrix.mul_assoc]
        _ = ℛ₂.op1 (.slotOut u) (normWeight (Cv des P.pattern a u r)) *
              (L * ℛ₁.bellAt (.slotOut u) (.slotOut t)) *
              ℛ₁.op1 (.slotOut u) (normWeight (Cv des P.pattern a u r)) := by
            rw [hR]; simp only [Matrix.mul_assoc]
        _ = ℛ₂.op1 (.slotOut u) (normWeight (Cv des P.pattern a u r)) *
              ℛ₂.bellAt (.slotOut u) (.slotOut t) *
              (L * ℛ₁.op1 (.slotOut u) (normWeight (Cv des P.pattern a u r))) := by
            rw [hB]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hR]; simp only [Matrix.mul_assoc]
    change L * (envRegOp (X := X) u (ordSignOp k) * envRegOp (X := X) u (ordPairOp (P.pattern u) 1) *
            Ji ℛ₁ des P.pattern a u r .ref * sampleE ℛ₁ (.slotOut u) (.slotOut t) (Cv des P.pattern a u r)) =
      envRegOp (X := X') u (ordSignOp k) * envRegOp (X := X') u (ordPairOp (P.pattern u) 1) *
            Ji ℛ₂ des P.pattern a u r .ref * sampleE ℛ₂ (.slotOut u) (.slotOut t) (Cv des P.pattern a u r) * L
    rw [← Matrix.mul_assoc L, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L, h1,
      Matrix.mul_assoc (envRegOp (X := X') (R := R) u (ordSignOp k)) L, h2,
      ← Matrix.mul_assoc (envRegOp (X := X') (R := R) u (ordSignOp k)) _ L,
      Matrix.mul_assoc _ L, h3,
      ← Matrix.mul_assoc _ _ L,
      Matrix.mul_assoc _ L, h4,
      ← Matrix.mul_assoc]
  have hFpart_comm_env : ∀ (s : ℕ) (j : Fin P.L) (_ : s ≤ (j : ℕ)) (_ : t ≠ j)
      (r : SampleSeq P.L des) (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute (Fpart TC.Lens.empty TC.Lens.Lawful.empty s r)
        (envRegOp (X := Fin D × P.Mem) (R := R) j M) := by
    intro s j hsj htj r M
    have hco : ∀ {u : TC.Addr P.L}, u ≠ .slotIn j → u ≠ .slotOut j → ∀ A,
        Commute (ℛ₀.op1 u A) (envRegOp (X := Fin D × P.Mem) (R := R) j M) := fun hu1 hu2 A =>
      commute_op1_envRegOp_of_ne_cfg P rL hrL TC.Lens.empty TC.Lens.Lawful.empty ⟨hu1, hu2⟩ A M
    have hcb : ∀ {u v : TC.Addr P.L}, u ≠ .slotIn j → u ≠ .slotOut j →
        v ≠ .slotIn j → v ≠ .slotOut j → u ≠ v →
        Commute (ℛ₀.bellAt u v) (envRegOp (X := Fin D × P.Mem) (R := R) j M) := fun hu1 hu2 hv1 hv2 huv => by
      rw [ℛ₀.bellAt_eq_sum_pauli huv]
      exact Commute.smul_left (Commute.sum_left _ _ _ fun N _ =>
        (hco hu1 hu2 _).mul_left (hco hv1 hv2 _)) _
    dsimp only [Fpart]
    refine Commute.sum_left _ _ _ fun u hu => Commute.smul_left ?_ _
    have huA : P.pattern u = false := (Finset.mem_filter.1 hu).2.1
    have hus : (u : ℕ) < s := (Finset.mem_filter.1 hu).2.2.1
    have huj : u ≠ j := ne_of_lt (Fin.mk_lt_mk.2 (lt_of_lt_of_le hus hsj))
    have hut : u ≠ t := fun h => by rw [h, ht] at huA; cases huA
    have h1 := envRegOp_commute (X := Fin D × P.Mem) (R := R) huj (ordSignOp k) M
    have h2 := envRegOp_commute (X := Fin D × P.Mem) (R := R) huj (ordPairOp (P.pattern u) 1) M
    have h3 : Commute (Ji ℛ₀ des P.pattern a u r .ref) (envRegOp j M) := by
      rw [Ji, sampleJ_eq ℛ₀ (by simp)]
      refine Commute.smul_left ?_ _
      have hcC := hco (u := .slotIn u) (by simpa [TC.Addr.slotIn.injEq] using huj) (by simp) (Cu des P.pattern a u r)
      have hcB := hcb (u := .ref) (v := .slotIn u) (by simp) (by simp) (by simpa [TC.Addr.slotIn.injEq] using huj) (by simp) (by simp)
      have hcO : Commute (ℛ₀.op2 .ref (.slotIn u) 1) (envRegOp j M) := by
        rw [ℛ₀.op2_one (by simp)]
        exact (hco (u := .ref) (by simp) (by simp) 1).mul_left
          (hco (u := .slotIn u) (by simpa [TC.Addr.slotIn.injEq] using huj) (by simp) 1)
      exact (hcC.mul_left (hcB.sub_left (hcO.smul_left _))).mul_left hcC
    have h4 : Commute (sampleE ℛ₀ (.slotOut u) (.slotOut t) (Cv des P.pattern a u r)) (envRegOp j M) := by
      rw [sampleE_eq_pauli_sum ℛ₀ (by simpa [TC.Addr.slotOut.injEq] using hut)]
      refine Commute.smul_left (Commute.sum_left _ _ _ fun N _ => ?_) _
      exact (hco (u := .slotOut u) (by simp) (by simpa [TC.Addr.slotOut.injEq] using huj) _).mul_left
        (hco (u := .slotOut t) (by simp) (by simpa [TC.Addr.slotOut.injEq] using htj) _)
    exact ((h1.mul_left h2).mul_left h3).mul_left h4
  have hFpart_comm_slot : ∀ (s : ℕ) (j : Fin P.L) (_ : s ≤ (j : ℕ)) (_ : t ≠ j)
      (r : SampleSeq P.L des),
      Commute (Fpart TC.Lens.empty TC.Lens.Lawful.empty s r) (bs.slotOps j) := by
    intro s j hsj htj r
    have hcb : ∀ {u v : TC.Addr P.L},
        (u = .ref ∨ ∃ u₀, u₀ ≠ j ∧ (u = .slotIn u₀ ∨ u = .slotOut u₀)) →
        (v = .ref ∨ ∃ v₀, v₀ ≠ j ∧ (v = .slotIn v₀ ∨ v = .slotOut v₀)) →
        u ≠ v → Commute (ℛ₀.bellAt u v) (bs.slotOps j) := fun hu hv huv => by
      rw [ℛ₀.bellAt_eq_sum_pauli huv]
      exact Commute.smul_left (Commute.sum_left _ _ _ fun N _ =>
        (commute_op1_slotOps_cfg P rL hrL S H Y θ bs j hu _).mul_left
          (commute_op1_slotOps_cfg P rL hrL S H Y θ bs j hv _)) _
    dsimp only [Fpart]
    refine Commute.sum_left _ _ _ fun u hu => Commute.smul_left ?_ _
    have huA : P.pattern u = false := (Finset.mem_filter.1 hu).2.1
    have hus : (u : ℕ) < s := (Finset.mem_filter.1 hu).2.2.1
    have huj : u ≠ j := ne_of_lt (Fin.mk_lt_mk.2 (lt_of_lt_of_le hus hsj))
    have hut : u ≠ t := fun h => by rw [h, ht] at huA; cases huA
    have h1 := (bs.slotOps_comm_env P j u huj (ordSignOp k)).symm
    have h2 := (bs.slotOps_comm_env P j u huj (ordPairOp (P.pattern u) 1)).symm
    have h3 : Commute (Ji ℛ₀ des P.pattern a u r .ref) (bs.slotOps j) := by
      rw [Ji, sampleJ_eq ℛ₀ (by simp)]
      refine Commute.smul_left ?_ _
      have hcC := commute_op1_slotOps_cfg P rL hrL S H Y θ bs j (Or.inr ⟨u, huj, Or.inl rfl⟩)
        (Cu des P.pattern a u r)
      have hcB := hcb (Or.inl rfl) (Or.inr ⟨u, huj, Or.inl rfl⟩) (by simp)
      have hcO : Commute (ℛ₀.op2 .ref (.slotIn u) 1) (bs.slotOps j) := by
        rw [ℛ₀.op2_one (by simp)]
        exact (commute_op1_slotOps_cfg P rL hrL S H Y θ bs j (Or.inl rfl) 1).mul_left
          (commute_op1_slotOps_cfg P rL hrL S H Y θ bs j (Or.inr ⟨u, huj, Or.inl rfl⟩) 1)
      exact (hcC.mul_left (hcB.sub_left (hcO.smul_left _))).mul_left hcC
    have h4 : Commute (sampleE ℛ₀ (.slotOut u) (.slotOut t) (Cv des P.pattern a u r)) (bs.slotOps j) := by
      rw [sampleE]
      have hcR := commute_op1_slotOps_cfg P rL hrL S H Y θ bs j (Or.inr ⟨u, huj, Or.inr rfl⟩)
        (normWeight (Cv des P.pattern a u r))
      have hcB := hcb (Or.inr ⟨u, huj, Or.inr rfl⟩) (Or.inr ⟨t, htj, Or.inr rfl⟩)
        (by simpa [TC.Addr.slotOut.injEq] using hut)
      exact (hcR.mul_left hcB).mul_left hcR
    exact ((h1.mul_left h2).mul_left h3).mul_left h4
  have hFpart_collapse : ∀ (m s : ℕ) (_ : (t : ℕ) + 1 ≤ s) (_ : m ≤ s)
      (r₁ : SampleSeq P.L des) (s' : ℕ) (_ : s ≤ s') (_ : s' ≤ P.L),
      ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
          (∀ j : Fin P.L, (j : ℕ) < s → r j = r₁ j) ∧
          (∀ j : Fin P.L, s' ≤ (j : ℕ) → r j = r₁ j)),
        ∑ ω, ‖(Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *ᵥ
          (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
            genRecHistory P bs des ψ r s')) ω‖ ^ 2 =
      ∑ ω, ‖(Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *ᵥ
        (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
          genRecHistory P bs des ψ r₁ s)) ω‖ ^ 2 := by
    intro m s hts hms r₁ s' hs_lo hs_hi
    induction s' with
    | zero =>
      have : s = 0 := by omega
      omega
    | succ s' ih =>
      rcases eq_or_lt_of_le hs_lo with heq | hlt
      · have hfilt : Finset.univ.filter (fun r : SampleSeq P.L des =>
            (∀ j : Fin P.L, (j : ℕ) < s → r j = r₁ j) ∧
            (∀ j : Fin P.L, s ≤ (j : ℕ) → r j = r₁ j)) = {r₁} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩; funext j; by_cases hj : (j : ℕ) < s
            · exact h1 j hj
            · exact h2 j (Nat.le_of_not_lt hj)
          · rintro rfl; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        rw [← heq, hfilt, Finset.sum_singleton]
      · have hsL : s' < P.L := by omega
        let i : Fin P.L := ⟨s', hsL⟩
        have hti : t < i := Fin.mk_lt_mk.2 (by omega)
        have hmi : m ≤ (i : ℕ) := by dsimp [i]; omega
        have hstep : ∀ r : SampleSeq P.L des,
            ∑ x : SampleRec des,
              ∑ ω, ‖(Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *ᵥ
                (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ
                  genRecHistory P bs des ψ (Function.update r i x) (s' + 1))) ω‖ ^ 2 =
            ∑ ω, ‖(Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *ᵥ
              (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ
                genRecHistory P bs des ψ r s')) ω‖ ^ 2 := by
          intro r
          have hF_mid := hFpart_lift TC.Lens.empty TC.Lens.empty TC.Lens.Lawful.empty
            TC.Lens.Lawful.empty (P.mid i) m r₁
          have hF_env := fun x : SampleRec des =>
            hFpart_comm_env m i hmi (ne_of_lt hti) r₁ (regKraus des x)
          have hF_slot := hFpart_comm_slot m i hmi (ne_of_lt hti) r₁
          have ho_mid := envRegOp_commute_midOp P R t i (ordPairOp (k := k) (P.pattern t) 1)
          have ho_env := fun x : SampleRec des => envRegOp_commute (X := Fin D × P.Mem) (R := R)
            (ne_of_lt hti) (ordPairOp (P.pattern t) 1) (regKraus des x)
          have ho_slot := (bs.slotOps_comm_env P i t (ne_of_lt hti) (ordPairOp (P.pattern t) 1)).symm
          have hterm : ∀ x : SampleRec des,
              ∑ ω, ‖(Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *ᵥ
                (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ
                  genRecHistory P bs des ψ (Function.update r i x) (s' + 1))) ω‖ ^ 2 =
              ∑ ω, ‖((Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *
                envRegOp t (ordPairOp (P.pattern t) 1)) *ᵥ
                (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                  (envRegOp i (regKraus des x) *ᵥ
                    (bs.slotOps i *ᵥ genRecHistory P bs des ψ r s')))) ω‖ ^ 2 := fun x => by
            rw [genRecHistory_succ_update P rL hrL des S H Y θ bs ψ r hsL x, Matrix.mulVec_mulVec]
          simp_rw [hterm]
          have hres := envStep_sum_normSq P rL hrL des S hp H Y θ bs
            (Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *
              envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1)) i
            (by rw [Matrix.mul_assoc, ho_mid.eq, ← Matrix.mul_assoc, LC.midOp, ← hF_mid, Matrix.mul_assoc])
            (fun N => (hFpart_comm_env m i hmi (ne_of_lt hti) r₁ N).mul_left
              (envRegOp_commute (ne_of_lt hti) (ordPairOp (P.pattern t) 1) N))
            (hF_slot.mul_left ho_slot)
            (genRecHistory P bs des ψ r s')
            (genDevHistory_blank_aux P (sampleDevice P.L des) bs ψ r s' i le_rfl)
          simpa only [Matrix.mulVec_mulVec] using hres
        rw [← ih (by omega) (by omega)]; symm
        calc ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                (∀ j : Fin P.L, (j : ℕ) < s → r j = r₁ j) ∧ (∀ j : Fin P.L, s' ≤ (j : ℕ) → r j = r₁ j)),
              ∑ ω, ‖(Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *ᵥ
                (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ genRecHistory P bs des ψ r s')) ω‖ ^ 2
            = ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                (∀ j : Fin P.L, (j : ℕ) < s → r j = r₁ j) ∧ (∀ j : Fin P.L, s' ≤ (j : ℕ) → r j = r₁ j)),
              ∑ x : SampleRec des, ∑ ω, ‖(Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *ᵥ
                (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ
                  genRecHistory P bs des ψ (Function.update r i x) (s' + 1))) ω‖ ^ 2 :=
              Finset.sum_congr rfl fun r _ => (hstep r).symm
          _ = _ := by
              rw [← Finset.sum_product']
              refine Finset.sum_nbij' (fun p => Function.update p.1 i p.2)
                (fun r => (Function.update r i (r₁ i), r i))
                (fun p hp' => by
                  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 (Finset.mem_product.1 hp').1).2
                  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
                  · intro j hj; dsimp only; rw [Function.update_of_ne (fun h => by subst h; dsimp [i] at hj; omega)]; exact h1 j hj
                  · intro j hj; dsimp only; rw [Function.update_of_ne (fun h => by subst h; dsimp [i] at hj; omega)]; exact h2 j (by omega))
                (fun r hr => by
                  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hr).2
                  refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_univ _⟩
                  · intro j hj; dsimp only; rw [Function.update_of_ne (fun h => by subst h; dsimp [i] at hj; omega)]; exact h1 j hj
                  · intro j hj; dsimp only; by_cases hji : j = i
                    · subst hji; simp
                    · rw [Function.update_of_ne hji]; exact h2 j (by have : (j : ℕ) ≠ s' := fun h => hji (Fin.ext h); omega))
                (fun p hp' => by
                  have hri : p.1 i = r₁ i := (Finset.mem_filter.1 (Finset.mem_product.1 hp').1).2.2 i le_rfl
                  dsimp only
                  apply Prod.ext
                  · funext j; by_cases hj : j = i
                    · subst hj; simp [hri]
                    · simp [Function.update_of_ne hj]
                  · simp)
                (fun r _ => by simp) (fun _ _ => rfl)
  let G := Finset.univ.filter (fun r : SampleSeq P.L des =>
    (∀ j : Fin P.L, j < t → r j = r₀ j) ∧ r t = none)
  have hmono : ∀ s : ℕ, (t : ℕ) ≤ s → s ≤ P.L →
      ∑ r ∈ G, ∑ ω, ‖(Fpart oL hoL t r *ᵥ (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 ≤
      ∑ r ∈ G, ∑ ω, ‖(Fpart oL hoL s r *ᵥ (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 := by
    intro s hs_lo hs_hi
    induction s with
    | zero =>
      have ht0 : (t : ℕ) = 0 := by omega
      rw [ht0]
    | succ s ih =>
      rcases eq_or_lt_of_le hs_lo with heq | hlt
      · rw [← heq]
      · refine (ih (by omega) (by omega)).trans ?_
        have hsL : s < P.L := by omega
        let i : Fin P.L := ⟨s, hsL⟩
        cases hpat : P.pattern i
        · have hti : t < i := Fin.mk_lt_mk.2 <| by
            have hne : (t : ℕ) ≠ s := fun heq => by
              have : t = i := Fin.ext heq; rw [this, hpat] at ht; cases ht
            omega
          let Gpref := G.filter (fun r : SampleSeq P.L des => ∀ j : Fin P.L, s + 1 ≤ (j : ℕ) → r j = r₀ j)
          have hfiber : ∀ (m : ℕ), m ≤ s + 1 →
              ∑ r ∈ G, ∑ ω, ‖(Fpart oL hoL m r *ᵥ (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 =
              ∑ r₁ ∈ Gpref, ∑ ω, ‖(Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *ᵥ
                (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
                  genRecHistory P bs des ψ r₁ (s + 1))) ω‖ ^ 2 := by
            intro m hm
            have hdrop : ∀ r : SampleSeq P.L des,
                ∑ ω, ‖(Fpart oL hoL m r *ᵥ (ordSideOp P R k t *ᵥ genRecFinal P bs des ψ r)) ω‖ ^ 2 =
                ∑ ω, ‖(Fpart TC.Lens.empty TC.Lens.Lawful.empty m r *ᵥ
                  (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ genRecHistory P bs des ψ r P.L)) ω‖ ^ 2 := by
              intro r
              rw [genRecFinal, genDevFinal, LC.finalWith]
              have hpost_F := hFpart_lift TC.Lens.empty oL TC.Lens.Lawful.empty hoL P.post m r
              have hpost_o := (kron_one_mul_envRegOp (R := R) P.post t (ordPairOp (k := k) (P.pattern t) 1)).symm
              have hmove : Fpart oL hoL m r *ᵥ (ordSideOp P R k t *ᵥ (LC.postOp P R _ _ *ᵥ
                    genRecHistory P bs des ψ r P.L)) =
                  LC.postOp P R _ _ *ᵥ (Fpart TC.Lens.empty TC.Lens.Lawful.empty m r *ᵥ
                    (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ genRecHistory P bs des ψ r P.L)) := by
                simp only [Matrix.mulVec_mulVec]; congr 1
                rw [ordSideOp, LC.postOp, hpost_o, ← Matrix.mul_assoc, ← hpost_F, Matrix.mul_assoc]
              rw [show Fpart oL hoL m r *ᵥ (ordSideOp P R k t *ᵥ (LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ
                    LC.historyWith P (genDevSlot P (sampleDevice P.L des) bs r) ψ P.L)) =
                  LC.postOp P R (LC.Lab2 k) (LC.Lab2 k) *ᵥ (Fpart TC.Lens.empty TC.Lens.Lawful.empty m r *ᵥ
                    (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ genRecHistory P bs des ψ r P.L))
                from hmove, norm_postOp_mulVec]
            simp_rw [hdrop]
            let trunc (r : SampleSeq P.L des) : SampleSeq P.L des :=
              fun j => if (j : ℕ) < s + 1 then r j else r₀ j
            rw [← Finset.sum_fiberwise_of_maps_to (g := trunc) (t := Gpref) (fun r hr => by
              obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hr).2
              refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
              · intro j hj; dsimp [trunc]; rw [if_pos (by omega)]; exact h1 j hj
              · dsimp [trunc]; rw [if_pos (by omega)]; exact h2
              · intro j hj; dsimp [trunc]; rw [if_neg (by omega)])]
            refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
            have hset : G.filter (fun r => trunc r = r₁) =
                Finset.univ.filter (fun r : SampleSeq P.L des =>
                  (∀ j : Fin P.L, (j : ℕ) < s + 1 → r j = r₁ j) ∧
                  (∀ j : Fin P.L, P.L ≤ (j : ℕ) → r j = r₁ j)) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hr₁_G := (Finset.mem_filter.1 (Finset.mem_filter.1 hr₁).1).2
              have hr₁_hi := (Finset.mem_filter.1 hr₁).2
              constructor
              · rintro ⟨_, htr⟩
                refine ⟨fun j hj => ?_, fun j hj => absurd j.isLt (not_lt.2 hj)⟩
                have := congrFun htr j; dsimp [trunc] at this; rwa [if_pos hj] at this
              · rintro ⟨hlo, _⟩
                refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  fun j hj => by rw [hlo j (by omega)]; exact hr₁_G.1 j hj,
                  by rw [hlo t (by omega)]; exact hr₁_G.2⟩, ?_⟩
                funext j; dsimp [trunc]
                split_ifs with hj
                · exact hlo j hj
                · exact (hr₁_hi j (Nat.le_of_not_lt hj)).symm
            rw [hset]
            trans ∑ r ∈ Finset.univ.filter (fun r : SampleSeq P.L des =>
                  (∀ j : Fin P.L, (j : ℕ) < s + 1 → r j = r₁ j) ∧
                  (∀ j : Fin P.L, P.L ≤ (j : ℕ) → r j = r₁ j)),
                ∑ ω, ‖(Fpart TC.Lens.empty TC.Lens.Lawful.empty m r₁ *ᵥ
                  (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ genRecHistory P bs des ψ r P.L)) ω‖ ^ 2
            · refine Finset.sum_congr rfl fun r hr => ?_
              rw [hFpart_dep TC.Lens.empty TC.Lens.Lawful.empty m fun u hu =>
                (Finset.mem_filter.1 hr).2.1 u (lt_of_lt_of_le hu hm)]
            · exact hFpart_collapse m (s + 1) (by omega) hm r₁ P.L (by omega) le_rfl
          rw [hfiber s (Nat.le_succ s), hfiber (s + 1) le_rfl]
          refine Finset.sum_le_sum fun r₁ _ => ?_
          by_cases hri : r₁ i = none
          · let Δ : CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)) :=
              (2 : ℂ) • (slotSignOpCfg i * envRegOp i (ordPairOp false 1) *
                Ji ℛ₀ des P.pattern a i r₁ .ref *
                sampleE ℛ₀ (.slotOut i) (.slotOut t) (Cv des P.pattern a i r₁))
            have hstep_eq : Fpart TC.Lens.empty TC.Lens.Lawful.empty (s + 1) r₁ =
                Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁ + Δ := by
              dsimp only [Fpart, Δ]
              rw [show Finset.univ.filter (fun u : Fin P.L =>
                  P.pattern u = false ∧ (u : ℕ) < s + 1 ∧ r₁ u = none) =
                Finset.univ.filter (fun u : Fin P.L =>
                  P.pattern u = false ∧ (u : ℕ) < s ∧ r₁ u = none) ∪ {i} by
                  ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_singleton]
                  constructor
                  · rintro ⟨hp', hlt', hru⟩
                    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt') with h | h
                    · exact Or.inl ⟨hp', h, hru⟩
                    · exact Or.inr (Fin.ext h)
                  · rintro (⟨hp', hlt', hru⟩ | rfl)
                    · exact ⟨hp', Nat.lt_succ_of_lt hlt', hru⟩
                    · exact ⟨hpat, Nat.lt_succ_self _, hri⟩]
              rw [Finset.sum_union (by simp [Finset.disjoint_singleton_right, i]),
                Finset.sum_singleton, hpat]
            have hΔ_lift : ∀ A : Matrix (Fin D × P.Mem) (Fin D × P.Mem) ℂ,
                (A ⊗ₖ (1 : CMatrix _)) * Δ = Δ * (A ⊗ₖ (1 : CMatrix _)) := by
              intro A
              have hsub := hFpart_lift TC.Lens.empty TC.Lens.empty TC.Lens.Lawful.empty
                TC.Lens.Lawful.empty A (s + 1) r₁
              have hsub' := hFpart_lift TC.Lens.empty TC.Lens.empty TC.Lens.Lawful.empty
                TC.Lens.Lawful.empty A s r₁
              rw [hstep_eq, Matrix.mul_add, Matrix.add_mul, hsub'] at hsub
              exact add_left_cancel hsub
            set v := envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
              genRecHistory P bs des ψ r₁ s
            set w := bs.slotOps i *ᵥ v
            have hv_blank : ∀ ω, ω.2.2 i ≠ none → v ω = 0 := fun ω hω => by
              let Pn : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)) :=
                Matrix.diagonal fun c => if c = none then 1 else 0
              have hc := envRegOp_commute (X := Fin D × P.Mem) (R := R) (ne_of_gt hti) Pn
                (ordPairOp (P.pattern t) 1)
              have hpn : envRegOp (X := Fin D × P.Mem) (R := R) i Pn *ᵥ
                  genRecHistory P bs des ψ r₁ s = genRecHistory P bs des ψ r₁ s := by
                funext ω'; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ω']
                · simp only [envRegOp_apply, true_and, Pn, Matrix.diagonal_apply_eq]
                  by_cases hn : ω'.2.2 i = none
                  · simp [hn]
                  · simp [hn, genDevHistory_blank_aux P (sampleDevice P.L des) bs ψ r₁ s i le_rfl ω' hn]
                · intro ω'' _ hne; rw [envRegOp_apply]; split_ifs with heq
                  · have hns : ω'.2.2 i ≠ ω''.2.2 i := fun hs => hne <| by
                      rcases ω' with ⟨a1, b1, c1⟩; rcases ω'' with ⟨a2, b2, c2⟩
                      dsimp only at heq hs; obtain ⟨rfl, rfl, hf⟩ := heq
                      congr 2; funext j; by_cases hj : j = i
                      · subst hj; exact hs.symm
                      · have := congrFun hf j; simp [hj] at this; exact this.symm
                    simp [Pn, Matrix.diagonal_apply_ne _ hns]
                  · simp
                · intro h; exact absurd (Finset.mem_univ _) h
              have hv_eq : (envRegOp i Pn *ᵥ v) ω = v ω :=
                congrFun (show envRegOp i Pn *ᵥ v = v by
                  dsimp only [v]; rw [Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec, hpn]) ω
              have h0 : (envRegOp i Pn *ᵥ v) ω = 0 := by
                rw [Matrix.mulVec, dotProduct]
                refine Finset.sum_eq_zero fun ω'' _ => ?_
                rw [envRegOp_apply]; split_ifs with heq
                · by_cases hs : ω.2.2 i = ω''.2.2 i
                  · simp [Pn, Matrix.diagonal_apply, ← hs, hω]
                  · simp [Pn, Matrix.diagonal_apply_ne _ hs]
                · simp
              rw [h0] at hv_eq; exact hv_eq.symm
            have hA_eq : ∀ (T : CMatrix (LC.Omega P R (LC.Lab2 k) (LC.Lab2 k)))
                (B : CMatrix (TC.Dat k × TC.Dat k)),
                Commute T (bs.slotOps i) →
                (∀ ω ω', ω'.2.2 i ≠ ω.2.2 i → T ω' ω = 0) →
                star (T *ᵥ w) ⬝ᵥ (envRegOp i (ordPairOp false B * ordSignOp k) *ᵥ w) = 0 := by
              intro T B hT_comm hT_i
              have hTv_blank : ∀ ω, ω.2.2 i ≠ none → (T *ᵥ v) ω = 0 := fun ω hω => by
                rw [Matrix.mulVec, dotProduct]
                refine Finset.sum_eq_zero fun ω' _ => ?_
                by_cases he : ω.2.2 i = ω'.2.2 i
                · rw [hv_blank ω' (he ▸ hω), mul_zero]
                · rw [hT_i ω' ω he, zero_mul]
              have hdiag : ∀ u : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
                  (∀ ω, ω.2.2 i ≠ none → u ω = 0) →
                  star (bs.slotOps i *ᵥ u) ⬝ᵥ
                    (envRegOp i (ordPairOp false B * ordSignOp k) *ᵥ (bs.slotOps i *ᵥ u)) = 0 := by
                intro u hu
                have hsplit : ordPairOp false B * ordSignOp k =
                    ordPairOp false B * ordSignProj k false 0 -
                    ordPairOp false B * ordSignProj k false 1 := by
                  rw [← Matrix.mul_sub, ordSignProj_sub, ← Matrix.mul_assoc, ordPairOp_mul_one]
                have htr_f : ∀ (w' : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ) (f : Fin 2),
                    star w' ⬝ᵥ (envRegOp i (ordPairOp false B * ordSignProj k false f) *ᵥ w') =
                      (B * pairState P i f w').trace := by
                  intro w' f
                  have h1 : star w' ⬝ᵥ (envRegOp i (ordPairOp false B * ordSignProj k false f) *ᵥ w') =
                      ((ordPairOp false B * ordSignProj k false f) * regState i w').trace := by
                    let M := ordPairOp false B * ordSignProj k false f
                    change star w' ⬝ᵥ (envRegOp i M *ᵥ w') = (M * regState i w').trace
                    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, regState, Matrix.of_apply,
                      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
                    trans ∑ c' : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
                        ∑ ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k),
                          if ω.2.2 i = none then
                            star (w' (ω.1, ω.2.1, Function.update ω.2.2 i c')) *
                              (M c' c * w' (ω.1, ω.2.1, Function.update ω.2.2 i c))
                          else 0
                    · calc ∑ ω', ∑ ω, star (w' ω') * (envRegOp i M ω' ω * w' ω)
                          = ∑ ω' : {ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) // ω.2.2 i = none},
                            ∑ c', ∑ c, star (w' (ω'.1.1, ω'.1.2.1, Function.update ω'.1.2.2 i c')) *
                              (M c' c * w' (ω'.1.1, ω'.1.2.1, Function.update ω'.1.2.2 i c)) := by
                            let e : {ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) // ω.2.2 i = none} ×
                                Option (LC.Lab2 k ⊕ LC.Lab2 k) ≃ LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) :=
                              { toFun := fun q => (q.1.1.1, q.1.1.2.1, Function.update q.1.1.2.2 i q.2)
                                invFun := fun ω => (⟨(ω.1, ω.2.1, Function.update ω.2.2 i none), Function.update_self _ _ _⟩, ω.2.2 i)
                                left_inv := fun ⟨⟨⟨x, r, κ⟩, hκ⟩, c⟩ => by
                                  apply Prod.ext
                                  · apply Subtype.ext; refine Prod.ext rfl (Prod.ext rfl ?_)
                                    funext j; by_cases hj : j = i
                                    · subst hj; simpa using hκ.symm
                                    · simp [Function.update_of_ne hj]
                                  · simp
                                right_inv := fun ⟨x, r, κ⟩ => by
                                  refine Prod.ext rfl (Prod.ext rfl ?_)
                                  funext j; by_cases hj : j = i
                                  · subst hj; simp
                                  · simp [Function.update_of_ne hj] }
                            rw [← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e]
                            rw [Fintype.sum_prod_type]
                            refine Finset.sum_congr rfl fun ω₀ _ => ?_
                            refine Finset.sum_congr rfl fun c' _ => ?_
                            rw [Fintype.sum_prod_type]
                            rw [Finset.sum_eq_single ω₀]
                            · refine Finset.sum_congr rfl fun c _ => ?_
                              simp [e, envRegOp_apply]
                            · intro ω₁ _ hne
                              refine Finset.sum_eq_zero fun c _ => ?_
                              have : ¬ (ω₀.1.1 = ω₁.1.1 ∧ ω₀.1.2.1 = ω₁.1.2.1 ∧
                                  Function.update ω₀.1.2.2 i none = Function.update ω₁.1.2.2 i none) := by
                                rintro ⟨h1, h2, h3⟩; apply hne; apply Subtype.ext
                                refine Prod.ext h1.symm (Prod.ext h2.symm ?_)
                                funext j; by_cases hj : j = i
                                · subst hj; rw [ω₀.2, ω₁.2]
                                · have := congrFun h3 j; simpa [Function.update_of_ne hj] using this.symm
                              simp [e, envRegOp_apply, this]
                            · intro h; exact absurd (Finset.mem_univ _) h
                        _ = _ := by
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun c' _ => ?_
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun c _ => ?_
                            rw [← Finset.sum_filter]
                            symm
                            refine (Finset.sum_subtype
                              (Finset.univ.filter fun ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) => ω.2.2 i = none)
                              (p := fun ω : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) => ω.2.2 i = none)
                              (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _).trans
                              (Finset.sum_congr rfl fun ω₀ _ => by simp [ω₀.2])
                    · refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
                      refine Finset.sum_congr rfl fun ω _ => by
                        by_cases hω : ω.2.2 i = none
                        · simp only [hω, ↓reduceIte]; ring
                        · simp only [hω, ↓reduceIte, mul_zero]
                  rw [h1]
                  have hemb : ∀ (c' c : Option (LC.Lab2 k ⊕ LC.Lab2 k)),
                      (ordPairOp false B * ordSignProj k false f) c' c =
                      ∑ p' : TC.Dat k × TC.Dat k, ∑ p : TC.Dat k × TC.Dat k,
                        if c' = some (Sum.inl (.ord f p'.1 p'.2)) ∧
                            c = some (Sum.inl (.ord f p.1 p.2)) then B p' p else 0 := by
                    intro c' c
                    rw [Matrix.mul_apply, Finset.sum_eq_single c]
                    · simp only [ordSignProj, Matrix.diagonal_apply_eq, ordPairOp_apply]
                      cases hc' : ordPart c' with
                      | none =>
                        simp; symm; refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => ?_
                        split_ifs with h1'
                        · rw [h1'.1] at hc'; simp [ordPart] at hc'
                        · rfl
                      | some q' =>
                        rcases q' with ⟨s', f', u', v'⟩
                        cases hc : ordPart c with
                        | none =>
                          simp; symm; refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => ?_
                          split_ifs with h1'
                          · rw [h1'.2] at hc; simp [ordPart] at hc
                          · rfl
                        | some q =>
                          rcases q with ⟨s, f₀, u, v⟩
                          by_cases hmatch : s' = false ∧ s = false ∧ f' = f ∧ f₀ = f
                          · rcases hmatch with ⟨hs', hs0, hf', hf0⟩
                            have hc'_eq : c' = some (Sum.inl (.ord f u' v')) := by
                              rw [hs', hf'] at hc'
                              cases c' with
                              | none => simp [ordPart] at hc'
                              | some l =>
                                cases l with
                                | inl a' => cases a' <;> simp [ordPart] at hc' ⊢; exact ⟨hc'.1, hc'.2.1, hc'.2.2⟩
                                | inr a' => cases a' <;> simp [ordPart] at hc'
                            have hc_eq : c = some (Sum.inl (.ord f u v)) := by
                              rw [hs0, hf0] at hc
                              cases c with
                              | none => simp [ordPart] at hc
                              | some l =>
                                cases l with
                                | inl a' => cases a' <;> simp [ordPart] at hc ⊢; exact ⟨hc.1, hc.2.1, hc.2.2⟩
                                | inr a' => cases a' <;> simp [ordPart] at hc
                            subst hc'_eq; subst hc_eq
                            rw [hs', hs0, hf', hf0]
                            rw [Finset.sum_eq_single (u', v')]
                            · rw [Finset.sum_eq_single (u, v)]
                              · simp
                              · intro q _ hq; simp [show ¬(u = q.1 ∧ v = q.2) from fun ⟨h1', h2'⟩ => hq (Prod.ext h1'.symm h2'.symm)]
                              · intro h; exact absurd (Finset.mem_univ _) h
                            · intro q' _ hq'
                              refine Finset.sum_eq_zero fun q _ => ?_
                              simp [show ¬(u' = q'.1 ∧ v' = q'.2) from fun ⟨h1', h2'⟩ => hq' (Prod.ext h1'.symm h2'.symm)]
                            · intro h; exact absurd (Finset.mem_univ _) h
                          · have hlhs : (if s' = false ∧ s = false ∧ f' = f₀ then B (u', v') (u, v) else 0) *
                                (if s = false ∧ f₀ = f then (1 : ℂ) else 0) = 0 := by
                              split_ifs with h1' h2'
                              · exact absurd ⟨h1'.1, h1'.2.1, h1'.2.2.trans h2'.2, h2'.2⟩ hmatch
                              · exact mul_zero _
                              · exact zero_mul _
                              · exact zero_mul _
                            rw [hlhs]; symm
                            refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun p _ => ?_
                            split_ifs with h1'
                            · have := congrArg ordPart h1'.1; have := congrArg ordPart h1'.2
                              simp [ordPart, hc', hc] at *; grind
                            · rfl
                    · intro d _ hd; simp [ordSignProj, Matrix.diagonal_apply_ne _ hd]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hemb, Finset.sum_mul,
                    pairState, Matrix.of_apply, sideLab]
                  trans ∑ p' : TC.Dat k × TC.Dat k, ∑ p : TC.Dat k × TC.Dat k,
                      B p' p * regState i w' (some (Sum.inl (.ord f p.1 p.2)))
                        (some (Sum.inl (.ord f p'.1 p'.2)))
                  · calc ∑ c' : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
                            ∑ p' : TC.Dat k × TC.Dat k, ∑ p : TC.Dat k × TC.Dat k,
                              (if c' = some (Sum.inl (.ord f p'.1 p'.2)) ∧
                                  c = some (Sum.inl (.ord f p.1 p.2)) then B p' p else 0) *
                                regState i w' c c'
                        = ∑ c' : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∑ p' : TC.Dat k × TC.Dat k,
                            ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∑ p : TC.Dat k × TC.Dat k, _ :=
                          Finset.sum_congr rfl fun c' _ => Finset.sum_comm
                      _ = ∑ p' : TC.Dat k × TC.Dat k, ∑ c' : Option (LC.Lab2 k ⊕ LC.Lab2 k),
                            ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∑ p : TC.Dat k × TC.Dat k, _ :=
                          Finset.sum_comm
                      _ = ∑ p' : TC.Dat k × TC.Dat k, ∑ c' : Option (LC.Lab2 k ⊕ LC.Lab2 k),
                            ∑ p : TC.Dat k × TC.Dat k, ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k), _ :=
                          Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun c' _ => Finset.sum_comm
                      _ = ∑ p' : TC.Dat k × TC.Dat k, ∑ p : TC.Dat k × TC.Dat k,
                            ∑ c' : Option (LC.Lab2 k ⊕ LC.Lab2 k), ∑ c : Option (LC.Lab2 k ⊕ LC.Lab2 k), _ :=
                          Finset.sum_congr rfl fun p' _ => Finset.sum_comm
                      _ = _ := by
                          refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => ?_
                          rw [Finset.sum_eq_single (some (Sum.inl (.ord f p'.1 p'.2)))]
                          · rw [Finset.sum_eq_single (some (Sum.inl (.ord f p.1 p.2)))]
                            · simp
                            · intro c _ hc; simp [hc]
                            · intro h; exact absurd (Finset.mem_univ _) h
                          · intro c' _ hc'
                            refine Finset.sum_eq_zero fun c _ => by simp [hc']
                          · intro h; exact absurd (Finset.mem_univ _) h
                  · refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => ?_
                    congr 1; simp [hpat]
                have henv_sub : ∀ (M N : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))),
                    envRegOp (X := Fin D × P.Mem) (R := R) i (M - N) =
                      envRegOp i M - envRegOp i N := fun M N => by
                  rw [sub_eq_add_neg, envRegOp_add, show -N = (-1 : ℂ) • N by simp,
                    envRegOp_smul, neg_one_smul, sub_eq_add_neg]
                rw [hsplit, henv_sub, Matrix.sub_mulVec, dotProduct_sub, htr_f, htr_f,
                  bs.hA_slot i hpat,
                  pairState_A P S hp.2 H Y θ 0 hpat hu 0,
                  pairState_A P S hp.2 H Y θ 0 hpat hu 1, sub_self]
              have hTw : T *ᵥ w = bs.slotOps i *ᵥ (T *ᵥ v) := by
                rw [Matrix.mulVec_mulVec, hT_comm.eq, ← Matrix.mulVec_mulVec]
              rw [hTw]; set x := T *ᵥ v
              have hpol : (4 : ℂ) * (star (bs.slotOps i *ᵥ x) ⬝ᵥ
                    (envRegOp i (ordPairOp false B * ordSignOp k) *ᵥ (bs.slotOps i *ᵥ v))) =
                  ∑ α : Fin 4, Complex.I ^ (α : ℕ) *
                    (star (bs.slotOps i *ᵥ (v + (Complex.I ^ (α : ℕ)) • x)) ⬝ᵥ
                      (envRegOp i (ordPairOp false B * ordSignOp k) *ᵥ
                        (bs.slotOps i *ᵥ (v + (Complex.I ^ (α : ℕ)) • x)))) := by
                rw [Fin.sum_univ_four]
                have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
                have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
                have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
                have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
                have hI0 : Complex.I ^ (0 : ℕ) = 1 := pow_zero _
                have hI1 : Complex.I ^ (1 : ℕ) = Complex.I := pow_one _
                have hI2 : Complex.I ^ (2 : ℕ) = -1 := Complex.I_sq
                have hI3 : Complex.I ^ (3 : ℕ) = -Complex.I := by
                  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq, neg_one_mul]
                simp only [h0, h1, h2, h3, hI0, hI1, hI2, hI3,
                  Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul,
                  add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
                  smul_eq_mul, Complex.star_def, map_neg, map_one, Complex.conj_I,
                  one_mul, neg_mul, mul_neg, mul_one]
                ring_nf; simp only [Complex.I_sq]; ring
              have h0 : (4 : ℂ) * (star (bs.slotOps i *ᵥ x) ⬝ᵥ
                    (envRegOp i (ordPairOp false B * ordSignOp k) *ᵥ (bs.slotOps i *ᵥ v))) = 0 := by
                rw [hpol]
                refine Finset.sum_eq_zero fun α _ => ?_
                rw [hdiag _ (fun ω hω => by simp [hTv_blank ω hω, hv_blank ω hω]), mul_zero]
              exact (mul_eq_zero.1 h0).resolve_left (by norm_num)
            have hcross : (star (Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁ *ᵥ
                  (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
                    genRecHistory P bs des ψ r₁ (s + 1))) ⬝ᵥ
                (Δ *ᵥ (envRegOp (X := Fin D × P.Mem) (R := R) t (ordPairOp (P.pattern t) 1) *ᵥ
                    genRecHistory P bs des ψ r₁ (s + 1)))).re = 0 := by
              have hhist : genRecHistory P bs des ψ r₁ (s + 1) =
                  LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                    (envRegOp i (regKraus des none) *ᵥ (bs.slotOps i *ᵥ genRecHistory P bs des ψ r₁ s)) := by
                have hk : (sampleDevice P.L des).kraus i r₁ (r₁ i) = regKraus des none := by
                  rw [hri]; rfl
                rw [genRecHistory, genDevHistory, LC.historyWith_succ P _ ψ hsL, genDevSlot]
                simp only [Matrix.mulVec_mulVec]
                change (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *
                    (envRegOp i ((sampleDevice P.L des).kraus i r₁ (r₁ i)) * bs.slotOps i)) *ᵥ
                    genRecHistory P bs des ψ r₁ s = _
                rw [hk]
              rw [hhist]
              have hF_mid := hFpart_lift TC.Lens.empty TC.Lens.empty TC.Lens.Lawful.empty
                TC.Lens.Lawful.empty (P.mid i) s r₁
              have hΔ_mid := hΔ_lift (P.mid i)
              have ho_mid := envRegOp_commute_midOp P R t i (ordPairOp (k := k) (P.pattern t) 1)
              have ho_K := envRegOp_commute (X := Fin D × P.Mem) (R := R) (ne_of_lt hti)
                (ordPairOp (P.pattern t) 1) (regKraus des none)
              have ho_slot := (bs.slotOps_comm_env P i t (ne_of_lt hti) (ordPairOp (P.pattern t) 1)).symm
              have hF_K := hFpart_comm_env s i le_rfl (ne_of_lt hti) r₁ (regKraus des none)
              have hvec : envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ
                    (LC.midOp P R _ _ i *ᵥ (envRegOp i (regKraus des none) *ᵥ (bs.slotOps i *ᵥ genRecHistory P bs des ψ r₁ s))) =
                  LC.midOp P R _ _ i *ᵥ (envRegOp i (regKraus des none) *ᵥ w) := by
                simp only [Matrix.mulVec_mulVec, w, v]; congr 1
                calc envRegOp t (ordPairOp (P.pattern t) 1) *
                      (LC.midOp P R _ _ i * (envRegOp i (regKraus des none) * bs.slotOps i))
                    = (envRegOp t (ordPairOp (P.pattern t) 1) * LC.midOp P R _ _ i) *
                        (envRegOp i (regKraus des none) * bs.slotOps i) := by simp only [Matrix.mul_assoc]
                  _ = LC.midOp P R _ _ i * ((envRegOp t (ordPairOp (P.pattern t) 1) *
                        envRegOp i (regKraus des none)) * bs.slotOps i) := by
                      rw [ho_mid.eq]; simp only [Matrix.mul_assoc]
                  _ = LC.midOp P R _ _ i * (envRegOp i (regKraus des none) *
                        (envRegOp t (ordPairOp (P.pattern t) 1) * bs.slotOps i)) := by
                      rw [ho_K.eq]; simp only [Matrix.mul_assoc]
                  _ = LC.midOp P R _ _ i * (envRegOp i (regKraus des none) *
                        (bs.slotOps i * envRegOp t (ordPairOp (P.pattern t) 1))) := by
                      rw [ho_slot.eq]
                  _ = _ := by simp only [Matrix.mul_assoc]
              have hmid_drop : ∀ x y : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
                  star (LC.midOp P R _ _ i *ᵥ x) ⬝ᵥ (LC.midOp P R _ _ i *ᵥ y) = star x ⬝ᵥ y := by
                intro x y
                have hu : (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i)ᴴ *
                    LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i = 1 := by
                  rw [LC.midOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
                    (P.mid_unitary i).1, Matrix.one_kronecker_one]
                rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu,
                  Matrix.vecMul_one]
              have hF_pull : ∀ v, Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁ *ᵥ
                    (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ v) =
                  LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ
                    (Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁ *ᵥ v) := fun v => by
                rw [Matrix.mulVec_mulVec, LC.midOp, hF_mid.symm, ← LC.midOp, ← Matrix.mulVec_mulVec]
              have hΔ_pull : ∀ v, Δ *ᵥ (LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ v) =
                  LC.midOp P R (LC.Lab2 k) (LC.Lab2 k) i *ᵥ (Δ *ᵥ v) := fun v => by
                rw [Matrix.mulVec_mulVec, LC.midOp, hΔ_mid.symm, ← LC.midOp, ← Matrix.mulVec_mulVec]
              rw [hvec, hF_pull, hΔ_pull, hmid_drop]
              have hinner_zero : star (Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁ *ᵥ
                    (envRegOp i (regKraus des none) *ᵥ w)) ⬝ᵥ
                  (Δ *ᵥ (envRegOp i (regKraus des none) *ᵥ w)) = 0 := by
                have hΔ_exp : Δ = ((2 : ℂ) * (4 ^ k : ℂ)⁻¹ * (4 ^ k : ℂ)⁻¹) •
                    ∑ H' : LC.PIdx k, ∑ M' : LC.PIdx k,
                      if H' = 0 then 0 else
                        (ℛ₀.op1 .ref (LC.pauli H') * ℛ₀.op1 (.slotOut t) (LC.pauli M')ᵀ) *
                          envRegOp i (ordPairOp false
                            (Ui des P.pattern a i r₁ (LC.pauli H')ᵀ ⊗ₖ
                              Ds des P.pattern a i r₁ (LC.pauli M')) * ordSignOp k) := by
                  dsimp only [Δ]
                  rw [Ji_eq_pauli_sum ℛ₀ des P.pattern a i r₁ (by simp),
                    sampleE_eq_pauli_sum ℛ₀ (by simp [ne_of_gt hti])]
                  simp_rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_sum,
                    Matrix.sum_mul]
                  rw [show ((2 : ℂ) * ((4 ^ k : ℂ)⁻¹ * (4 ^ k : ℂ)⁻¹)) =
                      (2 : ℂ) * (4 ^ k : ℂ)⁻¹ * (4 ^ k : ℂ)⁻¹ by ring]
                  congr 1
                  have hrhs : ∑ H' : LC.PIdx k, ∑ M' : LC.PIdx k,
                      (if H' = 0 then (0 : CMatrix _) else
                        (ℛ₀.op1 .ref (LC.pauli H') * ℛ₀.op1 (.slotOut t) (LC.pauli M')ᵀ) *
                          envRegOp i (ordPairOp false
                            (Ui des P.pattern a i r₁ (LC.pauli H')ᵀ ⊗ₖ
                              Ds des P.pattern a i r₁ (LC.pauli M')) * ordSignOp k)) =
                    ∑ H' ∈ Finset.univ.erase (0 : LC.PIdx k), ∑ M' : LC.PIdx k,
                      (ℛ₀.op1 .ref (LC.pauli H') * ℛ₀.op1 (.slotOut t) (LC.pauli M')ᵀ) *
                        envRegOp i (ordPairOp false
                          (Ui des P.pattern a i r₁ (LC.pauli H')ᵀ ⊗ₖ
                            Ds des P.pattern a i r₁ (LC.pauli M')) * ordSignOp k) := by
                    symm
                    calc ∑ H' ∈ Finset.univ.erase (0 : LC.PIdx k), ∑ M' : LC.PIdx k,
                            (ℛ₀.op1 .ref (LC.pauli H') * ℛ₀.op1 (.slotOut t) (LC.pauli M')ᵀ) *
                              envRegOp i (ordPairOp false
                                (Ui des P.pattern a i r₁ (LC.pauli H')ᵀ ⊗ₖ
                                  Ds des P.pattern a i r₁ (LC.pauli M')) * ordSignOp k)
                        = ∑ H' ∈ Finset.univ.erase (0 : LC.PIdx k), ∑ M' : LC.PIdx k,
                            (if H' = 0 then (0 : CMatrix _) else
                              (ℛ₀.op1 .ref (LC.pauli H') * ℛ₀.op1 (.slotOut t) (LC.pauli M')ᵀ) *
                                envRegOp i (ordPairOp false
                                  (Ui des P.pattern a i r₁ (LC.pauli H')ᵀ ⊗ₖ
                                    Ds des P.pattern a i r₁ (LC.pauli M')) * ordSignOp k)) :=
                          Finset.sum_congr rfl fun H' hH' => Finset.sum_congr rfl fun M' _ => by
                            rw [if_neg (Finset.ne_of_mem_erase hH')]
                      _ = _ := Finset.sum_subset (Finset.erase_subset _ _) fun H' _ hH' => by
                          have h0' : H' = 0 := by
                            simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using hH'
                          subst h0'; simp
                  rw [Finset.sum_comm, hrhs]
                  refine Finset.sum_congr rfl fun H' _ => Finset.sum_congr rfl fun M' _ => ?_
                  exact term_rearrange_slot P rL hrL i t hti
                    (LC.pauli H') (Ui des P.pattern a i r₁ (LC.pauli H')ᵀ)
                    (Ds des P.pattern a i r₁ (LC.pauli M')) (LC.pauli M')ᵀ
                rw [hΔ_exp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
                have hmv : (∑ H' : LC.PIdx k, ∑ M' : LC.PIdx k, if H' = 0 then 0 else
                        (ℛ₀.op1 .ref (LC.pauli H') * ℛ₀.op1 (.slotOut t) (LC.pauli M')ᵀ) *
                          envRegOp i (ordPairOp false
                            (Ui des P.pattern a i r₁ (LC.pauli H')ᵀ ⊗ₖ
                              Ds des P.pattern a i r₁ (LC.pauli M')) * ordSignOp k)) *ᵥ
                      (envRegOp i (regKraus des none) *ᵥ w) =
                    ∑ H' : LC.PIdx k, (∑ M' : LC.PIdx k, if H' = 0 then 0 else
                        (ℛ₀.op1 .ref (LC.pauli H') * ℛ₀.op1 (.slotOut t) (LC.pauli M')ᵀ) *
                          envRegOp i (ordPairOp false
                            (Ui des P.pattern a i r₁ (LC.pauli H')ᵀ ⊗ₖ
                              Ds des P.pattern a i r₁ (LC.pauli M')) * ordSignOp k)) *ᵥ
                      (envRegOp i (regKraus des none) *ᵥ w) := Matrix.sum_mulVec _ _ _
                rw [hmv, dotProduct_sum]
                suffices hsum : ∑ H' : LC.PIdx k,
                    star (Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁ *ᵥ (envRegOp i (regKraus des none) *ᵥ w)) ⬝ᵥ
                      ((∑ M' : LC.PIdx k, if H' = 0 then 0 else
                        (ℛ₀.op1 .ref (LC.pauli H') * ℛ₀.op1 (.slotOut t) (LC.pauli M')ᵀ) *
                          envRegOp i (ordPairOp false
                            (Ui des P.pattern a i r₁ (LC.pauli H')ᵀ ⊗ₖ
                              Ds des P.pattern a i r₁ (LC.pauli M')) * ordSignOp k)) *ᵥ
                        (envRegOp i (regKraus des none) *ᵥ w)) = 0 by rw [hsum, mul_zero]
                refine Finset.sum_eq_zero fun H' _ => ?_
                simp_rw [Matrix.sum_mulVec, dotProduct_sum]
                refine Finset.sum_eq_zero fun M' _ => ?_
                split_ifs with h0'
                · simp
                · set B := Ui des P.pattern a i r₁ (LC.pauli H')ᵀ ⊗ₖ Ds des P.pattern a i r₁ (LC.pauli M')
                  set Q := ℛ₀.op1 .ref (LC.pauli H') * ℛ₀.op1 (.slotOut t) (LC.pauli M')ᵀ
                  have hK_comm_Q : Commute (envRegOp (X := Fin D × P.Mem) (R := R) i (regKraus des none)) Q :=
                    (commute_op1_envRegOp_of_ne_cfg P rL hrL TC.Lens.empty TC.Lens.Lawful.empty
                      (by simp) (LC.pauli H') _).symm.mul_right
                      (commute_op1_envRegOp_of_ne_cfg P rL hrL TC.Lens.empty TC.Lens.Lawful.empty
                        (by simp [ne_of_lt hti]) (LC.pauli M')ᵀ _).symm
                  have hK_herm : (regKraus des none)ᴴ = regKraus des none := by
                    rw [regKraus, Matrix.diagonal_conjTranspose]; congr 1; funext c
                    split_ifs with h <;> simp [h]
                  have hK_mid : regKraus des none * (ordPairOp false B * ordSignOp k) * regKraus des none =
                      ((2 : ℂ)⁻¹) • (ordPairOp false B * ordSignOp k) := by
                    set A := ordPairOp false B * ordSignOp k
                    have hA_none_l : ∀ c' c, ordPart c' = none → A c' c = 0 := fun c' c hc' => by
                      dsimp only [A]; rw [Matrix.mul_apply]
                      exact Finset.sum_eq_zero fun j _ => by simp [ordPairOp_apply, hc']
                    have hA_none_r : ∀ c' c, ordPart c = none → A c' c = 0 := fun c' c hc => by
                      dsimp only [A]; rw [Matrix.mul_apply]
                      refine Finset.sum_eq_zero fun j _ => ?_
                      by_cases hjc : j = c
                      · subst hjc; simp [ordPairOp_apply, hc]
                      · simp [ordSignOp, Matrix.diagonal_apply_ne _ hjc]
                    ext c' c
                    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, regKraus,
                      Matrix.diagonal_apply]
                    rw [Finset.sum_eq_single c]
                    · simp only [↓reduceIte, Finset.sum_eq_single c']
                      · cases hc' : ordPart c' with
                        | none => simp [hA_none_l c' c hc']
                        | some p' =>
                          cases hc : ordPart c with
                          | none => simp [hA_none_r c' c hc]
                          | some p =>
                            simp only [hc', hc, Option.isSome_some, ↓reduceIte]
                            have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
                              rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
                            simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
                            rw [mul_assoc, mul_comm (A c' c) _, ← mul_assoc, hsq2]
                    · intro d _ hd; simp [hd]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  have hF_K' : Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁ *ᵥ
                        (envRegOp i (regKraus des none) *ᵥ w) =
                      envRegOp i (regKraus des none) *ᵥ (Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁ *ᵥ w) := by
                    rw [Matrix.mulVec_mulVec, hF_K.eq, ← Matrix.mulVec_mulVec]
                  rw [hF_K', Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
                    Matrix.mulVec_mulVec]
                  have hmat_eq : (envRegOp i (regKraus des none))ᴴ *
                      (Q * envRegOp i (ordPairOp false B * ordSignOp k) * envRegOp i (regKraus des none)) =
                      (2 : ℂ)⁻¹ • (Q * envRegOp i (ordPairOp false B * ordSignOp k)) := by
                    rw [envRegOp_conjTranspose, hK_herm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
                      hK_comm_Q.eq, Matrix.mul_assoc Q, Matrix.mul_assoc Q,
                      ← envRegOp_mul, ← envRegOp_mul, hK_mid, envRegOp_smul, Matrix.mul_smul]
                  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec w,
                    Matrix.mul_assoc (envRegOp i (regKraus des none))ᴴ, hmat_eq,
                    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
                    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec w,
                    show star (Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁ *ᵥ (bs.slotOps i *ᵥ v)) ⬝ᵥ
                        (Q *ᵥ (envRegOp i (ordPairOp false B * ordSignOp k) *ᵥ w)) =
                      star ((Qᴴ * Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁) *ᵥ w) ⬝ᵥ
                        (envRegOp i (ordPairOp false B * ordSignOp k) *ᵥ w) by
                      set F : CMatrix (TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
                        Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁
                      set y := envRegOp (X := Fin D × P.Mem) (R := R) i
                        (ordPairOp false B * ordSignOp k) *ᵥ w
                      calc star (F *ᵥ (bs.slotOps i *ᵥ v)) ⬝ᵥ (Q *ᵥ y)
                          = star (F *ᵥ w) ⬝ᵥ (Q *ᵥ y) := rfl
                        _ = (star w ᵥ* Fᴴ) ⬝ᵥ (Q *ᵥ y) := by rw [Matrix.star_mulVec]
                        _ = star w ⬝ᵥ (Fᴴ *ᵥ (Q *ᵥ y)) := (Matrix.dotProduct_mulVec _ _ _).symm
                        _ = star w ⬝ᵥ ((Fᴴ * Q) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
                        _ = star w ⬝ᵥ ((Qᴴ * F)ᴴ *ᵥ y) := by
                              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
                        _ = (star w ᵥ* (Qᴴ * F)ᴴ) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
                        _ = star ((Qᴴ * F) *ᵥ w) ⬝ᵥ y := by rw [← Matrix.star_mulVec]]
                  set Tmat : CMatrix (TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
                    Qᴴ * Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁
                  have hT_comm : Commute Tmat (bs.slotOps i) := by
                    have hQ_comm : Commute Q (bs.slotOps i) :=
                      (commute_op1_slotOps_cfg P rL hrL S H Y θ bs i (Or.inl rfl) _).mul_left
                        (commute_op1_slotOps_cfg P rL hrL S H Y θ bs i (Or.inr ⟨t, ne_of_lt hti, Or.inr rfl⟩) _)
                    have hQh_comm : Commute Qᴴ (bs.slotOps i) := by
                      dsimp only [Q]
                      rw [Matrix.conjTranspose_mul, ℛ₀.op1_conjTranspose, ℛ₀.op1_conjTranspose]
                      exact (commute_op1_slotOps_cfg P rL hrL S H Y θ bs i
                        (Or.inr ⟨t, ne_of_lt hti, Or.inr rfl⟩) _).mul_left
                        (commute_op1_slotOps_cfg P rL hrL S H Y θ bs i (Or.inl rfl) _)
                    exact hQh_comm.mul_left (hFpart_comm_slot s i le_rfl (ne_of_lt hti) r₁)
                  have hT_i : ∀ ω ω' : TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                      ω'.2.2 i ≠ ω.2.2 i → Tmat ω' ω = 0 := by
                    intro ω ω' hne
                    have hcomm_proj : ∀ c : Option (LC.Lab2 k ⊕ LC.Lab2 k),
                        Commute Tmat
                          (envRegOp (X := Fin D × P.Mem) (R := R) i (Matrix.single c c 1)) := fun c => by
                      have hQh_c : Commute Qᴴ (envRegOp (X := Fin D × P.Mem) (R := R) i (Matrix.single c c 1)) := by
                        dsimp only [Q]
                        rw [Matrix.conjTranspose_mul, ℛ₀.op1_conjTranspose, ℛ₀.op1_conjTranspose]
                        exact (commute_op1_envRegOp_of_ne_cfg P rL hrL TC.Lens.empty TC.Lens.Lawful.empty
                          (by simp [ne_of_lt hti]) _ _).mul_left
                          (commute_op1_envRegOp_of_ne_cfg P rL hrL TC.Lens.empty TC.Lens.Lawful.empty
                            (by simp) _ _)
                      exact hQh_c.mul_left (hFpart_comm_env s i le_rfl (ne_of_lt hti) r₁ _)
                    have hent := congrFun (congrFun (hcomm_proj (ω'.2.2 i)).eq ω') ω
                    rw [Matrix.mul_apply, Matrix.mul_apply] at hent
                    simp only [envRegOp_apply] at hent
                    have hL' : ∑ ω₁ : TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                          Tmat ω' ω₁ *
                          (if ω₁.1 = ω.1 ∧ ω₁.2.1 = ω.2.1 ∧ Function.update ω₁.2.2 i none = Function.update ω.2.2 i none
                           then Matrix.single (ω'.2.2 i) (ω'.2.2 i) 1 (ω₁.2.2 i) (ω.2.2 i) else 0) = 0 :=
                      Finset.sum_eq_zero fun ω₁ _ => by
                        split_ifs with h1'
                        · simp [Matrix.single_apply, hne]
                        · simp
                    have hR' : ∑ ω₁ : TC.Cfg (Fin D × P.Mem) R P.L (LC.Lab2 k ⊕ LC.Lab2 k),
                          (if ω'.1 = ω₁.1 ∧ ω'.2.1 = ω₁.2.1 ∧ Function.update ω'.2.2 i none = Function.update ω₁.2.2 i none
                            then Matrix.single (ω'.2.2 i) (ω'.2.2 i) 1 (ω'.2.2 i) (ω₁.2.2 i) else 0) *
                          Tmat ω₁ ω =
                        Tmat ω' ω := by
                      rw [Finset.sum_eq_single ω']
                      · simp [Matrix.single_apply]
                      · intro ω₁ _ hne₁
                        split_ifs with h1'
                        · by_cases hs : ω'.2.2 i = ω₁.2.2 i
                          · exfalso; apply hne₁
                            rcases ω' with ⟨a1, b1, c1⟩; rcases ω₁ with ⟨a2, b2, c2⟩
                            dsimp only at h1' hs; obtain ⟨rfl, rfl, hf⟩ := h1'
                            congr 2; funext j; by_cases hj : j = i
                            · subst hj; exact hs.symm
                            · have := congrFun hf j; simp [hj] at this; exact this.symm
                          · simp [Matrix.single_apply, hs]
                        · simp
                      · intro h; exact absurd (Finset.mem_univ _) h
                    rw [hL', hR'] at hent; exact hent.symm
                  rw [hA_eq Tmat B hT_comm hT_i, mul_zero]
              rw [hinner_zero, Complex.zero_re]
            rw [hstep_eq, Matrix.add_mulVec]
            set x := Fpart TC.Lens.empty TC.Lens.Lawful.empty s r₁ *ᵥ
              (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ genRecHistory P bs des ψ r₁ (s + 1))
            set y := Δ *ᵥ (envRegOp t (ordPairOp (P.pattern t) 1) *ᵥ genRecHistory P bs des ψ r₁ (s + 1))
            have hpyth_gen : ∀ u v : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
                ∑ ω, ‖(u + v) ω‖ ^ 2 =
                  ∑ ω, ‖u ω‖ ^ 2 + ∑ ω, ‖v ω‖ ^ 2 + 2 * (star u ⬝ᵥ v).re := fun u v => by
              have hsq : ∀ w' : LC.Omega P R (LC.Lab2 k) (LC.Lab2 k) → ℂ,
                  ∑ ω, ‖w' ω‖ ^ 2 = (star w' ⬝ᵥ w').re := fun w' => by
                simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
                  Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]
              rw [hsq, hsq, hsq, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
                Complex.add_re, Complex.add_re, Complex.add_re]
              have hconj : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
                have hc : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
                  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
                    Complex.conj_conj, mul_comm]
                have := congrArg Complex.re hc
                rw [Complex.star_def, Complex.conj_re] at this; exact this.symm
              linarith
            have hpyth := hpyth_gen x y
            rw [hpyth, hcross, mul_zero, add_zero]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          · refine le_of_eq ?_
            congr 1; funext ω; congr 1
            have hfilt : Finset.univ.filter (fun u : Fin P.L =>
                P.pattern u = false ∧ (u : ℕ) < s + 1 ∧ r₁ u = none) =
              Finset.univ.filter (fun u : Fin P.L =>
                P.pattern u = false ∧ (u : ℕ) < s ∧ r₁ u = none) := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hp', hlt', hru⟩
                refine ⟨hp', ?_, hru⟩
                rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt') with h | h
                · exact h
                · have hui : u = i := Fin.ext h
                  exact absurd (hui ▸ hru) hri
              · rintro ⟨hp', hlt', hru⟩; exact ⟨hp', Nat.lt_succ_of_lt hlt', hru⟩
            simp only [Fpart, hfilt]
        · refine Finset.sum_le_sum fun r _ => le_of_eq ?_
          congr 1; funext ω; congr 1
          have hfilt : Finset.univ.filter (fun u : Fin P.L =>
              P.pattern u = false ∧ (u : ℕ) < s + 1 ∧ r u = none) =
            Finset.univ.filter (fun u : Fin P.L =>
              P.pattern u = false ∧ (u : ℕ) < s ∧ r u = none) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine and_congr_right fun hup => and_congr_left fun _ => ?_
            constructor
            · intro hlt'
              rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt') with h | h
              · exact h
              · have : u = i := Fin.ext h; subst this; rw [hpat] at hup; cases hup
            · exact Nat.lt_succ_of_lt
          simp only [Fpart, hfilt]
  have h1 : ∀ r, Fpart oL hoL t r = FtSample P R oL rL hoL hrL des a t r := fun r => rfl
  have h2 : ∀ r, Fpart oL hoL P.L r = FYSample P R oL rL hoL hrL des a (.slotOut t) r := by
    intro r
    simp only [Fpart, FYSample, FYCfg, Fin.isLt, true_and]
  simpa only [h1, h2] using hmono P.L t.isLt.le le_rfl

private theorem integral_gaussBra_kron_mulVec {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Z] [DecidableEq Z] (m : ℕ) (M : Matrix Z Z ℂ) {F : (ι → ℂ) → ℂ}
    (hF : GaussTsIntegrable m F) (ψ : Z × TensorPowerProfile ι m → ℂ) :
    ∫ g : ι → ℂ, F g * (star (gaussBra m g *ᵥ ψ) ⬝ᵥ (M *ᵥ (gaussBra m g *ᵥ ψ)))
      ∂cgaussPi ι =
    star ψ ⬝ᵥ ((M ⊗ₖ gaussTs m F) *ᵥ ψ) := by
  have hpt : ∀ g : ι → ℂ,
      F g * (star (gaussBra m g *ᵥ ψ) ⬝ᵥ (M *ᵥ (gaussBra m g *ᵥ ψ))) =
      ∑ i : Z × TensorPowerProfile ι m, ∑ j : Z × TensorPowerProfile ι m,
        star (ψ i) * ψ j * M i.1 j.1 *
          (F g * (gaussQ m g i.2 * starRingEnd ℂ (gaussQ m g j.2))) := by
    intro g
    have h1 : star (gaussBra m g *ᵥ ψ) ⬝ᵥ (M *ᵥ (gaussBra m g *ᵥ ψ)) =
        star ψ ⬝ᵥ (((gaussBra (Z := Z) m g)ᴴ * M * gaussBra (Z := Z) m g) *ᵥ ψ) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hentry : ((gaussBra (Z := Z) m g)ᴴ * M * gaussBra (Z := Z) m g) i j =
        M i.1 j.1 * (gaussQ m g i.2 * starRingEnd ℂ (gaussQ m g j.2)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j.1]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i.1]
        · simp only [Matrix.conjTranspose_apply, gaussBra, Matrix.of_apply, ↓reduceIte,
            Complex.star_def, Complex.conj_conj]
          ring
        · intro z _ hz
          simp only [Matrix.conjTranspose_apply, gaussBra, Matrix.of_apply, if_neg hz, star_zero,
            zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz
        simp only [gaussBra, Matrix.of_apply, if_neg hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hentry]; ring
  simp_rw [hpt]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (hF i.2 j.2).const_mul _]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, Matrix.kroneckerMap_apply,
    gaussTs, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => (hF i.2 j.2).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; ring

private theorem FYExt_decomp (a : ℝ) (r : SampleSeq P.L des) :
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let Fb (i l : TC.Dat k) : CMatrix (LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)) :=
      (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ •
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          (2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
            ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Matrix.single i l 1 *
              Rv des P.pattern a s r))
    FYExt P R oL rL hoL hrL des a r =
      ∑ i : TC.Dat k, ∑ l : TC.Dat k, Matrix.single i l (1 : ℂ) ⊗ₖ Fb i l ∧
    ∀ addr : TC.Addr P.L,
      (∀ s : Fin P.L, P.pattern s = false → addr ≠ .slotIn s ∧ addr ≠ .slotOut s) →
      addr ≠ .ref →
      FYSample P R oL rL hoL hrL des a addr r =
        ∑ i : TC.Dat k, ∑ l : TC.Dat k, ℛ.op1 addr (Matrix.single i l 1) * Fb i l := by
  intro ℛ Fb
  have hord_eq : ∀ s : Fin P.L,
      envRegOp (X := Out × P.Junk) (R := R) s (ordPairOp (P.pattern s) 1) = ordSideOp P R k s :=
    fun _ => rfl
  constructor
  · dsimp only [FYExt, Fb]
    have hkron_sum : ∀ {α β ι' : Type} (s : Finset ι')
        (A : Matrix α α ℂ) (B : ι' → Matrix β β ℂ),
        A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ₖ B i) := fun s A B => by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    have hkron_smul : ∀ {α β : Type} (c : ℂ) (A : Matrix α α ℂ) (B : Matrix β β ℂ),
        A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := fun c A B => by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
    ext ⟨i₁, ω₁⟩ ⟨i₂, ω₂⟩
    simp only [bellExt_eq_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← ℛ.op1_mul, Matrix.mul_assoc,
      hkron_sum, hkron_smul, Finset.smul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Finset.mul_sum]
    calc ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          ∑ i : TC.Dat k, ∑ l : TC.Dat k, _
        = ∑ i : TC.Dat k,
          ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          ∑ l : TC.Dat k, _ := Finset.sum_comm
      _ = ∑ i : TC.Dat k, ∑ l : TC.Dat k,
          ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none), _ :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun s _ => by
            dsimp only [ℛ]
            rw [← TC.Regs.op1_mul, ← TC.Regs.op1_mul,
              show Rv des P.pattern a s r * (Matrix.single i l (1 : ℂ) * Rv des P.pattern a s r) =
                Rv des P.pattern a s r * Matrix.single i l (1 : ℂ) * Rv des P.pattern a s r from
                  (Matrix.mul_assoc _ _ _).symm]
            ring
  · intro addr haddr href
    dsimp only [FYSample, FYCfg, Fb]
    have hbell : ∀ s : Fin P.L, P.pattern s = false →
        sampleE ℛ (.slotOut s) addr (Cv des P.pattern a s r) =
          (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ∑ i : TC.Dat k, ∑ l : TC.Dat k,
            ℛ.op1 addr (Matrix.single i l 1) *
              ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Matrix.single i l 1 *
                Rv des P.pattern a s r) := by
      intro s hs
      have hne : TC.Addr.slotOut s ≠ addr := (haddr s hs).2.symm
      have hbp : LC.bellProj (TC.Dat k) = (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ •
          ∑ i : TC.Dat k, ∑ l : TC.Dat k,
            Matrix.single i l (1 : ℂ) ⊗ₖ Matrix.single i l (1 : ℂ) := by
        ext ⟨x1, x2⟩ ⟨z1, z2⟩
        rw [LC.bellProj_apply, TC.card_dat, Nat.cast_pow, Nat.cast_ofNat, Matrix.smul_apply, smul_eq_mul]
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, push_cast]
        by_cases hx : x1 = x2 <;> by_cases hz : z1 = z2
        · subst hx; subst hz; rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single x1]
          · rw [Finset.sum_eq_single z1]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg fun h => hz h.2]; symm
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_)
          by_cases h1 : a = x1 ∧ b = z1
          · by_cases h2 : a = x2 ∧ b = z2
            · exact absurd (h1.2.symm.trans h2.2) hz
            · rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
        · rw [if_neg fun h => hx h.1]; symm
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_)
          by_cases h1 : a = x1 ∧ b = z1
          · by_cases h2 : a = x2 ∧ b = z2
            · exact absurd (h1.1.symm.trans h2.1) hx
            · rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
        · rw [if_neg fun h => hx h.1]; symm
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_)
          by_cases h1 : a = x1 ∧ b = z1
          · by_cases h2 : a = x2 ∧ b = z2
            · exact absurd (h1.1.symm.trans h2.1) hx
            · rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      rw [sampleE, show ℛ.bellAt (.slotOut s) addr =
          (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ∑ i : TC.Dat k, ∑ l : TC.Dat k,
            ℛ.op1 (.slotOut s) (Matrix.single i l 1) * ℛ.op1 addr (Matrix.single i l 1) by
        change ℛ.op2 (.slotOut s) addr (LC.bellProj (TC.Dat k)) = _
        rw [hbp, ℛ.op2_smul, ℛ.op2_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [ℛ.op2_sum]; refine Finset.sum_congr rfl fun l _ => (ℛ.op1_mul_op1 hne _ _).symm]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      calc ℛ.op1 (.slotOut s) (Rv des P.pattern a s r) *
              (ℛ.op1 (.slotOut s) (Matrix.single i l 1) * ℛ.op1 addr (Matrix.single i l 1)) *
              ℛ.op1 (.slotOut s) (Rv des P.pattern a s r)
          = ℛ.op1 (.slotOut s) (Rv des P.pattern a s r) * ℛ.op1 (.slotOut s) (Matrix.single i l 1) *
              (ℛ.op1 addr (Matrix.single i l 1) * ℛ.op1 (.slotOut s) (Rv des P.pattern a s r)) := by
            simp only [Matrix.mul_assoc]
        _ = ℛ.op1 (.slotOut s) (Rv des P.pattern a s r) * ℛ.op1 (.slotOut s) (Matrix.single i l 1) *
              (ℛ.op1 (.slotOut s) (Rv des P.pattern a s r) * ℛ.op1 addr (Matrix.single i l 1)) := by
            rw [(ℛ.op1_commute hne (Rv des P.pattern a s r) (Matrix.single i l 1)).symm.eq]
        _ = ℛ.op1 addr (Matrix.single i l 1) *
              ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Matrix.single i l 1 *
                Rv des P.pattern a s r) := by
            have hc := ℛ.op1_commute hne
              (Rv des P.pattern a s r * Matrix.single i l 1 * Rv des P.pattern a s r)
              (Matrix.single i l 1)
            rw [← Matrix.mul_assoc, ← ℛ.op1_mul, ← ℛ.op1_mul, hc.eq]
    have hcomm_addr : ∀ s : Fin P.L, P.pattern s = false → ∀ M : CMatrix (TC.Dat k),
        Commute (ℛ.op1 addr M)
          (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref) := by
      intro s hs M
      have h1 := commute_op1_envRegOp_of_ne_cfg P rL hrL oL hoL (haddr s hs) M (ordSignOp k)
      have h2 := commute_op1_envRegOp_of_ne_cfg P rL hrL oL hoL (haddr s hs) M (ordPairOp (P.pattern s) 1)
      have h3 : Commute (ℛ.op1 addr M) (Ji ℛ des P.pattern a s r .ref) := by
        rw [Ji, sampleJ_eq ℛ (by simp)]
        refine Commute.smul_right ?_ _
        have hC := ℛ.op1_commute (haddr s hs).1 M (Cu des P.pattern a s r)
        have hR := ℛ.op1_commute href M
        have hB : Commute (ℛ.op1 addr M) (ℛ.bellAt .ref (.slotIn s)) := by
          rw [ℛ.bellAt_eq_sum_pauli (by simp)]
          exact Commute.smul_right (Commute.sum_right _ _ _ fun N _ =>
            (hR _).mul_right (ℛ.op1_commute (haddr s hs).1 M _)) _
        have hO : Commute (ℛ.op1 addr M) (ℛ.op2 .ref (.slotIn s) 1) := by
          rw [ℛ.op2_one (by simp)]
          exact (hR 1).mul_right (ℛ.op1_commute (haddr s hs).1 M 1)
        exact (hC.mul_right (hB.sub_right (hO.smul_right _))).mul_right hC
      exact (h1.mul_right h2).mul_right h3
    calc ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
            (2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
              sampleE ℛ (.slotOut s) addr (Cv des P.pattern a s r))
        = ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
            (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ • ∑ i : TC.Dat k, ∑ l : TC.Dat k,
              (2 : ℂ) • (ℛ.op1 addr (Matrix.single i l 1) *
                (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
                  ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Matrix.single i l 1 *
                    Rv des P.pattern a s r))) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsA : P.pattern s = false := (Finset.mem_filter.1 hs).2.1
          rw [hbell s hsA, Matrix.mul_smul, smul_comm, Matrix.mul_sum, Finset.smul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          rw [← Matrix.mul_assoc, (hcomm_addr s hsA (Matrix.single i l 1)).symm.eq,
            Matrix.mul_assoc]
      _ = ∑ i : TC.Dat k, ∑ l : TC.Dat k, ℛ.op1 addr (Matrix.single i l 1) * Fb i l := by
          ext ω' ω
          simp only [Fb, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.mul_smul, Matrix.mul_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]

set_option maxHeartbeats 2400000 in
/-- **`F_resolution`** (plan §5.4, `[H21]` (7), FL36): for any finset `S` of partner registers
disjoint from `.ref` and all `A` slots, and any vector `w` supported on `S`, there is a symmetric
extension `ψ_w` whose Gaussian fibers `η z' g = gaussBra S.card g *ᵥ ψ_w z'` satisfy:
1. `∑ z', ∫ g, ‖η z' g‖² dμ = ‖w‖²` (and the same for any `Q_A` commuting with all `a ∈ S`);
2. `∑_{a ∈ S} ‖F(a, r) w‖² = ∑ z', ∫ g, Re ⟨η z' g, Tr_Y[(D_B(g) - n I) GExt(r)] η z' g⟩ dμ`. -/
theorem F_resolution (a : ℝ) (r : SampleSeq P.L des)
    (S : Finset (TC.Addr P.L))
    (hS_ref : ∀ addr ∈ S, addr ≠ .ref)
    (hS_A : ∀ addr ∈ S, ∀ s : Fin P.L, P.pattern s = false →
      addr ≠ .slotIn s ∧ addr ≠ .slotOut s)
    (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hsupp : regPresProj (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
      S *ᵥ w = w) :
    let Ω := LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let μ := cgaussPi (TC.Dat k × TC.Dat k)
    ∃ ψ : Ω → Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card → ℂ,
      (∀ Q_A : CMatrix Ω,
        (∀ addr ∈ S, ∀ M : CMatrix (TC.Dat k), Commute Q_A (ℛ.op1 addr M)) →
        ∑ z' : Ω, ∫ g, ∑ ω, ‖(Q_A *ᵥ (gaussBra S.card g *ᵥ ψ z')) ω‖ ^ 2 ∂μ =
          ∑ ω, ‖(Q_A *ᵥ w) ω‖ ^ 2) ∧
      (∑ addr ∈ S, ∑ ω, ‖(FYSample P R oL rL hoL hrL des a addr r *ᵥ w) ω‖ ^ 2 =
        ∑ z' : Ω, ∫ g,
          (star (gaussBra S.card g *ᵥ ψ z') ⬝ᵥ
            (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1)
              (GExt P R oL rL hoL hrL des a r) *ᵥ
              (gaussBra S.card g *ᵥ ψ z'))).re ∂μ) := by
  intro Ω ℛ μ
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  let d₀ : TC.Dat k := fun _ => 0
  let m : ℕ := S.card
  let pE : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let p : Fin m → TC.Addr P.L := fun t => (pE t).1
  have hp_inj : Function.Injective p := Subtype.val_injective.comp pE.injective
  let ℒ := sitesLens ℛ p
  have hℒ : ℒ.Lawful := sitesLens_lawful ℛ p hp_inj
  let v₀ : QIT.TensorPower (TC.Dat k) m := (QIT.tensorPowerEquiv m).symm (fun _ => d₀)
  let tpUpd {n : ℕ} (v : QIT.TensorPower (TC.Dat k) n) (t : Fin n) (a : TC.Dat k) :
      QIT.TensorPower (TC.Dat k) n :=
    (QIT.tensorPowerEquiv n).symm (Function.update (QIT.tensorPowerEquiv n v) t a)
  let embed (u : Ω → ℂ) : Ω × QIT.TensorPower (TC.Dat k) m → ℂ := fun q =>
    if ℒ.get q.1 = some v₀ then u (ℒ.set q.1 q.2) else 0
  have hget_sites : ∀ {n : ℕ} (q : Fin n → TC.Addr P.L) (t : Fin n) {ω : Ω}
      {v : QIT.TensorPower (TC.Dat k) n},
      (sitesLens ℛ q).get ω = some v →
        (ℛ.lens (q t)).get ω = some (QIT.tensorPowerEquiv n v t) := by
    intro n; induction n with
    | zero => intro _ t; exact Fin.elim0 t
    | succ n ih =>
      intro q t ω v h
      change ((ℛ.lens (q 0)).pair (sitesLens ℛ (fun j => q j.succ))).get ω = some v at h
      simp only [TC.Lens.pair] at h
      cases h0 : (ℛ.lens (q 0)).get ω with
      | none => simp [h0] at h
      | some a =>
        rw [h0] at h
        cases hr : (sitesLens ℛ (fun j => q j.succ)).get ω with
        | none => simp [hr] at h
        | some b =>
          simp only [hr, Option.bind_some, Option.map_some] at h
          injection h with h; subst h
          refine Fin.cases ?_ ?_ t
          · simpa [QIT.tensorPowerEquiv] using h0
          · intro j; simpa [QIT.tensorPowerEquiv] using ih (fun j => q j.succ) j hr
  have hset_sites : ∀ {n : ℕ} (q : Fin n → TC.Addr P.L) (_ : Function.Injective q)
      (ω : Ω) {v₀' : QIT.TensorPower (TC.Dat k) n} (_ : (sitesLens ℛ q).get ω = some v₀')
      (v : QIT.TensorPower (TC.Dat k) n) (t : Fin n) (a : TC.Dat k),
      (ℛ.lens (q t)).set ((sitesLens ℛ q).set ω v) a =
        (sitesLens ℛ q).set ω (tpUpd v t a) := by
    intro n; induction n with
    | zero => intro _ _ _ _ _ _ t; exact Fin.elim0 t
    | succ n ih =>
      intro q hq_inj ω v₀' hv₀' v t a
      have hsub_inj : Function.Injective (fun j : Fin n => q j.succ) :=
        fun x y h => Fin.succ_injective _ (hq_inj h)
      have h0_hr : (ℛ.lens (q 0)).get ω = some v₀'.1 ∧
          (sitesLens ℛ (fun j => q j.succ)).get ω = some v₀'.2 := by
        change ((ℛ.lens (q 0)).pair (sitesLens ℛ (fun j => q j.succ))).get ω = some v₀' at hv₀'
        simp only [TC.Lens.pair] at hv₀'
        cases h0 : (ℛ.lens (q 0)).get ω with
        | none => simp [h0] at hv₀'
        | some a0 =>
          rw [h0] at hv₀'
          cases hr : (sitesLens ℛ (fun j => q j.succ)).get ω with
          | none => simp [hr] at hv₀'
          | some b0 =>
            simp only [hr, Option.bind_some, Option.map_some] at hv₀'
            injection hv₀' with hv₀'
            subst hv₀'
            exact ⟨rfl, by simpa using hr⟩
      dsimp only [sitesLens, TC.Lens.pair]
      rw [if_pos ⟨by simp [h0_hr.1], by simp [h0_hr.2]⟩]
      have htp_symm : ∀ (f : Fin (n + 1) → TC.Dat k),
          (QIT.tensorPowerEquiv (n + 1)).symm f = (f 0, (QIT.tensorPowerEquiv n).symm (Fin.tail f)) :=
        fun _ => rfl
      refine Fin.cases ?_ ?_ t
      · have h2 : (tpUpd v 0 a).2 = v.2 := by
          apply (QIT.tensorPowerEquiv n).injective; funext j
          dsimp only [tpUpd]
          rw [htp_symm, Equiv.apply_symm_apply]
          change Function.update (QIT.tensorPowerEquiv (n + 1) v) 0 a j.succ = QIT.tensorPowerEquiv n v.2 j
          rw [Function.update_of_ne (Fin.succ_ne_zero j)]
          rfl
        have h1 : (tpUpd v 0 a).1 = a := by
          dsimp only [tpUpd]
          rw [htp_symm]
          exact Function.update_self (0 : Fin (n + 1)) a (QIT.tensorPowerEquiv (n + 1) v)
        rw [h1, h2, (ℛ.lawful (q 0)).set_set, if_pos ⟨by simp [h0_hr.1], by simp [h0_hr.2]⟩]
      · intro j
        have hne : q j.succ ≠ q 0 := fun h => Fin.succ_ne_zero j (hq_inj h)
        have h1 : (tpUpd v j.succ a).1 = v.1 := by
          dsimp only [tpUpd]
          rw [htp_symm]
          rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          rfl
        have h2 : (tpUpd v j.succ a).2 = tpUpd v.2 j a := by
          apply (QIT.tensorPowerEquiv n).injective; funext i
          dsimp only [tpUpd]
          rw [htp_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          change Function.update (QIT.tensorPowerEquiv (n + 1) v) j.succ a i.succ =
            Function.update (QIT.tensorPowerEquiv n v.2) j a i
          by_cases hi : i = j
          · subst hi; simp
          · rw [Function.update_of_ne ((Fin.succ_injective _).ne hi),
              Function.update_of_ne hi]
            rfl
        rw [h1, h2, if_pos ⟨by simp [h0_hr.1], by simp [h0_hr.2]⟩,
          (ℛ.indep (q j.succ) (q 0) hne).set_comm,
          ih (fun i => q i.succ) hsub_inj ω h0_hr.2 v.2 j a]
  have hlink_set_helper : ∀ (t : Fin m) (b : {q : Ω // ℒ.get q = some v₀})
      (y : QIT.TensorPower (TC.Dat k) m),
      (ℛ.lens (p t)).get (ℒ.set b.1 y) = some (QIT.tensorPowerEquiv m y t) ∧
      ∀ a, (ℛ.lens (p t)).set (ℒ.set b.1 y) a = ℒ.set b.1 (tpUpd y t a) := fun t b y =>
    ⟨hget_sites p t (by rw [hℒ.get_set, b.2]; rfl), fun a => hset_sites p hp_inj b.1 b.2 y t a⟩
  let ξ := embed w
  obtain ⟨ψ, hψ⟩ := symExt_vector ξ
  have hcomm_sites : ∀ (Q : CMatrix Ω),
      (∀ addr ∈ S, ∀ M : CMatrix (TC.Dat k), Commute Q (ℛ.op1 addr M)) →
      ∀ (x y : QIT.TensorPower (TC.Dat k) m),
        Commute Q (ℒ.op (Matrix.single x y (1 : ℂ))) := by
    intro Q hQ
    have haux : ∀ (n : ℕ) (q : Fin n → TC.Addr P.L), (∀ t, q t ∈ S) →
        Function.Injective q →
        ∀ (x y : QIT.TensorPower (TC.Dat k) n),
          Commute Q ((sitesLens ℛ q).op (Matrix.single x y (1 : ℂ))) := by
      intro n
      induction n with
      | zero =>
        intro q _ _ x y
        change PUnit at x y
        cases x; cases y
        have h1 : (sitesLens ℛ q).op (Matrix.single PUnit.unit PUnit.unit (1 : ℂ)) = 1 := by
          ext ω' ω
          simp only [TC.Lens.op_apply, TC.Lens.link, sitesLens, LAppCountsAAux.unitLens,
            Matrix.one_apply, Matrix.single_apply, Option.bind_some, Option.elim_some,
            and_self, ↓reduceIte]
          by_cases h : ω' = ω <;> simp [h]
        change Commute Q ((sitesLens ℛ q).op (Matrix.single PUnit.unit PUnit.unit (1 : ℂ)))
        rw [h1]; exact Commute.one_right _
      | succ n ih =>
        intro q hq hq_inj x y
        have hsplit : (Matrix.single x y (1 : ℂ) :
            CMatrix (TC.Dat k × QIT.TensorPower (TC.Dat k) n)) =
            (Matrix.single x.1 y.1 (1 : ℂ)) ⊗ₖ Matrix.single x.2 y.2 (1 : ℂ) := by
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          ext ⟨a1, a2⟩ ⟨b1, b2⟩
          simp only [Matrix.single_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
          by_cases h1 : x1 = a1 <;> by_cases h2 : x2 = a2 <;>
            by_cases h3 : y1 = b1 <;> by_cases h4 : y2 = b2 <;>
            simp [h1, h2, h3, h4]
        change Commute Q (((ℛ.lens (q 0)).pair (sitesLens ℛ (fun t => q t.succ))).op
          (Matrix.single x y (1 : ℂ) : CMatrix (TC.Dat k × QIT.TensorPower (TC.Dat k) n)))
        have hsub_inj : Function.Injective (fun t : Fin n => q t.succ) :=
          fun a b h => Fin.succ_injective _ (hq_inj h)
        have hind : (ℛ.lens (q 0)).Indep (sitesLens ℛ (fun t => q t.succ)) :=
          indep_sitesLens ℛ _ fun t h => (Fin.succ_ne_zero t).symm (hq_inj h)
        rw [hsplit, TC.Lens.op_pair_kronecker (ℛ.lawful (q 0))
          (sitesLens_lawful ℛ _ hsub_inj) hind]
        exact (hQ (q 0) (hq 0) _).mul_right
          (ih (fun t => q t.succ) (fun t => hq t.succ) hsub_inj x.2 y.2)
    exact haux m p (fun t => (pE t).2) hp_inj
  have hQ_elem : ∀ (Q : CMatrix Ω),
      (∀ addr ∈ S, ∀ M : CMatrix (TC.Dat k), Commute Q (ℛ.op1 addr M)) →
      ∀ (q q' : Ω) (hq : ℒ.get q = some v₀) (hq' : ℒ.get q' = some v₀)
        (x y : QIT.TensorPower (TC.Dat k) m),
        Q (ℒ.set q x) (ℒ.set q' y) = if x = y then Q q q' else 0 := by
    intro Q hQ q q' hq hq' x y
    have hget_q' : ℒ.get (ℒ.set q' y) = some y := by rw [hℒ.get_set, hq']; rfl
    have hL' : ∑ ω₁, Q q ω₁ * (ℒ.link ω₁ (ℒ.set q' y)).elim 0
        (fun p => if p.1 = v₀ ∧ p.2 = x then (1 : ℂ) else 0) =
        if x = y then Q q q' else 0 := by
      by_cases hxy : x = y
      · subst hxy; rw [if_pos rfl, Finset.sum_eq_single q']
        · simp [TC.Lens.link, hq', hget_q', hℒ.set_set, hℒ.set_get q' v₀ hq']
        · intro ω₁ _ hne
          simp only [TC.Lens.link]
          cases h1 : ℒ.get ω₁ with
          | none => simp
          | some a =>
            simp only [hget_q', Option.bind_some, Option.elim_some]
            split_ifs with hset
            · by_cases hpair : a = v₀
              · exfalso; apply hne
                have := congrArg (fun ω => ℒ.set ω v₀) hset
                dsimp only at this
                rw [hℒ.set_set, hℒ.set_set] at this
                have hω₁ : ℒ.set ω₁ v₀ = ω₁ := by rw [← hpair]; exact hℒ.set_get ω₁ a h1
                rw [hω₁, hℒ.set_get q' v₀ hq'] at this; exact this
              · simp [hpair]
            · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hxy]; refine Finset.sum_eq_zero fun ω₁ _ => ?_
        simp only [TC.Lens.link]
        cases h1 : ℒ.get ω₁ with
        | none => simp
        | some a =>
          simp only [hget_q', Option.bind_some, Option.elim_some]
          split_ifs with hset
          · dsimp only [Option.elim_some]
            rw [if_neg fun h => hxy h.2.symm, mul_zero]
          · exact mul_zero _
    have hR' : ∑ ω₁, (ℒ.link q ω₁).elim 0
        (fun p => if p.1 = v₀ ∧ p.2 = x then (1 : ℂ) else 0) * Q ω₁ (ℒ.set q' y) =
        Q (ℒ.set q x) (ℒ.set q' y) := by
      rw [Finset.sum_eq_single (ℒ.set q x)]
      · simp [TC.Lens.link, hq, hℒ.get_set]
      · intro ω₁ _ hne
        simp only [TC.Lens.link]
        cases h1 : ℒ.get ω₁ with
        | none => simp
        | some b =>
          simp only [hq, Option.bind_some, Option.elim_some]
          split_ifs with hset
          · dsimp only [Option.elim_some]
            by_cases hbx : b = x
            · exact absurd (by rw [← hset, hbx]) hne
            · rw [if_neg fun h => hbx h.2, zero_mul]
          · exact zero_mul _
      · intro h; exact absurd (Finset.mem_univ _) h
    have hent' : ∑ ω₁, Q q ω₁ * (ℒ.link ω₁ (ℒ.set q' y)).elim 0
        (fun p => if p.1 = v₀ ∧ p.2 = x then (1 : ℂ) else 0) =
        ∑ ω₁, (ℒ.link q ω₁).elim 0
        (fun p => if p.1 = v₀ ∧ p.2 = x then (1 : ℂ) else 0) * Q ω₁ (ℒ.set q' y) := by
      have h := congrFun (congrFun (hcomm_sites Q hQ v₀ x).eq q) (ℒ.set q' y)
      rw [Matrix.mul_apply, Matrix.mul_apply] at h
      have hs : ∀ p : QIT.TensorPower (TC.Dat k) m × QIT.TensorPower (TC.Dat k) m,
          Matrix.single v₀ x (1 : ℂ) p.1 p.2 = if p.1 = v₀ ∧ p.2 = x then 1 else 0 := fun p => by
        simp only [Matrix.single_apply, eq_comm]
      trans ∑ ω₁, Q q ω₁ * ℒ.op (Matrix.single v₀ x 1) ω₁ (ℒ.set q' y)
      · refine Finset.sum_congr rfl fun ω₁ _ => congrArg (Q q ω₁ * ·) ?_
        rw [TC.Lens.op_apply]; cases ℒ.link ω₁ (ℒ.set q' y) with
        | none => rfl
        | some p => exact (hs p).symm
      · refine h.trans (Finset.sum_congr rfl fun ω₁ _ => congrArg (· * Q ω₁ (ℒ.set q' y)) ?_)
        rw [TC.Lens.op_apply]; cases ℒ.link q ω₁ with
        | none => rfl
        | some p => exact hs p
    rw [hL', hR'] at hent'; exact hent'.symm
  have hpres_get : ∀ (u : Ω → ℂ), regPresProj ℛ S *ᵥ u = u →
      ∀ ω, ℒ.get ω = none → u ω = 0 := by
    intro u hu ω hω
    have hnone : ∃ t : Fin m, (ℛ.lens (p t)).get ω = none := by
      have haux : ∀ (n : ℕ) (q : Fin n → TC.Addr P.L), (sitesLens ℛ q).get ω = none →
          ∃ t : Fin n, (ℛ.lens (q t)).get ω = none := by
        intro n; induction n with
        | zero => intro q h; cases h
        | succ n ih =>
          intro q h
          change ((ℛ.lens (q 0)).pair (sitesLens ℛ (fun t => q t.succ))).get ω = none at h
          simp only [TC.Lens.pair] at h
          cases h0 : (ℛ.lens (q 0)).get ω with
          | none => exact ⟨0, h0⟩
          | some a =>
            rw [h0] at h
            cases hr : (sitesLens ℛ (fun t => q t.succ)).get ω with
            | none => obtain ⟨t, ht⟩ := ih _ hr; exact ⟨t.succ, ht⟩
            | some b => simp [hr] at h
      exact haux m p hω
    obtain ⟨t, ht⟩ := hnone
    have hpt : p t ∈ S := (pE t).2
    have hcomm : regPresProj ℛ S = ℛ.op1 (p t) 1 * regPresProj ℛ (S.erase (p t)) := by
      unfold regPresProj
      conv_lhs => rw [← Finset.insert_erase hpt]
      exact Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase _ _)
    have h0 : (regPresProj ℛ S *ᵥ u) ω = 0 := by
      rw [hcomm, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun ω' _ => ?_
      simp [TC.Regs.op1_apply, TC.Lens.link, ht]
    rw [hu] at h0; exact h0
  have hQ_set_eq : ∀ (Q : CMatrix Ω),
      (∀ addr ∈ S, ∀ M : CMatrix (TC.Dat k), Commute Q (ℛ.op1 addr M)) →
      ∀ (q q' : Ω) (hq : ℒ.get q = some v₀) (hq' : ℒ.get q' = some v₀)
        (x : QIT.TensorPower (TC.Dat k) m),
        Q q q' = Q (ℒ.set q x) (ℒ.set q' x) := fun Q hQ q q' hq hq' x => by
    simpa using (hQ_elem Q hQ q q' hq hq' x x).symm
  have hembed_inner : ∀ (Q : CMatrix Ω) (u : Ω → ℂ),
      (∀ addr ∈ S, ∀ M : CMatrix (TC.Dat k), Commute Q (ℛ.op1 addr M)) →
      regPresProj ℛ S *ᵥ u = u →
      star (embed u) ⬝ᵥ ((Q ⊗ₖ (1 : CMatrix (QIT.TensorPower (TC.Dat k) m))) *ᵥ embed u) =
        star u ⬝ᵥ (Q *ᵥ u) := by
    intro Q u hQ hu
    let T := {q : Ω // ℒ.get q = some v₀}
    let e : T × QIT.TensorPower (TC.Dat k) m ≃ {ω : Ω // (ℒ.get ω).isSome} :=
      { toFun := fun p => ⟨ℒ.set p.1.1 p.2, by rw [hℒ.get_set, p.1.2]; rfl⟩
        invFun := fun ω =>
          (⟨ℒ.set ω.1 v₀, by obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ω.2; rw [hℒ.get_set, hv]; rfl⟩,
            (ℒ.get ω.1).get ω.2)
        left_inv := fun ⟨⟨q, hq⟩, x⟩ => by
          apply Prod.ext
          · apply Subtype.ext; simp [hℒ.set_set, hℒ.set_get q v₀ hq]
          · simp [hℒ.get_set, hq]
        right_inv := fun ⟨ω, hω⟩ => by
          apply Subtype.ext
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hω
          simp [hℒ.set_set, hv, hℒ.set_get ω v hv] }
    have hRHS : star u ⬝ᵥ (Q *ᵥ u) =
        ∑ a : T, ∑ x : QIT.TensorPower (TC.Dat k) m, ∑ b : T, ∑ y : QIT.TensorPower (TC.Dat k) m,
          star (u (ℒ.set a.1 x)) * Q (ℒ.set a.1 x) (ℒ.set b.1 y) * u (ℒ.set b.1 y) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      calc ∑ ω : Ω, ∑ ω' : Ω, star (u ω) * (Q ω ω' * u ω')
          = ∑ ω : {ω : Ω // (ℒ.get ω).isSome}, ∑ ω' : {ω : Ω // (ℒ.get ω).isSome},
              star (u ω.1) * Q ω.1 ω'.1 * u ω'.1 := by
            trans ∑ ω : Ω, if (ℒ.get ω).isSome then ∑ ω' : Ω, if (ℒ.get ω').isSome then
                star (u ω) * Q ω ω' * u ω' else 0 else 0
            · refine Finset.sum_congr rfl fun ω _ => ?_
              split_ifs with hω
              · refine Finset.sum_congr rfl fun ω' _ => ?_
                split_ifs with hω'
                · ring
                · rw [hpres_get u hu ω' (Option.not_isSome_iff_eq_none.1 hω')]; simp
              · rw [hpres_get u hu ω (Option.not_isSome_iff_eq_none.1 hω)]; simp
            · rw [← Finset.sum_filter]
              refine (Finset.sum_subtype (Finset.univ.filter fun ω : Ω => (ℒ.get ω).isSome)
                (fun _ => by simp) _).trans (Finset.sum_congr rfl fun ω _ => ?_)
              rw [← Finset.sum_filter]
              exact Finset.sum_subtype (Finset.univ.filter fun ω' : Ω => (ℒ.get ω').isSome)
                (fun _ => by simp) _
        _ = _ := by
            rw [← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_prod_type]; rfl
    rw [hRHS]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, embed]
    calc ∑ q : Ω, ∑ x : QIT.TensorPower (TC.Dat k) m, ∑ q' : Ω, ∑ y : QIT.TensorPower (TC.Dat k) m,
            star (if ℒ.get q = some v₀ then u (ℒ.set q x) else 0) *
              (Q q q' * (if x = y then 1 else 0) * if ℒ.get q' = some v₀ then u (ℒ.set q' y) else 0)
        = ∑ q : Ω, if ℒ.get q = some v₀ then ∑ x : QIT.TensorPower (TC.Dat k) m,
            ∑ q' : Ω, if ℒ.get q' = some v₀ then
              star (u (ℒ.set q x)) * Q q q' * u (ℒ.set q' x) else 0 else 0 := by
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hq : ℒ.get q = some v₀
          · simp only [hq, ↓reduceIte]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q' _ => ?_
            rw [Finset.sum_eq_single x]
            · by_cases hq' : ℒ.get q' = some v₀ <;> simp [hq', mul_assoc]
            · intro y _ hy; simp [hy.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hq]
      _ = ∑ a : T, ∑ x : QIT.TensorPower (TC.Dat k) m, ∑ b : T,
            star (u (ℒ.set a.1 x)) * Q a.1 b.1 * u (ℒ.set b.1 x) := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_subtype (Finset.univ.filter fun q : Ω => ℒ.get q = some v₀)
            (fun _ => by simp) _).trans (Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun x _ => ?_)
          rw [← Finset.sum_filter]
          exact Finset.sum_subtype (Finset.univ.filter fun q' : Ω => ℒ.get q' = some v₀)
            (fun _ => by simp) _
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single x]
          · rw [hQ_set_eq Q hQ a.1 b.1 a.2 b.2 x]
          · intro y _ hy; rw [hQ_elem Q hQ a.1 b.1 a.2 b.2 x y, if_neg hy.symm]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
  have hG_inner : ∀ (i j : TC.Dat k) (Gij : CMatrix Ω),
      (∀ addr ∈ S, ∀ M : CMatrix (TC.Dat k), Commute Gij (ℛ.op1 addr M)) →
      star ξ ⬝ᵥ ((Gij ⊗ₖ siteSum m (Matrix.single i j (1 : ℂ))) *ᵥ ξ) =
        star w ⬝ᵥ ((Gij * ∑ addr ∈ S, ℛ.op1 addr (Matrix.single i j 1)) *ᵥ w) := by
    intro i j Gij hGij
    let T := {q : Ω // ℒ.get q = some v₀}
    let e : T × QIT.TensorPower (TC.Dat k) m ≃ {ω : Ω // (ℒ.get ω).isSome} :=
      { toFun := fun p => ⟨ℒ.set p.1.1 p.2, by rw [hℒ.get_set, p.1.2]; rfl⟩
        invFun := fun ω =>
          (⟨ℒ.set ω.1 v₀, by obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ω.2; rw [hℒ.get_set, hv]; rfl⟩,
            (ℒ.get ω.1).get ω.2)
        left_inv := fun ⟨⟨q, hq⟩, x⟩ => by
          apply Prod.ext
          · apply Subtype.ext; simp [hℒ.set_set, hℒ.set_get q v₀ hq]
          · simp [hℒ.get_set, hq]
        right_inv := fun ⟨ω, hω⟩ => by
          apply Subtype.ext; obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hω
          simp [hℒ.set_set, hv, hℒ.set_get ω v hv] }
    have hsite_sum : ∑ addr ∈ S, ℛ.op1 addr (Matrix.single i j 1) =
        ∑ t : Fin m, ℛ.op1 (p t) (Matrix.single i j 1) := by
      symm
      refine Finset.sum_nbij (fun t => p t) (fun t _ => (pE t).2)
        (fun _ _ _ _ h => hp_inj h)
        (fun addr ha => ⟨pE.symm ⟨addr, ha⟩, Finset.mem_univ _, by simp [p]⟩)
        (fun _ _ => rfl)
    rw [hsite_sum, Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum]
    have hLHS_t : star ξ ⬝ᵥ ((Gij ⊗ₖ siteSum m (Matrix.single i j (1 : ℂ))) *ᵥ ξ) =
        ∑ t : Fin m, ∑ a : T, ∑ b : T, ∑ x : QIT.TensorPower (TC.Dat k) m,
          ∑ y : QIT.TensorPower (TC.Dat k) m,
            star (w (ℒ.set a.1 x)) *
              (if QIT.tensorPowerEquiv m x t = i ∧ QIT.tensorPowerEquiv m y t = j ∧
                  (∀ s : Fin m, s ≠ t → QIT.tensorPowerEquiv m x s = QIT.tensorPowerEquiv m y s)
                then Gij a.1 b.1 else 0) *
              w (ℒ.set b.1 y) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, ξ, embed]
      calc ∑ q : Ω, ∑ x, ∑ q' : Ω, ∑ y,
              star (if ℒ.get q = some v₀ then w (ℒ.set q x) else 0) *
                (Gij q q' * siteSum m (Matrix.single i j 1) x y *
                  if ℒ.get q' = some v₀ then w (ℒ.set q' y) else 0)
          = ∑ a : T, ∑ x, ∑ b : T, ∑ y,
              star (w (ℒ.set a.1 x)) * (Gij a.1 b.1 * siteSum m (Matrix.single i j 1) x y) *
                w (ℒ.set b.1 y) := by
            trans ∑ q : Ω, if ℒ.get q = some v₀ then ∑ x, ∑ q' : Ω, if ℒ.get q' = some v₀ then
                ∑ y, star (w (ℒ.set q x)) * (Gij q q' * siteSum m (Matrix.single i j 1) x y) *
                  w (ℒ.set q' y) else 0 else 0
            · refine Finset.sum_congr rfl fun q _ => ?_
              by_cases hq : ℒ.get q = some v₀
              · simp only [hq, ↓reduceIte]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q' _ => ?_
                by_cases hq' : ℒ.get q' = some v₀ <;> simp [hq', mul_assoc]
              · simp [hq]
            · rw [← Finset.sum_filter]
              refine (Finset.sum_subtype (Finset.univ.filter fun q : Ω => ℒ.get q = some v₀)
                (fun _ => by simp) _).trans (Finset.sum_congr rfl fun a _ =>
                  Finset.sum_congr rfl fun x _ => ?_)
              rw [← Finset.sum_filter]
              exact Finset.sum_subtype (Finset.univ.filter fun q' : Ω => ℒ.get q' = some v₀)
                (fun _ => by simp) _
        _ = _ := by
            simp_rw [siteSum, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
            trans ∑ a : T, ∑ t : Fin m, ∑ b : T, ∑ x, ∑ y,
              star (w (ℒ.set a.1 x)) *
                (if QIT.tensorPowerEquiv m x t = i ∧ QIT.tensorPowerEquiv m y t = j ∧
                    (∀ s : Fin m, s ≠ t → QIT.tensorPowerEquiv m x s = QIT.tensorPowerEquiv m y s)
                  then Gij a.1 b.1 else 0) *
                w (ℒ.set b.1 y)
            · refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              trans ∑ b : T, ∑ t : Fin m, ∑ x, ∑ y,
                star (w (ℒ.set a.1 x)) *
                  (if QIT.tensorPowerEquiv m x t = i ∧ QIT.tensorPowerEquiv m y t = j ∧
                      (∀ s : Fin m, s ≠ t → QIT.tensorPowerEquiv m x s = QIT.tensorPowerEquiv m y s)
                    then Gij a.1 b.1 else 0) *
                  w (ℒ.set b.1 y)
              · refine Finset.sum_congr rfl fun b _ => ?_
                trans ∑ x, ∑ t : Fin m, ∑ y,
                  star (w (ℒ.set a.1 x)) * (Gij a.1 b.1 * siteOp m t (Matrix.single i j 1) x y) *
                    w (ℒ.set b.1 y)
                · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ =>
                    Finset.sum_congr rfl fun y _ => ?_
                  by_cases ht : QIT.tensorPowerEquiv m x t = i ∧ QIT.tensorPowerEquiv m y t = j ∧
                      (∀ s : Fin m, s ≠ t → QIT.tensorPowerEquiv m x s = QIT.tensorPowerEquiv m y s)
                  · simp [siteOp, ht, Matrix.single_apply]
                  · have : siteOp m t (Matrix.single i j (1 : ℂ)) x y = 0 := by
                      simp only [siteOp, Matrix.of_apply, Matrix.single_apply]
                      split_ifs with h1' h2'
                      · exact absurd ⟨h2'.1.symm, h2'.2.symm, fun s hs => h1' s hs⟩ ht
                      · rfl
                      · rfl
                    simp [ht, this]
              · exact Finset.sum_comm
            exact Finset.sum_comm
    rw [hLHS_t]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hRHS_t : star w ⬝ᵥ ((Gij * ℛ.op1 (p t) (Matrix.single i j 1)) *ᵥ w) =
        ∑ a : T, ∑ b : T, ∑ x, ∑ y,
          star (w (ℒ.set a.1 x)) *
            (Gij * ℛ.op1 (p t) (Matrix.single i j 1)) (ℒ.set a.1 x) (ℒ.set b.1 y) *
            w (ℒ.set b.1 y) := by
      have hw_set : ∀ ω, (ℒ.get ω).isSome = false → w ω = 0 :=
        fun ω hω => hpres_get w hsupp ω (Option.not_isSome_iff_eq_none.1 (by simp [hω]))
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      calc ∑ ω : Ω, ∑ ω' : Ω, star (w ω) * ((Gij * ℛ.op1 (p t) (Matrix.single i j 1)) ω ω' * w ω')
          = ∑ ω : {ω : Ω // (ℒ.get ω).isSome}, ∑ ω' : {ω : Ω // (ℒ.get ω).isSome},
              star (w ω.1) * (Gij * ℛ.op1 (p t) (Matrix.single i j 1)) ω.1 ω'.1 * w ω'.1 := by
            trans ∑ ω : Ω, if (ℒ.get ω).isSome then ∑ ω' : Ω, if (ℒ.get ω').isSome then
                star (w ω) * (Gij * ℛ.op1 (p t) (Matrix.single i j 1)) ω ω' * w ω' else 0 else 0
            · refine Finset.sum_congr rfl fun ω _ => ?_
              split_ifs with hω
              · refine Finset.sum_congr rfl fun ω' _ => ?_
                split_ifs with hω'
                · ring
                · rw [hw_set ω' (Bool.eq_false_iff.2 hω')]; simp
              · rw [hw_set ω (Bool.eq_false_iff.2 hω)]; simp
            · rw [← Finset.sum_filter]
              refine (Finset.sum_subtype (Finset.univ.filter fun ω : Ω => (ℒ.get ω).isSome)
                (fun _ => by simp) _).trans (Finset.sum_congr rfl fun ω _ => ?_)
              rw [← Finset.sum_filter]
              exact Finset.sum_subtype (Finset.univ.filter fun ω' : Ω => (ℒ.get ω').isSome)
                (fun _ => by simp) _
        _ = _ := by
            rw [← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e]
            rw [Fintype.sum_prod_type]
            trans ∑ a : T, ∑ x, ∑ b : T, ∑ y,
                star (w (ℒ.set a.1 x)) *
                  (Gij * ℛ.op1 (p t) (Matrix.single i j 1)) (ℒ.set a.1 x) (ℒ.set b.1 y) *
                  w (ℒ.set b.1 y)
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
              rw [Fintype.sum_prod_type]; rfl
            · refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
    rw [hRHS_t]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 2
    rw [Matrix.mul_apply]
    have hlink_set : ∀ ω₁ : Ω,
        ℛ.op1 (p t) (Matrix.single i j 1) ω₁ (ℒ.set b.1 y) =
          if ω₁ = ℒ.set b.1 (tpUpd y t i) ∧ QIT.tensorPowerEquiv m y t = j then 1 else 0 := by
      intro ω₁
      rw [TC.Regs.op1_apply]
      have hg_b : (ℛ.lens (p t)).get (ℒ.set b.1 y) = some (QIT.tensorPowerEquiv m y t) :=
        (hlink_set_helper t b y).1
      by_cases hyt : QIT.tensorPowerEquiv m y t = j
      · have hset_eq : (ℛ.lens (p t)).set (ℒ.set b.1 y) i = ℒ.set b.1 (tpUpd y t i) :=
          (hlink_set_helper t b y).2 i
        by_cases hω₁ : ω₁ = ℒ.set b.1 (tpUpd y t i)
        · subst hω₁
          have hg₁ : (ℛ.lens (p t)).get (ℒ.set b.1 (tpUpd y t i)) = some i := by
            have := (hlink_set_helper t b (tpUpd y t i)).1; simpa [tpUpd] using this
          have hsb : (ℛ.lens (p t)).set (ℒ.set b.1 (tpUpd y t i)) (QIT.tensorPowerEquiv m y t) = ℒ.set b.1 y := by
            rw [(hlink_set_helper t b (tpUpd y t i)).2 (QIT.tensorPowerEquiv m y t)]
            have : tpUpd (tpUpd y t i) t (QIT.tensorPowerEquiv m y t) = y := by
              apply (QIT.tensorPowerEquiv m).injective; simp [tpUpd]
            rw [this]
          simp [TC.Lens.link, hg₁, hg_b, ← hyt, hsb, Matrix.single_apply]
        · simp only [hω₁, false_and, ↓reduceIte]
          simp only [TC.Lens.link, hg_b]
          cases h1 : (ℛ.lens (p t)).get ω₁ with
          | none => simp
          | some u =>
            simp only [Option.bind_some, Option.elim_some]
            split_ifs with hset
            · by_cases hpair : u = i ∧ QIT.tensorPowerEquiv m y t = j
              · exfalso; apply hω₁
                have := congrArg (fun ω => (ℛ.lens (p t)).set ω i) hset
                dsimp only at this
                rw [(ℛ.lawful (p t)).set_set, ← hpair.1, (ℛ.lawful (p t)).set_get ω₁ u h1,
                  hpair.1, hset_eq] at this
                exact this
              · dsimp only [Option.elim]; rw [Matrix.single_apply, if_neg fun ⟨h1', h2'⟩ => hpair ⟨h1'.symm, h2'.symm⟩]
            · rfl
      · simp only [hyt, and_false, ↓reduceIte]
        simp only [TC.Lens.link, hg_b]
        cases h1 : (ℛ.lens (p t)).get ω₁ with
        | none => rfl
        | some u =>
          simp only [Option.bind_some, Option.elim_some]
          split_ifs
          · dsimp only [Option.elim]; rw [Matrix.single_apply, if_neg fun h => hyt h.2.symm]
          · rfl
    simp_rw [hlink_set]
    by_cases hyt : QIT.tensorPowerEquiv m y t = j
    · rw [Finset.sum_eq_single (ℒ.set b.1 (tpUpd y t i))]
      · simp only [true_and, hyt, ↓reduceIte, mul_one]
        rw [hQ_elem Gij hGij a.1 b.1 a.2 b.2 x (tpUpd y t i)]
        have heq_iff : (x = tpUpd y t i) ↔ (QIT.tensorPowerEquiv m x t = i ∧
            ∀ s : Fin m, s ≠ t → QIT.tensorPowerEquiv m x s = QIT.tensorPowerEquiv m y s) := by
          constructor
          · rintro rfl; refine ⟨by simp [tpUpd], fun s hs => by simp [tpUpd, Function.update_of_ne hs]⟩
          · rintro ⟨h1, h2⟩; apply (QIT.tensorPowerEquiv m).injective; funext s; by_cases hs : s = t
            · subst hs; simp [tpUpd, h1]
            · simp [tpUpd, Function.update_of_ne hs, h2 s hs]
        by_cases hc : QIT.tensorPowerEquiv m x t = i ∧
            ∀ s : Fin m, s ≠ t → QIT.tensorPowerEquiv m x s = QIT.tensorPowerEquiv m y s
        · rw [if_pos (heq_iff.2 hc), if_pos hc]
        · rw [if_neg (mt heq_iff.1 hc), if_neg hc]
      · intro ω₁ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hyt]
  have hint_gquad : ∀ (M : CMatrix Ω) (z' : Ω) {F : (TC.Dat k × TC.Dat k → ℂ) → ℂ},
      GaussTsIntegrable m F →
      Integrable (fun g => F g * (star (gaussBra m g *ᵥ ψ z') ⬝ᵥ (M *ᵥ (gaussBra m g *ᵥ ψ z')))) μ := by
    intro M z' F hF
    have hpt : ∀ g, F g * (star (gaussBra m g *ᵥ ψ z') ⬝ᵥ (M *ᵥ (gaussBra m g *ᵥ ψ z'))) =
        ∑ i : Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) m,
        ∑ j : Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) m,
          star (ψ z' i) * ψ z' j * M i.1 j.1 *
            (F g * (gaussQ m g i.2 * starRingEnd ℂ (gaussQ m g j.2))) := by
      intro g
      have h1 : star (gaussBra m g *ᵥ ψ z') ⬝ᵥ (M *ᵥ (gaussBra m g *ᵥ ψ z')) =
          star (ψ z') ⬝ᵥ (((gaussBra (Z := Ω) m g)ᴴ * M * gaussBra (Z := Ω) m g) *ᵥ ψ z') := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hentry : ((gaussBra (Z := Ω) m g)ᴴ * M * gaussBra (Z := Ω) m g) i j =
          M i.1 j.1 * (gaussQ m g i.2 * starRingEnd ℂ (gaussQ m g j.2)) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j.1]
        · rw [Matrix.mul_apply, Finset.sum_eq_single i.1]
          · simp only [Matrix.conjTranspose_apply, gaussBra, Matrix.of_apply, ↓reduceIte,
              Complex.star_def, Complex.conj_conj]; ring
          · intro z _ hz; simp [gaussBra, hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz; simp [gaussBra, hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hentry]; ring
    simp_rw [hpt]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hF i.2 j.2).const_mul _
  refine ⟨ψ, ?_, ?_⟩
  · intro Q_A hQA
    have h1 : ∀ z' : Ω,
        ∫ g, ∑ ω, ‖(Q_A *ᵥ (gaussBra m g *ᵥ ψ z')) ω‖ ^ 2 ∂μ =
          (star (ψ z') ⬝ᵥ (((Q_Aᴴ * Q_A) ⊗ₖ (1 : Matrix (TensorPowerProfile (TC.Dat k × TC.Dat k) m)
            (TensorPowerProfile (TC.Dat k × TC.Dat k) m) ℂ)) *ᵥ ψ z')).re := by
      intro z'
      have hnorm_sq : ∀ v : Ω → ℂ, ∑ ω, ‖v ω‖ ^ 2 = (star v ⬝ᵥ v).re := fun v => by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
          Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]
      have heq : ∀ g, ∑ ω, ‖(Q_A *ᵥ (gaussBra m g *ᵥ ψ z')) ω‖ ^ 2 =
          ((1 : ℂ) * (star (gaussBra m g *ᵥ ψ z') ⬝ᵥ
            ((Q_Aᴴ * Q_A) *ᵥ (gaussBra m g *ᵥ ψ z')))).re := fun g => by
        rw [one_mul, hnorm_sq,
          Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec]
      simp_rw [heq]
      rw [show ∫ g, ((1 : ℂ) * (star (gaussBra m g *ᵥ ψ z') ⬝ᵥ
            ((Q_Aᴴ * Q_A) *ᵥ (gaussBra m g *ᵥ ψ z')))).re ∂μ =
          (∫ g, (1 : ℂ) * (star (gaussBra m g *ᵥ ψ z') ⬝ᵥ
            ((Q_Aᴴ * Q_A) *ᵥ (gaussBra m g *ᵥ ψ z'))) ∂μ).re from
          (Complex.reCLM.integral_comp_comm
            (hint_gquad (Q_Aᴴ * Q_A) z' (gaussTsIntegrable_const m 1))),
        integral_gaussBra_kron_mulVec m (Q_Aᴴ * Q_A) (gaussTsIntegrable_const m 1) (ψ z'),
        gaussTs_const, one_smul]
    trans ∑ z' : Ω, (star (ψ z') ⬝ᵥ (((Q_Aᴴ * Q_A) ⊗ₖ
          (1 : Matrix (TensorPowerProfile (TC.Dat k × TC.Dat k) m)
            (TensorPowerProfile (TC.Dat k × TC.Dat k) m) ℂ)) *ᵥ ψ z')).re
    · exact Finset.sum_congr rfl fun z' _ => h1 z'
    rw [← Complex.re_sum]
    have h2 : ∑ z' : Ω, star (ψ z') ⬝ᵥ (((Q_Aᴴ * Q_A) ⊗ₖ
          (1 : Matrix (TensorPowerProfile (TC.Dat k × TC.Dat k) m)
            (TensorPowerProfile (TC.Dat k × TC.Dat k) m) ℂ)) *ᵥ ψ z') =
        star ξ ⬝ᵥ (((Q_Aᴴ * Q_A) ⊗ₖ (1 : CMatrix (QIT.TensorPower (TC.Dat k) m))) *ᵥ ξ) := by
      rw [← symExtComp_kronecker_one (Q_Aᴴ * Q_A)]
      exact (hψ _ fun σ => by
        ext ⟨a, w₁⟩ ⟨b, w₂⟩
        simp [sitePermEquiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Equiv.apply_eq_iff_eq]).symm
    rw [h2, hembed_inner (Q_Aᴴ * Q_A) w
      (fun addr ha M => by
        have hct : Commute Q_Aᴴ (ℛ.op1 addr M) := by
          have := congrArg Matrix.conjTranspose (hQA addr ha Mᴴ).symm.eq
          simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ℛ.op1_conjTranspose] using this
        exact hct.mul_left (hQA addr ha M))
      hsupp]
    have : (star w ⬝ᵥ ((Q_Aᴴ * Q_A) *ᵥ w)).re = ∑ ω, ‖(Q_A *ᵥ w) ω‖ ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]
    exact this
  · let G := GExt P R oL rL hoL hrL des a r
    let Gij (i j : TC.Dat k) : CMatrix Ω := Matrix.of fun ω ω' => G (i, ω) (j, ω')
    let Fb (i l : TC.Dat k) : CMatrix Ω :=
      (((2 : ℝ) ^ k : ℝ) : ℂ)⁻¹ •
        ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ r s = none),
          (2 : ℂ) • (slotSignOp P R s * ordSideOp P R k s * Ji ℛ des P.pattern a s r .ref *
            ℛ.op1 (.slotOut s) (Rv des P.pattern a s r * Matrix.single i l 1 *
              Rv des P.pattern a s r))
    have hdecomp := FYExt_decomp P oL rL hoL hrL des a r
    have hFb_comm : ∀ (i l : TC.Dat k), ∀ addr ∈ S, ∀ M : CMatrix (TC.Dat k),
        Commute (Fb i l) (ℛ.op1 addr M) := by
      intro i l addr ha M
      dsimp only [Fb]
      refine Commute.smul_left (Commute.sum_left _ _ _ fun s hs => Commute.smul_left ?_ _) _
      have hsA : P.pattern s = false := (Finset.mem_filter.1 hs).2.1
      have hne := hS_A addr ha s hsA
      have href := hS_ref addr ha
      have h1 := (commute_op1_envRegOp_of_ne_cfg P rL hrL oL hoL hne M (ordSignOp k)).symm
      have h2 := (commute_op1_envRegOp_of_ne_cfg P rL hrL oL hoL hne M (ordPairOp (P.pattern s) 1)).symm
      have h3 : Commute (Ji ℛ des P.pattern a s r .ref) (ℛ.op1 addr M) := by
        rw [Ji, sampleJ_eq ℛ (by simp)]
        refine Commute.smul_left ?_ _
        have hC := ℛ.op1_commute hne.1.symm (Cu des P.pattern a s r) M
        have hR := ℛ.op1_commute href.symm
        have hB : Commute (ℛ.bellAt .ref (.slotIn s)) (ℛ.op1 addr M) := by
          rw [ℛ.bellAt_eq_sum_pauli (by simp)]
          exact Commute.smul_left (Commute.sum_left _ _ _ fun N _ =>
            (hR _ M).mul_left (ℛ.op1_commute hne.1.symm _ M)) _
        have hO : Commute (ℛ.op2 .ref (.slotIn s) 1) (ℛ.op1 addr M) := by
          rw [ℛ.op2_one (by simp)]
          exact (hR 1 M).mul_left (ℛ.op1_commute hne.1.symm 1 M)
        exact (hC.mul_left (hB.sub_left (hO.smul_left _))).mul_left hC
      have h4 := ℛ.op1_commute hne.2.symm (Rv des P.pattern a s r * Matrix.single i l 1 * Rv des P.pattern a s r) M
      exact ((h1.mul_left h2).mul_left h3).mul_left h4
    have hGij_eq : ∀ i j : TC.Dat k, Gij i j = ∑ l : TC.Dat k, (Fb l i)ᴴ * Fb l j := by
      intro i j; ext ω ω'
      change ((FYExt P R oL rL hoL hrL des a r)ᴴ * FYExt P R oL rL hoL hrL des a r) (i, ω) (j, ω') = _
      rw [hdecomp.1, Matrix.conjTranspose_sum, Matrix.sum_mul]
      simp_rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, star_one,
        ← Matrix.mul_kronecker_mul, Matrix.sum_apply]
      rw [Finset.sum_comm]
      have hsmul0 : ∀ {x₁ x₂ y₁ y₂ : TC.Dat k}, x₂ ≠ y₁ →
          Matrix.single x₁ x₂ (1 : ℂ) * Matrix.single y₁ y₂ (1 : ℂ) = 0 := fun hne => by
        ext x y; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun z _ => by split_ifs <;> simp_all
      calc ∑ l : TC.Dat k, ∑ a₀ : TC.Dat k, ∑ a' : TC.Dat k, ∑ b : TC.Dat k,
              ((Matrix.single l a₀ 1 * Matrix.single a' b 1) ⊗ₖ ((Fb a₀ l)ᴴ * Fb a' b)) (i, ω) (j, ω')
          = ∑ a₀ : TC.Dat k, ((Fb a₀ i)ᴴ * Fb a₀ j) ω ω' := by
            rw [Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl fun a₀ _ => ?_
              rw [Finset.sum_eq_single a₀]
              · rw [Finset.sum_eq_single j]
                · simp [Matrix.kroneckerMap_apply, Matrix.single_mul_single_same, Matrix.single_apply]
                · intro b _ hb
                  simp [Matrix.kroneckerMap_apply, Matrix.single_mul_single_same, Matrix.single_apply, hb]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro a' _ ha'
                refine Finset.sum_eq_zero fun b _ => ?_
                rw [hsmul0 (Ne.symm ha')]; simp [Matrix.kroneckerMap_apply]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro l _ hl
              refine Finset.sum_eq_zero fun a₀ _ => Finset.sum_eq_zero fun a' _ =>
                Finset.sum_eq_zero fun b _ => ?_
              by_cases h1' : a₀ = a'
              · subst h1'
                simp [Matrix.kroneckerMap_apply, Matrix.single_mul_single_same, Matrix.single_apply, hl]
              · rw [hsmul0 h1']; simp [Matrix.kroneckerMap_apply]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = _ := by simp [Matrix.sum_apply]
    have hGij_comm : ∀ i j : TC.Dat k, ∀ addr ∈ S, ∀ M : CMatrix (TC.Dat k),
        Commute (Gij i j) (ℛ.op1 addr M) := fun i j addr ha M => by
      rw [hGij_eq]
      refine Commute.sum_left _ _ _ fun l _ => ?_
      have h1 : Commute (Fb l i)ᴴ (ℛ.op1 addr M) := by
        have hc := congrArg Matrix.conjTranspose (hFb_comm l i addr ha Mᴴ).symm.eq
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ℛ.op1_conjTranspose] using hc
      exact h1.mul_left (hFb_comm l j addr ha M)
    have hLHS : (∑ addr ∈ S, ∑ ω, ‖(FYSample P R oL rL hoL hrL des a addr r *ᵥ w) ω‖ ^ 2 : ℝ) =
        (∑ i : TC.Dat k, ∑ j : TC.Dat k,
          star w ⬝ᵥ ((Gij i j * ∑ addr ∈ S, ℛ.op1 addr (Matrix.single i j 1)) *ᵥ w)).re := by
      have hterm : ∀ addr ∈ S,
          (∑ ω, ‖(FYSample P R oL rL hoL hrL des a addr r *ᵥ w) ω‖ ^ 2 : ℝ) =
            (∑ i : TC.Dat k, ∑ j : TC.Dat k,
              star w ⬝ᵥ ((Gij i j * ℛ.op1 addr (Matrix.single i j 1)) *ᵥ w)).re := by
        intro addr ha
        rw [show (∑ ω, ‖(FYSample P R oL rL hoL hrL des a addr r *ᵥ w) ω‖ ^ 2 : ℝ) =
            (star (FYSample P R oL rL hoL hrL des a addr r *ᵥ w) ⬝ᵥ
              (FYSample P R oL rL hoL hrL des a addr r *ᵥ w)).re by
              simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
                Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm],
          Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec]
        congr 1
        have hmat : (FYSample P R oL rL hoL hrL des a addr r)ᴴ *
            FYSample P R oL rL hoL hrL des a addr r =
            ∑ i : TC.Dat k, ∑ j : TC.Dat k, Gij i j * ℛ.op1 addr (Matrix.single i j 1) := by
          rw [hdecomp.2 addr (hS_A addr ha) (hS_ref addr ha), Matrix.conjTranspose_sum,
            Matrix.sum_mul]
          simp_rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
            Matrix.conjTranspose_mul, TC.Regs.op1_conjTranspose, Matrix.conjTranspose_single, star_one]
          calc ∑ l : TC.Dat k, ∑ i : TC.Dat k, ∑ l' : TC.Dat k, ∑ j : TC.Dat k,
                  (Fb l i)ᴴ * ℛ.op1 addr (Matrix.single i l 1) *
                    (ℛ.op1 addr (Matrix.single l' j 1) * Fb l' j)
              = ∑ i : TC.Dat k, ∑ j : TC.Dat k, ∑ l : TC.Dat k,
                  (Fb l i)ᴴ * Fb l j * ℛ.op1 addr (Matrix.single i j 1) := by
                trans ∑ i : TC.Dat k, ∑ l : TC.Dat k, ∑ j : TC.Dat k,
                    (Fb l i)ᴴ * ℛ.op1 addr (Matrix.single i j 1) * Fb l j
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
                  rw [Finset.sum_eq_single l]
                  · refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ℛ.op1 addr _), ← ℛ.op1_mul,
                      Matrix.single_mul_single_same]; simp only [mul_one, ← Matrix.mul_assoc]
                  · intro l' _ hl'
                    refine Finset.sum_eq_zero fun j _ => ?_
                    have hs0 : Matrix.single i l (1 : ℂ) * Matrix.single l' j (1 : ℂ) = 0 := by
                      ext x y; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
                      refine Finset.sum_eq_zero fun z _ => ?_
                      by_cases h1 : i = x ∧ l = z
                      · rw [if_pos h1, if_neg (fun h2 => hl' (h2.1.trans h1.2.symm)), mul_zero]
                      · rw [if_neg h1, zero_mul]
                    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ℛ.op1 addr _), ← ℛ.op1_mul, hs0,
                      ℛ.op1_zero, Matrix.zero_mul, Matrix.mul_zero]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
                  rw [Matrix.mul_assoc, (hFb_comm l j addr ha (Matrix.single i j 1)).symm.eq,
                    ← Matrix.mul_assoc]
            _ = _ := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hGij_eq i j, Finset.sum_mul]
        rw [hmat]; simp_rw [Matrix.sum_mulVec, dotProduct_sum]
      rw [Finset.sum_congr rfl hterm, ← Complex.re_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mulVec, dotProduct_sum]
    rw [hLHS]
    have hstep1 : ∀ i j : TC.Dat k,
        star w ⬝ᵥ ((Gij i j * ∑ addr ∈ S, ℛ.op1 addr (Matrix.single i j 1)) *ᵥ w) =
          ∑ z' : Ω, star (ψ z') ⬝ᵥ
            ((Gij i j ⊗ₖ symOneBody m (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : CMatrix (TC.Dat k)))) *ᵥ
              ψ z') := by
      intro i j
      rw [← hG_inner i j (Gij i j) (hGij_comm i j)]
      have hc := symExtComp_kronecker_siteSum (k := m) (Gij i j) (Matrix.single i j (1 : ℂ))
      have hinv : SitePermInvariant (Gij i j ⊗ₖ siteSum m (Matrix.single i j (1 : ℂ))) := by
        intro σ; ext ⟨y₁, w₁⟩ ⟨y₂, w₂⟩
        simp only [Matrix.submatrix_apply, sitePermEquiv, Equiv.prodCongr_apply, Equiv.refl_apply,
          Matrix.kroneckerMap_apply, siteSum, Matrix.sum_apply]
        congr 1
        refine Finset.sum_nbij (fun t => σ.symm t) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => σ.symm.injective h)
          (fun t _ => ⟨σ t, Finset.mem_univ _, by simp⟩) fun t _ => ?_
        simp only [siteOp, Matrix.of_apply, permEquiv, Prod.map_apply, Equiv.trans_apply,
          Equiv.apply_symm_apply, QIT.precompPerm, Equiv.coe_fn_mk, Equiv.Perm.inv_def]
        have hiff : (∀ s : Fin m, s ≠ t →
              (QIT.tensorPowerEquiv m w₁) (σ.symm s) = (QIT.tensorPowerEquiv m w₂) (σ.symm s)) ↔
            (∀ s : Fin m, s ≠ σ.symm t →
              (QIT.tensorPowerEquiv m w₁) s = (QIT.tensorPowerEquiv m w₂) s) :=
          ⟨fun h s hs => by
            have := h (σ s) (fun heq => hs (by rw [← heq, Equiv.symm_apply_apply]))
            simpa only [Equiv.symm_apply_apply] using this,
           fun h s hs => h (σ.symm s) (fun heq => hs (σ.symm.injective heq))⟩
        by_cases hc : ∀ s : Fin m, s ≠ σ.symm t →
            (QIT.tensorPowerEquiv m w₁) s = (QIT.tensorPowerEquiv m w₂) s
        · rw [if_pos (hiff.2 hc), if_pos hc]
        · rw [if_neg (mt hiff.1 hc), if_neg hc]
      exact (hψ _ hinv).trans (by rw [hc]; rfl)
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hswap : ∑ z' : Ω, ∑ i : TC.Dat k, ∑ j : TC.Dat k,
          star (ψ z') ⬝ᵥ
            ((Gij i j ⊗ₖ symOneBody m (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : CMatrix (TC.Dat k)))) *ᵥ
              ψ z') =
        ∑ z' : Ω, ∫ g, star (gaussBra m g *ᵥ ψ z') ⬝ᵥ
          (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ (gaussBra m g *ᵥ ψ z')) ∂μ := by
      refine Finset.sum_congr rfl fun z' _ => ?_
      have hFint_ij : ∀ i j : TC.Dat k,
          GaussTsIntegrable m fun g => gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0) :=
        fun i j p p' => by
          have h1 := gaussTsIntegrable_gaussD_apply (c := TC.Dat k) m j i p p'
          have h2 := gaussTsIntegrable_const (ι := TC.Dat k × TC.Dat k) m
            (((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) p p'
          exact (h1.sub h2).congr (ae_of_all _ fun g => by simp [sub_mul])
      have hterm : ∀ i j : TC.Dat k,
          star (ψ z') ⬝ᵥ
            ((Gij i j ⊗ₖ symOneBody m (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : CMatrix (TC.Dat k)))) *ᵥ
              ψ z') =
          ∫ g, (gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) *
            (star (gaussBra m g *ᵥ ψ z') ⬝ᵥ (Gij i j *ᵥ (gaussBra m g *ᵥ ψ z'))) ∂μ := by
        intro i j
        have heq := gaussTs_entry_D (c := TC.Dat k) m i j
        rw [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat] at heq
        rw [← heq]
        exact (integral_gaussBra_kron_mulVec m (Gij i j) (hFint_ij i j) (ψ z')).symm
      simp_rw [hterm]
      trans ∫ g, ∑ i : TC.Dat k, ∑ j : TC.Dat k,
          (gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) *
            (star (gaussBra m g *ᵥ ψ z') ⬝ᵥ (Gij i j *ᵥ (gaussBra m g *ᵥ ψ z'))) ∂μ
      · simp_rw [← integral_finset_sum _ fun j _ => hint_gquad (Gij _ j) z' (hFint_ij _ j)]
        rw [← integral_finset_sum _ fun i _ =>
          integrable_finset_sum _ fun j _ => hint_gquad (Gij i j) z' (hFint_ij i j)]
      · refine integral_congr_ae (ae_of_all _ fun g => ?_)
        have hpt_swap : ∀ (v : Ω → ℂ),
            (∑ i : TC.Dat k, ∑ j : TC.Dat k,
              (gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) *
                (star v ⬝ᵥ (Gij i j *ᵥ v))) =
            star v ⬝ᵥ (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ v) := fun v => by
          have hswap4 : ∀ (f : TC.Dat k → TC.Dat k → Ω → Ω → ℂ),
              ∑ ω : Ω, ∑ ω' : Ω, ∑ i : TC.Dat k, ∑ j : TC.Dat k, f i j ω ω' =
              ∑ i : TC.Dat k, ∑ j : TC.Dat k, ∑ ω : Ω, ∑ ω' : Ω, f i j ω ω' := fun f => by
            rw [Finset.sum_congr rfl fun ω _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_congr rfl fun ω _ => Finset.sum_comm, Finset.sum_comm]
          symm
          simp only [ptrY, Gij, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
          rw [hswap4 (fun i j ω ω' => star v ω *
            ((gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if j = i then 1 else 0)) *
              G (i, ω) (j, ω') * v ω'))]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
          rw [show (if j = i then (1 : ℂ) else 0) = (if i = j then 1 else 0) by simp [eq_comm]]
          ring
        exact hpt_swap (gaussBra m g *ᵥ ψ z')
    simp_rw [Complex.re_sum]
    have hre : ∀ z' : Ω,
        (∫ g, star (gaussBra m g *ᵥ ψ z') ⬝ᵥ
          (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ (gaussBra m g *ᵥ ψ z')) ∂μ).re =
        ∫ g, (star (gaussBra m g *ᵥ ψ z') ⬝ᵥ
          (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ (gaussBra m g *ᵥ ψ z'))).re ∂μ := by
      intro z'
      have hint : Integrable (fun g => star (gaussBra m g *ᵥ ψ z') ⬝ᵥ
          (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ (gaussBra m g *ᵥ ψ z'))) μ := by
        have heq_fn : (fun g => star (gaussBra m g *ᵥ ψ z') ⬝ᵥ
            (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ (gaussBra m g *ᵥ ψ z'))) =
            fun g => ∑ i : TC.Dat k, ∑ j : TC.Dat k,
              (gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) *
                (star (gaussBra m g *ᵥ ψ z') ⬝ᵥ (Gij i j *ᵥ (gaussBra m g *ᵥ ψ z'))) := by
          funext g
          have hpt_swap : ∀ (v : Ω → ℂ),
              star v ⬝ᵥ (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ v) =
              ∑ i : TC.Dat k, ∑ j : TC.Dat k,
                (gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) *
                  (star v ⬝ᵥ (Gij i j *ᵥ v)) := fun v => by
            have hswap4 : ∀ (f : TC.Dat k → TC.Dat k → Ω → Ω → ℂ),
                ∑ ω : Ω, ∑ ω' : Ω, ∑ i : TC.Dat k, ∑ j : TC.Dat k, f i j ω ω' =
                ∑ i : TC.Dat k, ∑ j : TC.Dat k, ∑ ω : Ω, ∑ ω' : Ω, f i j ω ω' := fun f => by
              rw [Finset.sum_congr rfl fun ω _ => Finset.sum_comm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_congr rfl fun ω _ => Finset.sum_comm, Finset.sum_comm]
            simp only [ptrY, Gij, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
              Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
            rw [hswap4 (fun i j ω ω' => star v ω *
              ((gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if j = i then 1 else 0)) *
                G (i, ω) (j, ω') * v ω'))]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
            rw [show (if j = i then (1 : ℂ) else 0) = (if i = j then 1 else 0) by simp [eq_comm]]
            ring
          exact hpt_swap (gaussBra m g *ᵥ ψ z')
        rw [heq_fn]
        exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
          hint_gquad (Gij i j) z' (fun p p' =>
            ((gaussTsIntegrable_gaussD_apply (c := TC.Dat k) m j i p p').sub
              (gaussTsIntegrable_const m (((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) p p')).congr
              (ae_of_all _ fun g => by simp [sub_mul]))
      exact (Complex.reCLM.integral_comp_comm hint).symm
    have hlhs_swap : ∑ j : TC.Dat k, ∑ i : TC.Dat k, ∑ z' : Ω,
          (star (ψ z') ⬝ᵥ
            ((Gij i j ⊗ₖ symOneBody m (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : CMatrix (TC.Dat k)))) *ᵥ
              ψ z')).re =
        (∑ z' : Ω, ∑ i : TC.Dat k, ∑ j : TC.Dat k,
          star (ψ z') ⬝ᵥ
            ((Gij i j ⊗ₖ symOneBody m (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : CMatrix (TC.Dat k)))) *ᵥ
              ψ z')).re := by
      rw [Complex.re_sum]
      simp_rw [Complex.re_sum]
      rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [show (∑ x : TC.Dat k, ∑ x_1 : TC.Dat k, ∑ i : Ω,
          (star (ψ i) ⬝ᵥ
            ((Gij x_1 x ⊗ₖ symOneBody m (Matrix.single x_1 x (1 : ℂ) ⊗ₖ (1 : CMatrix (TC.Dat k)))) *ᵥ
              ψ i)).re) =
        ∑ z' : Ω, ∑ i : TC.Dat k, ∑ j : TC.Dat k,
          (star (ψ z') ⬝ᵥ
            ((Gij i j ⊗ₖ symOneBody m (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : CMatrix (TC.Dat k)))) *ᵥ
              ψ z')).re by
        simpa only [Complex.re_sum] using hlhs_swap]
    simp_rw [← Complex.re_sum]
    rw [hswap, Complex.re_sum]
    exact Finset.sum_congr rfl fun z' _ => hre z'

set_option maxHeartbeats 1200000 in
/-- **`F_resolution` after dropping `-n I` and splitting on `Tr D_B ≤ 13 m`** (`[H21]` (7)–(8),
FL36): exposes `ψ` with both the bounded-trace `1/4`-net integral and the tail bound `≤ 10⁶ * ‖w‖²`
(since `4 m * (400 m)² * exp(-(3/2) m) ≤ 10⁶`). -/
theorem F_resolution_le_net {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 160)
    (r : SampleSeq P.L des)
    (S : Finset (TC.Addr P.L)) (hScard : S.card ≤ 2 * HP.m)
    (hS_ref : ∀ addr ∈ S, addr ≠ .ref)
    (hS_A : ∀ addr ∈ S, ∀ s : Fin P.L, P.pattern s = false →
      addr ≠ .slotIn s ∧ addr ≠ .slotOut s)
    (w : LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k) → ℂ)
    (hsupp : regPresProj (TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL)
      S *ᵥ w = w) :
    let Ω := LC.OmegaOut P R (LC.Lab2 k) (LC.Lab2 k)
    let ℛ := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k) oL rL hoL hrL
    let μ := cgaussPi (TC.Dat k × TC.Dat k)
    ∃ ψ : Ω → Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card → ℂ,
      (∀ Q_A : CMatrix Ω,
        (∀ addr ∈ S, ∀ M : CMatrix (TC.Dat k), Commute Q_A (ℛ.op1 addr M)) →
        ∑ z' : Ω, ∫ g, ∑ ω, ‖(Q_A *ᵥ (gaussBra S.card g *ᵥ ψ z')) ω‖ ^ 2 ∂μ =
          ∑ ω, ‖(Q_A *ᵥ w) ω‖ ^ 2) ∧
      (∑ addr ∈ S, ∑ ω, ‖(FYSample P R oL rL hoL hrL des HP.a addr r *ᵥ w) ω‖ ^ 2 ≤
        26 * (HP.m : ℝ) *
          (∑ z' : Ω, ∫ g,
            (sphereNet (TC.Dat k)).sup' (sphereNet_nonempty (ι := TC.Dat k)) (fun z =>
              ∑ p : TC.Dat k × Ω,
                ‖(FYExt P R oL rL hoL hrL des HP.a r *ᵥ
                  (fun q => WithLp.ofLp z q.1 * (gaussBra S.card g *ᵥ ψ z') q.2)) p‖ ^ 2)
            ∂μ) +
        (2 : ℝ) * 10 ^ 6 * ∑ ω, ‖w ω‖ ^ 2) := by
  intro Ω ℛ μ
  haveI : Nonempty (TC.Dat k) := ⟨fun _ => 0⟩
  obtain ⟨ψ, hQA, hres⟩ := F_resolution P oL rL hoL hrL des HP.a r S hS_ref hS_A w hsupp
  refine ⟨ψ, hQA, ?_⟩
  rw [hres]
  set F := FYExt P R oL rL hoL hrL des HP.a r
  set G := GExt P R oL rL hoL hrL des HP.a r
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have h1 : (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
    have h2 := mul_le_mul_of_nonneg_left h1 HP.a_pos.le
    have h3 : HP.a * (2 * (HP.m : ℝ)) = 2 * cs.lam * (2 : ℝ) ^ k := by
      rw [TC.HighParams.a, TC.HighParams.T₀, HP.hm]
      have hb : HP.b ≠ 0 := (lt_of_lt_of_le (by positivity) HP.n_le_b).ne'
      have h2p : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      rw [h4]; field_simp [hb, h2p]
    linarith
  have hF_norm : ‖F‖ ≤ 400 * (HP.m : ℝ) := by
    calc ‖F‖ ≤ 200 * (P.L : ℝ) :=
          norm_FYExt_le P R oL rL hoL hrL des HP.a HP.a_pos.le cs.lam_pos.le (by linarith) hbd r
      _ ≤ 200 * (2 * (HP.m : ℝ)) := by gcongr; exact_mod_cast hL
      _ = 400 * (HP.m : ℝ) := by ring
  have hper_z : ∀ z' : Ω,
      ∫ g, (star (gaussBra S.card g *ᵥ ψ z') ⬝ᵥ
          (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ (gaussBra S.card g *ᵥ ψ z'))).re ∂μ ≤
        26 * (HP.m : ℝ) *
          (∫ g, (sphereNet (TC.Dat k)).sup' (sphereNet_nonempty (ι := TC.Dat k)) (fun z =>
              ∑ p : TC.Dat k × Ω,
                ‖(F *ᵥ (fun q => WithLp.ofLp z q.1 * (gaussBra S.card g *ᵥ ψ z') q.2)) p‖ ^ 2) ∂μ) +
        (2 : ℝ) * 10 ^ 6 * ∑ i, ‖ψ z' i‖ ^ 2 := by
    intro z'
    let η (g : TC.Dat k × TC.Dat k → ℂ) := gaussBra S.card g *ᵥ ψ z'
    let supTerm (g : TC.Dat k × TC.Dat k → ℂ) : ℝ :=
      (sphereNet (TC.Dat k)).sup' (sphereNet_nonempty (ι := TC.Dat k)) (fun z =>
        ∑ p : TC.Dat k × Ω, ‖(F *ᵥ (fun q => WithLp.ofLp z q.1 * η g q.2)) p‖ ^ 2)
    let E₂ : Set (TC.Dat k × TC.Dat k → ℂ) := {g | 13 * (HP.m : ℝ) < ((gaussD g).trace).re}
    have hpt : ∀ g,
        (star (η g) ⬝ᵥ (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ η g)).re ≤
          26 * (HP.m : ℝ) * supTerm g +
          E₂.indicator (fun g => gaussNormSq g * (400 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖η g ω‖ ^ 2) g := by
      intro g
      have hdrop : (star (η g) ⬝ᵥ (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ η g)).re ≤
          (star (η g) ⬝ᵥ (ptrY (gaussD g) G *ᵥ η g)).re := by
        have hsub : ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G =
            ptrY (gaussD g) G - ((2 : ℝ) ^ k : ℂ) • ptrY (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) G := by
          ext ω ω'; simp [ptrY, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc]
        rw [hsub, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul,
          show ((2 : ℝ) ^ k : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
        have hnn : 0 ≤ (star (η g) ⬝ᵥ (ptrY 1 G *ᵥ η g)).re :=
          (Complex.nonneg_iff.1 ((ptrY_one_posSemidef (Matrix.posSemidef_conjTranspose_mul_self F)).dotProduct_mulVec_nonneg _)).1
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      have hsup_nn : 0 ≤ supTerm g := by
        obtain ⟨z₀, hz₀⟩ := sphereNet_nonempty (ι := TC.Dat k)
        exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
          (Finset.le_sup' (fun z : EuclideanSpace ℂ (TC.Dat k) => ∑ p : TC.Dat k × Ω,
            ‖(F *ᵥ (fun q => z.ofLp q.1 * η g q.2)) p‖ ^ 2) hz₀)
      by_cases hg : g ∈ E₂
      · rw [Set.indicator_of_mem hg]
        refine hdrop.trans (le_add_of_nonneg_of_le (by positivity) ?_)
        refine (ptrY_quad_le_trace_mul_norm_sq (gaussD_posSemidef g) F (η g)).trans ?_
        rw [trace_gaussD_eq_gaussNormSq, Complex.ofReal_re, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg F) hF_norm 2)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (gaussNormSq_nonneg g)
      · rw [Set.indicator_of_notMem hg, add_zero]
        refine hdrop.trans ?_
        have htr_le : ((gaussD g).trace).re ≤ 13 * (HP.m : ℝ) := le_of_not_gt hg
        calc (star (η g) ⬝ᵥ (ptrY (gaussD g) G *ᵥ η g)).re
            ≤ ((gaussD g).trace).re * (2 * supTerm g) :=
              ptrY_quad_le_trace_mul_net (gaussD_posSemidef g) F (η g)
          _ ≤ (13 * (HP.m : ℝ)) * (2 * supTerm g) := by gcongr
          _ = 26 * (HP.m : ℝ) * supTerm g := by ring
    have htail : ∫ g, E₂.indicator (fun g => gaussNormSq g * (400 * (HP.m : ℝ)) ^ 2 *
          ∑ ω, ‖η g ω‖ ^ 2) g ∂μ ≤
        (2 : ℝ) * 10 ^ 6 * ∑ i, ‖ψ z' i‖ ^ 2 := by
      let ν := gaussNu S.card (ψ z')
      have hrew : ∫ g, E₂.indicator (fun g => gaussNormSq g * (400 * (HP.m : ℝ)) ^ 2 *
            ∑ ω, ‖η g ω‖ ^ 2) g ∂μ =
          (400 * (HP.m : ℝ)) ^ 2 * ∫ g, E₂.indicator gaussNormSq g ∂ν := by
        rw [integral_gaussNu, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        by_cases hg : g ∈ E₂ <;> simp [hg, η]; ring
      rw [hrew]
      have h1b : (1 : ℝ) ≤ HP.b := le_trans (one_le_pow₀ (by norm_num)) HP.n_le_b
      have hm1 : (1 : ℝ) ≤ (HP.m : ℝ) := by
        rw [HP.hm]
        exact one_le_mul_of_one_le_of_one_le h1b (one_le_pow₀ (by norm_num))
      have hsum_le : ((2 : ℝ) ^ k) ^ 2 + (S.card : ℝ) ≤ 3 * (HP.m : ℝ) := by
        have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h4m : (4 : ℝ) ^ k ≤ (HP.m : ℝ) := by
          rw [HP.hm]; nlinarith [h1b, show (0 : ℝ) < (4 : ℝ) ^ k by positivity]
        have hS' : (S.card : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hScard
        linarith
      have hE₂_sub : E₂ ⊆ {g | (Fintype.card (TC.Dat k) : ℝ) ^ 2 + (S.card : ℝ) +
          10 * (HP.m : ℝ) ≤ ((gaussD g).trace).re} := fun g hg => by
        have hc : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by
          rw [LC.card_bits, Nat.cast_pow, Nat.cast_ofNat]
        change 13 * (HP.m : ℝ) < ((gaussD g).trace).re at hg
        rw [hc]
        exact (by linarith [hsum_le] : ((2 : ℝ) ^ k) ^ 2 + (S.card : ℝ) + 10 * (HP.m : ℝ) ≤ 13 * (HP.m : ℝ)).trans hg.le
      have hmeas_E₂ : ν.real E₂ ≤ (∑ i, ‖ψ z' i‖ ^ 2) * Real.exp (-(3 * (HP.m : ℝ))) := by
        refine (measureReal_mono hE₂_sub).trans ((trace_tail_gaussD S.card (ψ z') (by positivity)).trans ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hc : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by
          rw [LC.card_bits, Nat.cast_pow, Nat.cast_ofNat]
        rw [hc]
        have hD : 0 < 2 * (((2 : ℝ) ^ k) ^ 2 + (S.card : ℝ) + 10 * (HP.m : ℝ)) := by positivity
        rw [neg_le_neg_iff, le_div_iff₀ hD]
        nlinarith
      have hE₂_meas : MeasurableSet E₂ :=
        measurableSet_lt measurable_const <| by
          have hcont : Continuous fun g : TC.Dat k × TC.Dat k → ℂ => ((gaussD g).trace).re := by
            simp_rw [trace_gaussD_eq_gaussNormSq, Complex.ofReal_re, gaussNormSq]
            exact continuous_finset_sum _ fun x _ => (continuous_apply x).norm.pow 2
          exact hcont.measurable
      have hpoly_norm : ∀ (p p' : TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) (g : TC.Dat k × TC.Dat k → ℂ),
          ‖gaussQ S.card g p * starRingEnd ℂ (gaussQ S.card g p')‖ ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) := by
        intro p p' g
        have hq : ∀ r : TensorPowerProfile (TC.Dat k × TC.Dat k) S.card,
            ‖gaussQ S.card g r‖ ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ S.card := fun r => by
          unfold gaussQ
          rw [norm_div, norm_prod, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hden : (1 : ℝ) ≤ Real.sqrt (∏ x, (Nat.factorial (r.1 x) : ℝ)) :=
            Real.one_le_sqrt.2 (Finset.one_le_prod fun x _ => by exact_mod_cast Nat.factorial_pos (r.1 x))
          refine (div_le_self (Finset.prod_nonneg fun _ _ => norm_nonneg _) hden).trans ?_
          calc ∏ x, ‖g x ^ r.1 x‖
              = ∏ x, ‖g x‖ ^ r.1 x := Finset.prod_congr rfl fun x _ => norm_pow _ _
            _ ≤ ∏ x, (1 + ∑ y, ‖g y‖ ^ 2) ^ r.1 x := Finset.prod_le_prod (fun _ _ => by positivity) fun x _ => by
                gcongr
                have hx := Finset.single_le_sum (fun y _ => sq_nonneg ‖g y‖) (Finset.mem_univ x)
                nlinarith [sq_nonneg (‖g x‖ - 1)]
            _ = (1 + ∑ y, ‖g y‖ ^ 2) ^ (∑ x, r.1 x) := by rw [← Finset.prod_pow_eq_pow_sum]
            _ = (1 + ∑ y, ‖g y‖ ^ 2) ^ S.card := by
                rw [show ∑ x, r.1 x = S.card from by
                  obtain ⟨w, hw⟩ := (QIT.mem_tensorPowerTypeProfiles S.card r.1).mp r.2
                  rw [← hw]; exact QIT.tensorPowerTypeProfile_sum S.card w]
        rw [norm_mul, Complex.norm_conj, two_mul, pow_add]
        exact mul_le_mul (hq p) (hq p') (norm_nonneg _) (by positivity)
      have hnsq_poly : ∀ g : TC.Dat k × TC.Dat k → ℂ, gaussNormSq g ≤ 1 + ∑ x, ‖g x‖ ^ 2 := fun g => by
        unfold gaussNormSq; linarith
      have hint_nsq2 : GaussTsIntegrable S.card fun g : TC.Dat k × TC.Dat k → ℂ =>
          ((gaussNormSq g ^ 2 : ℝ) : ℂ) := fun p p' => by
        refine integrable_cgaussPi_of_norm_le_poly (C := 1) (m := 2 + 2 * S.card) ?_ fun g => ?_
        · exact ((by
            have hc1 : Continuous fun g : TC.Dat k × TC.Dat k → ℂ => gaussNormSq g :=
              continuous_finset_sum _ fun x _ => (continuous_apply x).norm.pow 2
            exact (Complex.continuous_ofReal.comp (hc1.pow 2)).mul
              ((continuous_gaussQ S.card p).mul (Complex.continuous_conj.comp (continuous_gaussQ S.card p'))) :
            Continuous _).aestronglyMeasurable)
        · rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_add]
          exact mul_le_mul (by
            have h1 := hnsq_poly g
            nlinarith [gaussNormSq_nonneg g]) (hpoly_norm p p' g) (norm_nonneg _) (by positivity)
      have hmom : ∫ g, gaussNormSq g ^ 2 ∂ν ≤ 12 * (HP.m : ℝ) ^ 2 * ∑ i, ‖ψ z' i‖ ^ 2 := by
        rw [integral_gaussNu_eq_inner S.card (ψ z') hint_nsq2, gaussTs_gaussNormSq_sq_prod]
        have hc : (Fintype.card (TC.Dat k) : ℝ) = (2 : ℝ) ^ k := by
          rw [TC.card_dat, Nat.cast_pow, Nat.cast_ofNat]
        have hnorm_sq : ∀ v : Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card → ℂ,
            (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := fun v => by
          simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
            Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]
        simp only [Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hnorm_sq]
        rw [show (((Fintype.card (TC.Dat k) ^ 2 + S.card) *
            (Fintype.card (TC.Dat k) ^ 2 + S.card + 1) : ℕ) : ℝ) =
            (((2 : ℝ) ^ k) ^ 2 + (S.card : ℝ)) * (((2 : ℝ) ^ k) ^ 2 + (S.card : ℝ) + 1) from by
              push_cast; rw [hc]]
        have hnn : 0 ≤ ∑ i, ‖ψ z' i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul_of_nonneg_right (by nlinarith [hsum_le, hm1]) hnn
      have hη_poly : ∀ g, ∑ ω, ‖η g ω‖ ^ 2 ≤
          (Fintype.card (Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) *
            (∑ i, ‖ψ z' i‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) := by
        intro g
        have hq : ∀ r : TensorPowerProfile (TC.Dat k × TC.Dat k) S.card,
            ‖gaussQ S.card g r‖ ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ S.card := fun r => by
          unfold gaussQ
          rw [norm_div, norm_prod, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hden : (1 : ℝ) ≤ Real.sqrt (∏ x, (Nat.factorial (r.1 x) : ℝ)) :=
            Real.one_le_sqrt.2 (Finset.one_le_prod fun x _ => by exact_mod_cast Nat.factorial_pos (r.1 x))
          refine (div_le_self (Finset.prod_nonneg fun _ _ => norm_nonneg _) hden).trans ?_
          calc ∏ x, ‖g x ^ r.1 x‖ = ∏ x, ‖g x‖ ^ r.1 x := Finset.prod_congr rfl fun _ _ => norm_pow _ _
            _ ≤ ∏ x, (1 + ∑ y, ‖g y‖ ^ 2) ^ r.1 x := Finset.prod_le_prod (fun _ _ => by positivity) fun x _ => by
                gcongr
                have hx := Finset.single_le_sum (fun y _ => sq_nonneg ‖g y‖) (Finset.mem_univ x)
                nlinarith [sq_nonneg (‖g x‖ - 1)]
            _ = (1 + ∑ y, ‖g y‖ ^ 2) ^ (∑ x, r.1 x) := by rw [← Finset.prod_pow_eq_pow_sum]
            _ = (1 + ∑ y, ‖g y‖ ^ 2) ^ S.card := by
                rw [show ∑ x, r.1 x = S.card from by
                  obtain ⟨w, hw⟩ := (QIT.mem_tensorPowerTypeProfiles S.card r.1).mp r.2
                  rw [← hw]; exact QIT.tensorPowerTypeProfile_sum S.card w]
        have hstep : ∀ ω, ‖η g ω‖ ^ 2 ≤
            (Fintype.card (TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) *
              (∑ r, ‖ψ z' (ω, r)‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) := fun ω => by
          dsimp only [η]
          rw [gaussBra_mulVec_apply]
          calc ‖∑ r, starRingEnd ℂ (gaussQ S.card g r) * ψ z' (ω, r)‖ ^ 2
              ≤ (∑ r, ‖starRingEnd ℂ (gaussQ S.card g r) * ψ z' (ω, r)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ ≤ (∑ r, (1 + ∑ x, ‖g x‖ ^ 2) ^ S.card * ‖ψ z' (ω, r)‖) ^ 2 :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
                  (Finset.sum_le_sum fun r _ => by
                    rw [norm_mul, Complex.norm_conj]
                    exact mul_le_mul_of_nonneg_right (hq r) (norm_nonneg _)) 2
            _ = (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) * (∑ r, ‖ψ z' (ω, r)‖) ^ 2 := by
                rw [← Finset.mul_sum, mul_pow, ← pow_mul, mul_comm S.card 2]
            _ ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) *
                  ((Fintype.card (TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) *
                    ∑ r, ‖ψ z' (ω, r)‖ ^ 2) := by
                gcongr
                simpa [Finset.card_univ] using Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
                  (f := fun _ => (1 : ℝ)) (g := fun r => ‖ψ z' (ω, r)‖)
            _ = _ := by ring
        rcases isEmpty_or_nonempty Ω with hE | hN
        · haveI := hE; simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
        · calc ∑ ω, ‖η g ω‖ ^ 2
              ≤ ∑ ω, (Fintype.card (TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) *
                  (∑ r, ‖ψ z' (ω, r)‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) :=
                Finset.sum_le_sum fun ω _ => hstep ω
            _ = (Fintype.card (TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) *
                  (∑ i, ‖ψ z' i‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]; congr 2
                exact (Fintype.sum_prod_type fun i : Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card =>
                  ‖ψ z' i‖ ^ 2).symm
            _ ≤ _ := by
                have hc : (Fintype.card (TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) ≤
                    (Fintype.card (Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) := by
                  exact_mod_cast (by
                    rw [Fintype.card_prod]
                    exact Nat.le_mul_of_pos_left _ Fintype.card_pos)
                gcongr
      have hint_nsq_mu : ∀ d : ℕ, Integrable (fun g => gaussNormSq g ^ d * ∑ ω, ‖η g ω‖ ^ 2) μ := by
        intro d
        set C := (Fintype.card (Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) * ∑ i, ‖ψ z' i‖ ^ 2
        refine integrable_cgaussPi_of_norm_le_poly (C := C) (m := d + 2 * S.card) ?_ fun g => ?_
        · have hc1 : Continuous fun g : TC.Dat k × TC.Dat k → ℂ => gaussNormSq g :=
            continuous_finset_sum _ fun x _ => (continuous_apply x).norm.pow 2
          have hc2 : Continuous fun g : TC.Dat k × TC.Dat k → ℂ => ∑ ω, ‖η g ω‖ ^ 2 :=
            continuous_finset_sum _ fun ω _ => by
              simp_rw [η, gaussBra_mulVec_apply]
              exact (continuous_finset_sum _ fun r _ =>
                (Complex.continuous_conj.comp (continuous_gaussQ S.card r)).mul continuous_const).norm.pow 2
          exact ((hc1.pow d).mul hc2).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (gaussNormSq_nonneg g) _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)), pow_add]
          calc gaussNormSq g ^ d * ∑ ω, ‖η g ω‖ ^ 2
              ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ d * (C * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card)) :=
                mul_le_mul (pow_le_pow_left₀ (gaussNormSq_nonneg g) (hnsq_poly g) d) (hη_poly g)
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            _ = C * ((1 + ∑ x, ‖g x‖ ^ 2) ^ d * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card)) := by ring
      have hint_nu_of_mu : ∀ {f : (TC.Dat k × TC.Dat k → ℂ) → ℝ},
          Integrable (fun g => f g * ∑ ω, ‖η g ω‖ ^ 2) μ → Integrable f ν := fun hf => by
        have hmeas_d : Measurable fun g : TC.Dat k × TC.Dat k → ℂ =>
            ENNReal.ofReal (∑ ω, ‖η g ω‖ ^ 2) := by
          refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun ω _ => ?_)
          simp_rw [η, gaussBra_mulVec_apply]
          exact ((continuous_finset_sum _ fun r _ =>
            (Complex.continuous_conj.comp (continuous_gaussQ S.card r)).mul continuous_const).measurable.norm).pow_const 2
        rw [show ν = μ.withDensity (fun g => ENNReal.ofReal (∑ ω, ‖η g ω‖ ^ 2)) from rfl,
          integrable_withDensity_iff_integrable_smul' hmeas_d (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine hf.congr (ae_of_all _ fun g => ?_)
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_comm]
      have hint_f1 : Integrable gaussNormSq ν := hint_nu_of_mu (hint_nsq_mu 1 |> fun h => by simpa using h)
      have hint_f2 : Integrable (fun g => gaussNormSq g ^ 2) ν := hint_nu_of_mu (hint_nsq_mu 2)
      have hint_ind_f : Integrable (E₂.indicator gaussNormSq) ν := hint_f1.indicator hE₂_meas
      have hint_ind_1 : Integrable (E₂.indicator (fun _ => (1 : ℝ))) ν := by
        haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal
          (integrable_normSq_gaussBra S.card (ψ z')).2
        exact (integrable_const (1 : ℝ)).indicator hE₂_meas
      have hcs : ∫ g, E₂.indicator gaussNormSq g ∂ν ≤
          Real.sqrt (∫ g, gaussNormSq g ^ 2 ∂ν) * Real.sqrt (ν.real E₂) := by
        set I2 := ∫ g, gaussNormSq g ^ 2 ∂ν
        set pE := ν.real E₂
        have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => sq_nonneg _
        have hpE_nn : 0 ≤ pE := measureReal_nonneg
        have ham : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
            2 * s * t * ∫ g, E₂.indicator gaussNormSq g ∂ν ≤ s ^ 2 * I2 + t ^ 2 * pE := by
          intro s t _ _
          have h0 : 0 ≤ ∫ g, (s * gaussNormSq g - t * E₂.indicator (fun _ => (1 : ℝ)) g) ^ 2 ∂ν :=
            integral_nonneg fun _ => sq_nonneg _
          have hexp : ∀ g, (s * gaussNormSq g - t * E₂.indicator (fun _ => (1 : ℝ)) g) ^ 2 =
              s ^ 2 * gaussNormSq g ^ 2 + t ^ 2 * E₂.indicator (fun _ => (1 : ℝ)) g -
              2 * s * t * E₂.indicator gaussNormSq g := fun g => by
            by_cases hg : g ∈ E₂ <;> simp [hg] <;> ring
          simp_rw [hexp] at h0
          have hsub := integral_sub ((hint_f2.const_mul (s ^ 2)).add (hint_ind_1.const_mul (t ^ 2)))
            (hint_ind_f.const_mul (2 * s * t))
          have hadd := integral_add (hint_f2.const_mul (s ^ 2)) (hint_ind_1.const_mul (t ^ 2))
          dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
          rw [hsub, hadd, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_indicator_const (1 : ℝ) hE₂_meas, smul_eq_mul, mul_one] at h0
          linarith
        by_cases hI2 : I2 = 0
        · rw [hI2, Real.sqrt_zero, zero_mul]
          have hle : ∀ s : ℝ, 0 ≤ s → 2 * s * ∫ g, E₂.indicator gaussNormSq g ∂ν ≤ pE := fun s hs => by
            simpa [hI2] using ham s 1 hs zero_le_one
          by_contra hpos; push_neg at hpos
          have := hle ((pE + 1) / (2 * ∫ g, E₂.indicator gaussNormSq g ∂ν)) (by positivity)
          have hne : (∫ g, E₂.indicator gaussNormSq g ∂ν) ≠ 0 := hpos.ne'
          field_simp [hne] at this; linarith
        · by_cases hpE : pE = 0
          · rw [hpE, Real.sqrt_zero, mul_zero]
            have hle : ∀ t : ℝ, 0 ≤ t → 2 * t * ∫ g, E₂.indicator gaussNormSq g ∂ν ≤ I2 := fun t ht => by
              simpa [hpE] using ham 1 t zero_le_one ht
            by_contra hpos; push_neg at hpos
            have := hle ((I2 + 1) / (2 * ∫ g, E₂.indicator gaussNormSq g ∂ν)) (by positivity)
            have hne : (∫ g, E₂.indicator gaussNormSq g ∂ν) ≠ 0 := hpos.ne'
            field_simp [hne] at this; linarith
          · have hI2_pos : 0 < I2 := lt_of_le_of_ne hI2_nn (Ne.symm hI2)
            have hpE_pos : 0 < pE := lt_of_le_of_ne hpE_nn (Ne.symm hpE)
            have h := ham (Real.sqrt pE) (Real.sqrt I2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            rw [Real.sq_sqrt hpE_nn, Real.sq_sqrt hI2_nn] at h
            have hpos : 0 < 2 * Real.sqrt pE * Real.sqrt I2 := by positivity
            nlinarith [Real.mul_self_sqrt hI2_nn, Real.mul_self_sqrt hpE_nn]
      have hcube : (HP.m : ℝ) ^ 3 * Real.exp (-(3 / 2 : ℝ) * (HP.m : ℝ)) ≤ 2 := by
        have hpow := Real.pow_div_factorial_le_exp ((3 / 2 : ℝ) * (HP.m : ℝ)) (by positivity) 3
        rw [show Nat.factorial 3 = 6 by decide] at hpow
        have hexp_pos : 0 < Real.exp ((3 / 2 : ℝ) * (HP.m : ℝ)) := Real.exp_pos _
        rw [show -(3 / 2 : ℝ) * (HP.m : ℝ) = -((3 / 2 : ℝ) * (HP.m : ℝ)) by ring, Real.exp_neg]
        rw [mul_inv_le_iff₀ hexp_pos]
        nlinarith
      have hsq_nn : 0 ≤ ∑ i, ‖ψ z' i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq_e : Real.sqrt (Real.exp (-(3 * (HP.m : ℝ)))) =
          Real.exp (-(3 / 2 : ℝ) * (HP.m : ℝ)) := by
        rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 1; ring
      calc (400 * (HP.m : ℝ)) ^ 2 * ∫ g, E₂.indicator gaussNormSq g ∂ν
          ≤ (400 * (HP.m : ℝ)) ^ 2 *
              (Real.sqrt (12 * (HP.m : ℝ) ^ 2 * ∑ i, ‖ψ z' i‖ ^ 2) *
                Real.sqrt ((∑ i, ‖ψ z' i‖ ^ 2) * Real.exp (-(3 * (HP.m : ℝ))))) :=
            mul_le_mul_of_nonneg_left
              (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hmom) (Real.sqrt_le_sqrt hmeas_E₂)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
              (sq_nonneg _)
        _ ≤ (400 * (HP.m : ℝ)) ^ 2 *
              (4 * (HP.m : ℝ) * Real.sqrt (∑ i, ‖ψ z' i‖ ^ 2) *
                (Real.sqrt (∑ i, ‖ψ z' i‖ ^ 2) * Real.exp (-(3 / 2 : ℝ) * (HP.m : ℝ)))) := by
            gcongr
            · rw [Real.sqrt_mul (by positivity)]
              refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              rw [Real.sqrt_le_iff]; refine ⟨by positivity, by nlinarith⟩
            · rw [Real.sqrt_mul hsq_nn, hsq_e]
        _ = 640000 * ((HP.m : ℝ) ^ 3 * Real.exp (-(3 / 2 : ℝ) * (HP.m : ℝ))) *
              ∑ i, ‖ψ z' i‖ ^ 2 := by
            have := Real.mul_self_sqrt hsq_nn; nlinarith
        _ ≤ 640000 * 2 * ∑ i, ‖ψ z' i‖ ^ 2 := by gcongr
        _ ≤ (2 : ℝ) * 10 ^ 6 * ∑ i, ‖ψ z' i‖ ^ 2 := by nlinarith
    have hint_sup : Integrable supTerm μ := by
      have hsup_bd : ∀ g, 0 ≤ supTerm g ∧ supTerm g ≤ (400 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖η g ω‖ ^ 2 := by
        intro g
        obtain ⟨z₀, hz₀⟩ := sphereNet_nonempty (ι := TC.Dat k)
        refine ⟨(Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
          (Finset.le_sup' (fun z : EuclideanSpace ℂ (TC.Dat k) => ∑ p : TC.Dat k × Ω,
            ‖(F *ᵥ (fun q => WithLp.ofLp z q.1 * η g q.2)) p‖ ^ 2) hz₀), ?_⟩
        refine Finset.sup'_le _ _ fun z hz => ?_
        have hzn := norm_of_mem_sphereNet hz
        have h1 : ∑ p : TC.Dat k × Ω, ‖(F *ᵥ (fun q => WithLp.ofLp z q.1 * η g q.2)) p‖ ^ 2 ≤
            ‖F‖ ^ 2 * ∑ q : TC.Dat k × Ω, ‖WithLp.ofLp z q.1 * η g q.2‖ ^ 2 :=
          TC.sum_norm_sq_mulVec_le F _
        have h2 : ∑ q : TC.Dat k × Ω, ‖WithLp.ofLp z q.1 * η g q.2‖ ^ 2 = ∑ ω, ‖η g ω‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
          have hzs : ∑ i : TC.Dat k, ‖WithLp.ofLp z i‖ ^ 2 = 1 := by
            have := EuclideanSpace.norm_sq_eq z; rw [hzn, one_pow] at this; exact this.symm
          rw [hzs, one_mul]
        rw [h2] at h1
        exact h1.trans (by gcongr)
      have hsup_cont : Continuous supTerm :=
        Continuous.finset_sup'_apply (sphereNet_nonempty (ι := TC.Dat k)) fun z _ =>
          continuous_finset_sum _ fun p _ =>
            (continuous_finset_sum _ fun q _ => continuous_const.mul (continuous_const.mul (by
              simp_rw [η, gaussBra_mulVec_apply]
              exact continuous_finset_sum _ fun r _ =>
                (Complex.continuous_conj.comp (continuous_gaussQ S.card r)).mul continuous_const))).norm.pow 2
      refine ((integrable_normSq_gaussBra S.card (ψ z')).const_mul ((400 * (HP.m : ℝ)) ^ 2)).mono'
        hsup_cont.aestronglyMeasurable (ae_of_all _ fun g => by
          rw [Real.norm_of_nonneg (hsup_bd g).1]; exact (hsup_bd g).2)
    have hint_tail : Integrable (E₂.indicator fun g =>
        gaussNormSq g * (400 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖η g ω‖ ^ 2) μ := by
      have hmeas_E : MeasurableSet E₂ :=
        measurableSet_lt measurable_const <| by
          have hc : Continuous fun g : TC.Dat k × TC.Dat k → ℂ => ((gaussD g).trace).re := by
            simp_rw [trace_gaussD_eq_gaussNormSq, Complex.ofReal_re, gaussNormSq]
            exact continuous_finset_sum _ fun x _ => (continuous_apply x).norm.pow 2
          exact hc.measurable
      set C := (Fintype.card (Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) *
        ∑ i, ‖ψ z' i‖ ^ 2
      have hbase : Integrable (fun g => gaussNormSq g * (400 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖η g ω‖ ^ 2) μ := by
        refine integrable_cgaussPi_of_norm_le_poly (C := (400 * (HP.m : ℝ)) ^ 2 * C)
          (m := 1 + 2 * S.card) ?_ fun g => ?_
        · have hc1 : Continuous fun g : TC.Dat k × TC.Dat k → ℂ => gaussNormSq g :=
            continuous_finset_sum _ fun x _ => (continuous_apply x).norm.pow 2
          have hc2 : Continuous fun g : TC.Dat k × TC.Dat k → ℂ => ∑ ω, ‖η g ω‖ ^ 2 :=
            continuous_finset_sum _ fun ω _ => by
              simp_rw [η, gaussBra_mulVec_apply]
              exact (continuous_finset_sum _ fun r _ =>
                (Complex.continuous_conj.comp (continuous_gaussQ S.card r)).mul continuous_const).norm.pow 2
          exact ((hc1.mul continuous_const).mul hc2).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (gaussNormSq_nonneg g) (sq_nonneg _))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)), pow_add, pow_one]
          have h1 : gaussNormSq g ≤ 1 + ∑ x, ‖g x‖ ^ 2 := by unfold gaussNormSq; linarith
          have hq : ∀ r : TensorPowerProfile (TC.Dat k × TC.Dat k) S.card,
              ‖gaussQ S.card g r‖ ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ S.card := fun r => by
            unfold gaussQ
            rw [norm_div, norm_prod, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            have hden : (1 : ℝ) ≤ Real.sqrt (∏ x, (Nat.factorial (r.1 x) : ℝ)) :=
              Real.one_le_sqrt.2 (Finset.one_le_prod fun x _ => by exact_mod_cast Nat.factorial_pos (r.1 x))
            refine (div_le_self (Finset.prod_nonneg fun _ _ => norm_nonneg _) hden).trans ?_
            calc ∏ x, ‖g x ^ r.1 x‖ = ∏ x, ‖g x‖ ^ r.1 x := Finset.prod_congr rfl fun _ _ => norm_pow _ _
              _ ≤ ∏ x, (1 + ∑ y, ‖g y‖ ^ 2) ^ r.1 x := Finset.prod_le_prod (fun _ _ => by positivity) fun x _ => by
                  gcongr
                  have hx := Finset.single_le_sum (fun y _ => sq_nonneg ‖g y‖) (Finset.mem_univ x)
                  nlinarith [sq_nonneg (‖g x‖ - 1)]
              _ = (1 + ∑ y, ‖g y‖ ^ 2) ^ (∑ x, r.1 x) := by rw [← Finset.prod_pow_eq_pow_sum]
              _ = (1 + ∑ y, ‖g y‖ ^ 2) ^ S.card := by
                  rw [show ∑ x, r.1 x = S.card from by
                    obtain ⟨w, hw⟩ := (QIT.mem_tensorPowerTypeProfiles S.card r.1).mp r.2
                    rw [← hw]; exact QIT.tensorPowerTypeProfile_sum S.card w]
          have h2 : ∑ ω, ‖η g ω‖ ^ 2 ≤ C * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) := by
            have hstep : ∀ ω, ‖η g ω‖ ^ 2 ≤
                (Fintype.card (TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) *
                  (∑ r, ‖ψ z' (ω, r)‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) := fun ω => by
              dsimp only [η]; rw [gaussBra_mulVec_apply]
              calc ‖∑ r, starRingEnd ℂ (gaussQ S.card g r) * ψ z' (ω, r)‖ ^ 2
                  ≤ (∑ r, ‖starRingEnd ℂ (gaussQ S.card g r) * ψ z' (ω, r)‖) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
                _ ≤ (∑ r, (1 + ∑ x, ‖g x‖ ^ 2) ^ S.card * ‖ψ z' (ω, r)‖) ^ 2 :=
                    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
                      (Finset.sum_le_sum fun r _ => by
                        rw [norm_mul, Complex.norm_conj]
                        exact mul_le_mul_of_nonneg_right (hq r) (norm_nonneg _)) 2
                _ = (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) * (∑ r, ‖ψ z' (ω, r)‖) ^ 2 := by
                    rw [← Finset.mul_sum, mul_pow, ← pow_mul, mul_comm S.card 2]
                _ ≤ (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) *
                      ((Fintype.card (TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) *
                        ∑ r, ‖ψ z' (ω, r)‖ ^ 2) := by
                    gcongr
                    simpa [Finset.card_univ] using Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
                      (f := fun _ => (1 : ℝ)) (g := fun r => ‖ψ z' (ω, r)‖)
                _ = _ := by ring
            calc ∑ ω, ‖η g ω‖ ^ 2
                ≤ ∑ ω, (Fintype.card (TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) *
                    (∑ r, ‖ψ z' (ω, r)‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) :=
                  Finset.sum_le_sum fun ω _ => hstep ω
              _ = (Fintype.card (TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) *
                    (∑ i, ‖ψ z' i‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]; congr 2
                  exact (Fintype.sum_prod_type fun i : Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card =>
                    ‖ψ z' i‖ ^ 2).symm
              _ ≤ C * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card) := by
                  dsimp only [C]
                  have hc : (Fintype.card (TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) ≤
                      (Fintype.card (Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card) : ℝ) := by
                    haveI : Nonempty Ω := ⟨z'⟩
                    exact_mod_cast (by rw [Fintype.card_prod]; exact Nat.le_mul_of_pos_left _ Fintype.card_pos)
                  gcongr
          calc gaussNormSq g * (400 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖η g ω‖ ^ 2
              ≤ (1 + ∑ x, ‖g x‖ ^ 2) * (400 * (HP.m : ℝ)) ^ 2 *
                  (C * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card)) := by gcongr
            _ = (400 * (HP.m : ℝ)) ^ 2 * C * ((1 + ∑ x, ‖g x‖ ^ 2) * (1 + ∑ x, ‖g x‖ ^ 2) ^ (2 * S.card)) := by ring
      exact hbase.indicator hmeas_E
    have hint_lhs : Integrable (fun g =>
        (star (η g) ⬝ᵥ (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ η g)).re) μ := by
      let Gij (i j : TC.Dat k) : CMatrix Ω := Matrix.of fun ω ω' => G (i, ω) (j, ω')
      have hterm_int : ∀ i j : TC.Dat k,
          Integrable (fun g => (gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) *
            (star (η g) ⬝ᵥ (Gij i j *ᵥ η g))) μ := fun i j => by
        have hF : GaussTsIntegrable S.card fun g =>
            gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0) :=
          fun p p' => ((gaussTsIntegrable_gaussD_apply (c := TC.Dat k) S.card j i p p').sub
            (gaussTsIntegrable_const S.card (((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) p p')).congr
            (ae_of_all _ fun g => by simp [sub_mul])
        have hpt' : ∀ g, (gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) *
              (star (η g) ⬝ᵥ (Gij i j *ᵥ η g)) =
            ∑ p : Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card,
            ∑ q : Ω × TensorPowerProfile (TC.Dat k × TC.Dat k) S.card,
              star (ψ z' p) * ψ z' q * Gij i j p.1 q.1 *
                ((gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) *
                  (gaussQ S.card g p.2 * starRingEnd ℂ (gaussQ S.card g q.2))) := fun g => by
          have h1 : star (η g) ⬝ᵥ (Gij i j *ᵥ η g) =
              star (ψ z') ⬝ᵥ (((gaussBra (Z := Ω) S.card g)ᴴ * Gij i j *
                gaussBra (Z := Ω) S.card g) *ᵥ ψ z') := by
            dsimp only [η]; rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [h1]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hent : ((gaussBra (Z := Ω) S.card g)ᴴ * Gij i j *
              gaussBra (Z := Ω) S.card g) p q =
              Gij i j p.1 q.1 * (gaussQ S.card g p.2 * starRingEnd ℂ (gaussQ S.card g q.2)) := by
            rw [Matrix.mul_apply, Finset.sum_eq_single q.1]
            · rw [Matrix.mul_apply, Finset.sum_eq_single p.1]
              · simp only [Matrix.conjTranspose_apply, gaussBra, Matrix.of_apply, ↓reduceIte,
                  Complex.star_def, Complex.conj_conj]; ring
              · intro z _ hz; simp [gaussBra, hz]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro z _ hz; simp [gaussBra, hz]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hent]; ring
        simp_rw [hpt']
        exact integrable_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => (hF p.2 q.2).const_mul _
      have heq_fn : (fun g => star (η g) ⬝ᵥ
            (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ η g)) =
          fun g => ∑ i : TC.Dat k, ∑ j : TC.Dat k,
            (gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if i = j then 1 else 0)) *
              (star (η g) ⬝ᵥ (Gij i j *ᵥ η g)) := by
        funext g
        have hswap4 : ∀ (f : TC.Dat k → TC.Dat k → Ω → Ω → ℂ),
            ∑ ω : Ω, ∑ ω' : Ω, ∑ i : TC.Dat k, ∑ j : TC.Dat k, f i j ω ω' =
            ∑ i : TC.Dat k, ∑ j : TC.Dat k, ∑ ω : Ω, ∑ ω' : Ω, f i j ω ω' := fun f => by
          rw [Finset.sum_congr rfl fun ω _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_congr rfl fun ω _ => Finset.sum_comm, Finset.sum_comm]
        simp only [ptrY, Gij, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        rw [hswap4 (fun i j ω ω' => star (η g) ω *
          ((gaussD g j i - ((2 : ℝ) ^ k : ℂ) * (if j = i then 1 else 0)) * G (i, ω) (j, ω') * η g ω'))]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
        rw [show (if j = i then (1 : ℂ) else 0) = (if i = j then 1 else 0) by simp [eq_comm]]
        ring
      exact Complex.reCLM.integrable_comp (by
        rw [heq_fn]; exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hterm_int i j)
    calc ∫ g, (star (η g) ⬝ᵥ (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ η g)).re ∂μ
        ≤ ∫ g, (26 * (HP.m : ℝ) * supTerm g +
            E₂.indicator (fun g => gaussNormSq g * (400 * (HP.m : ℝ)) ^ 2 * ∑ ω, ‖η g ω‖ ^ 2) g) ∂μ :=
          integral_mono hint_lhs ((hint_sup.const_mul _).add hint_tail) hpt
      _ = 26 * (HP.m : ℝ) * ∫ g, supTerm g ∂μ +
            ∫ g, E₂.indicator (fun g => gaussNormSq g * (400 * (HP.m : ℝ)) ^ 2 *
              ∑ ω, ‖η g ω‖ ^ 2) g ∂μ := by
          rw [integral_add (hint_sup.const_mul _) hint_tail, integral_const_mul]
      _ ≤ 26 * (HP.m : ℝ) * ∫ g, supTerm g ∂μ + (2 : ℝ) * 10 ^ 6 * ∑ i, ‖ψ z' i‖ ^ 2 :=
          add_le_add le_rfl htail
  have hnorm_sum : ∑ z' : Ω, ∑ i, ‖ψ z' i‖ ^ 2 = ∑ ω, ‖w ω‖ ^ 2 := by
    have h1 := hQA 1 fun _ _ _ => Commute.one_left _
    have hlhs : ∀ z' : Ω, ∫ g, ∑ ω, ‖((1 : CMatrix Ω) *ᵥ (gaussBra S.card g *ᵥ ψ z')) ω‖ ^ 2 ∂μ =
        ∑ i, ‖ψ z' i‖ ^ 2 := fun z' => by
      simp_rw [Matrix.one_mulVec]; exact integral_normSq_gaussBra S.card (ψ z')
    rw [show (∑ z' : Ω, ∫ g, ∑ ω, ‖((1 : CMatrix Ω) *ᵥ (gaussBra S.card g *ᵥ ψ z')) ω‖ ^ 2 ∂μ) =
        ∑ z' : Ω, ∑ i, ‖ψ z' i‖ ^ 2 from Finset.sum_congr rfl fun z' _ => hlhs z'] at h1
    simpa only [Matrix.one_mulVec] using h1
  calc ∑ z' : Ω, ∫ g, (star (gaussBra S.card g *ᵥ ψ z') ⬝ᵥ
          (ptrY (gaussD g - ((2 : ℝ) ^ k : ℂ) • 1) G *ᵥ (gaussBra S.card g *ᵥ ψ z'))).re ∂μ
      ≤ ∑ z' : Ω, (26 * (HP.m : ℝ) * _ + (2 : ℝ) * 10 ^ 6 * ∑ i, ‖ψ z' i‖ ^ 2) :=
        Finset.sum_le_sum fun z' _ => hper_z z'
    _ = 26 * (HP.m : ℝ) * _ + (2 : ℝ) * 10 ^ 6 * ∑ z' : Ω, ∑ i, ‖ψ z' i‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by rw [hnorm_sum]

end ExtendAndResolution

/-! ### Pointwise layer-cake form of `signedBellSum_sq_le_of_tails` (for FL13) -/


namespace LAppSignedFAux.LA

open ComplexConjugate

/-- Helper: `star z = conj z`. -/
theorem star_eq_conj' (z : ℂ) : star z = conj z := rfl

/-- Helper: `Re (star v ⬝ᵥ v) = ∑ i, ‖v i‖²`. -/
theorem re_star_dotProduct_self' {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, star_eq_conj', Complex.conj_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem normSq_mulVec_eq' {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (v : n → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  rw [← re_star_dotProduct_self' (A *ᵥ v), Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

theorem re_star_dotProduct_le' {n : Type*} [Fintype n] (u v : n → ℂ) :
    (star u ⬝ᵥ v).re ≤ (∑ i, ‖u i‖ ^ 2 + ∑ i, ‖v i‖ ^ 2) / 2 := by
  have h0 : 0 ≤ (star (u - v) ⬝ᵥ (u - v)).re := by
    rw [re_star_dotProduct_self']; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (star (u - v) ⬝ᵥ (u - v)).re =
      (star u ⬝ᵥ u).re + (star v ⬝ᵥ v).re - 2 * (star u ⬝ᵥ v).re := by
    simp only [star_sub, dotProduct_sub, sub_dotProduct, Complex.sub_re]
    have hsym : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
      have h : star (star v ⬝ᵥ u) = star u ⬝ᵥ v := by
        simp only [dotProduct, star_sum, star_mul', star_star, mul_comm, Pi.star_apply]
      rw [← h, Complex.star_def, Complex.conj_re]
    linarith
  have hu := re_star_dotProduct_self' u
  have hv := re_star_dotProduct_self' v
  linarith

theorem integral_nonneg_complex' {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℂ}
    (hh : ∀ x, 0 ≤ h x) : 0 ≤ ∫ x, h x ∂μ := by
  have hre : ∀ x, h x = ((h x).re : ℂ) := fun x =>
    Complex.ext (by simp) (by simp [(Complex.nonneg_iff.mp (hh x)).2.symm])
  rw [integral_congr_ae (ae_of_all _ hre), integral_complex_ofReal]
  exact Complex.zero_le_real.mpr (integral_nonneg fun x => (Complex.nonneg_iff.mp (hh x)).1)

theorem integrable_complex_re' {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : Integrable F μ) : Integrable (fun x => (F x).re) μ :=
  Complex.reCLM.integrable_comp hF

theorem integral_complex_re' {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : Integrable F μ) : ∫ x, (F x).re ∂μ = (∫ x, F x ∂μ).re :=
  Complex.reCLM.integral_comp_comm hF

theorem integrable_of_eq_fun' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}
    (hf : Integrable f μ) (h : ∀ x, f x = g x) : Integrable g μ := by
  have e : f = g := funext h; subst e; exact hf

theorem gaussAmp_eq_sum' {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ψ : TensorPowerProfile ι k → ℂ) (g : ι → ℂ) :
    gaussAmp k ψ g = ∑ p, conj (gaussQ k g p) * ψ p := rfl

theorem norm_entry_le' {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h1 := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single j (1 : ℂ)))
  have he : ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ))‖ := by
    have hs : ‖A i j‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ‖A i j‖ ^ 2 = ‖(A *ᵥ Pi.single j (1 : ℂ)) i‖ ^ 2 := by simp [Matrix.mulVec_single]
        _ ≤ ∑ r : m, ‖(A *ᵥ Pi.single j (1 : ℂ)) r‖ ^ 2 :=
            Finset.single_le_sum (f := fun r : m => ‖(A *ᵥ Pi.single j (1 : ℂ)) r‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (A i j), norm_nonneg (WithLp.toLp 2 (A *ᵥ Pi.single j (1 : ℂ)))]
  have hj : ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : n → ℂ)‖ = 1 := by
    have hs : ‖WithLp.toLp 2 (Pi.single j (1 : ℂ) : n → ℂ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ j) h
    nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j (1 : ℂ) : n → ℂ))]
  exact he.trans (by simpa [hj] using h1)

/-- Helper: `((a + b : ℝ) : ℂ) ≤ ((1 + a)(1 + b))` style polynomial integrability on the product
Gaussian measure. -/
theorem integrable_cgaussPi_prod_of_norm_le_poly {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {F : (ι₁ → ℂ) × (ι₂ → ℂ) → ℂ}
    (hF : AEStronglyMeasurable F ((cgaussPi ι₁).prod (cgaussPi ι₂)))
    {C : ℝ} {m₁ m₂ : ℕ}
    (hb : ∀ g₁ g₂, ‖F (g₁, g₂)‖ ≤
      C * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁ * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂) :
    Integrable F ((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
  have hcont1 : Continuous fun g₁ : ι₁ → ℂ => (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁ :=
    (continuous_const.add (continuous_finsetSum _ fun x _ =>
      ((continuous_apply x).norm).pow 2)).pow m₁
  have hcont2 : Continuous fun g₂ : ι₂ → ℂ => (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂ :=
    (continuous_const.add (continuous_finsetSum _ fun y _ =>
      ((continuous_apply y).norm).pow 2)).pow m₂
  have h1 : Integrable (fun g₁ : ι₁ → ℂ => (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁) (cgaussPi ι₁) :=
    integrable_cgaussPi_of_norm_le_poly (C := 1) (m := m₁) hcont1.aestronglyMeasurable fun g₁ => by
      have hp : 0 ≤ (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁ :=
        pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
      rw [Real.norm_of_nonneg hp, one_mul]
  have h2 : Integrable (fun g₂ : ι₂ → ℂ => (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂) (cgaussPi ι₂) :=
    integrable_cgaussPi_of_norm_le_poly (C := 1) (m := m₂) hcont2.aestronglyMeasurable fun g₂ => by
      have hp : 0 ≤ (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂ :=
        pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
      rw [Real.norm_of_nonneg hp, one_mul]
  refine ((h1.mul_prod h2).const_mul C).mono' hF (ae_of_all _ fun ⟨g₁, g₂⟩ => ?_)
  simpa only [mul_assoc] using hb g₁ g₂

/-- Polynomial integrability criterion for `GaussTs2Integrable`. -/
theorem gaussTs2Integrable_of_norm_le_poly {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hmeas : AEStronglyMeasurable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) => F g.1 g.2)
      ((cgaussPi ι₁).prod (cgaussPi ι₂)))
    {C : ℝ} {m₁ m₂ : ℕ}
    (hb : ∀ g₁ g₂, ‖F g₁ g₂‖ ≤
      C * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁ * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂) :
    GaussTs2Integrable k₁ k₂ F := by
  intro p₁ p₁' p₂ p₂'
  have hcont : Continuous fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')) := by
    have hc1 := continuous_gaussQ k₁ p₁
    have hc1' := Complex.continuous_conj.comp (continuous_gaussQ k₁ p₁')
    have hc2 := continuous_gaussQ k₂ p₂
    have hc2' := Complex.continuous_conj.comp (continuous_gaussQ k₂ p₂')
    exact ((hc1.comp continuous_fst).mul (hc1'.comp continuous_fst)).mul
      ((hc2.comp continuous_snd).mul (hc2'.comp continuous_snd))
  refine integrable_cgaussPi_prod_of_norm_le_poly (C := C) (m₁ := m₁ + 2 * k₁) (m₂ := m₂ + 2 * k₂)
    (hmeas.mul hcont.aestronglyMeasurable) fun g₁ g₂ => ?_
  have h1 : (0 : ℝ) ≤ 1 + ∑ x, ‖g₁ x‖ ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : (0 : ℝ) ≤ 1 + ∑ y, ‖g₂ y‖ ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hq1 : ‖gaussQ k₁ g₁ p₁ * conj (gaussQ k₁ g₁ p₁')‖ ≤ (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ (2 * k₁) := by
    rw [norm_mul, Complex.norm_conj, two_mul, pow_add]
    exact mul_le_mul (norm_gaussQ_le k₁ g₁ p₁) (norm_gaussQ_le k₁ g₁ p₁') (norm_nonneg _)
      (pow_nonneg h1 _)
  have hq2 : ‖gaussQ k₂ g₂ p₂ * conj (gaussQ k₂ g₂ p₂')‖ ≤ (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ (2 * k₂) := by
    rw [norm_mul, Complex.norm_conj, two_mul, pow_add]
    exact mul_le_mul (norm_gaussQ_le k₂ g₂ p₂) (norm_gaussQ_le k₂ g₂ p₂') (norm_nonneg _)
      (pow_nonneg h2 _)
  calc ‖F g₁ g₂ * (gaussQ k₁ g₁ p₁ * conj (gaussQ k₁ g₁ p₁') *
          (gaussQ k₂ g₂ p₂ * conj (gaussQ k₂ g₂ p₂')))‖
      = ‖F g₁ g₂‖ * (‖gaussQ k₁ g₁ p₁ * conj (gaussQ k₁ g₁ p₁')‖ *
          ‖gaussQ k₂ g₂ p₂ * conj (gaussQ k₂ g₂ p₂')‖) := by rw [norm_mul, norm_mul]
    _ ≤ (C * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ m₁ * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ m₂) *
          ((1 + ∑ x, ‖g₁ x‖ ^ 2) ^ (2 * k₁) * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ (2 * k₂)) :=
        mul_le_mul (hb g₁ g₂) (mul_le_mul hq1 hq2 (norm_nonneg _) (pow_nonneg h1 _))
          (by positivity) ((norm_nonneg _).trans (hb g₁ g₂))
    _ = C * (1 + ∑ x, ‖g₁ x‖ ^ 2) ^ (m₁ + 2 * k₁) * (1 + ∑ y, ‖g₂ y‖ ^ 2) ^ (m₂ + 2 * k₂) := by
        rw [pow_add, pow_add]; ring


theorem gaussTs2Integrable_congr {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ} (hF : GaussTs2Integrable k₁ k₂ F)
    (h : ∀ g₁ g₂, F g₁ g₂ = F' g₁ g₂) : GaussTs2Integrable k₁ k₂ F' := by
  have e : F = F' := funext fun g₁ => funext fun g₂ => h g₁ g₂
  subst e; exact hF

theorem gaussTs2Integrable_const {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (k₁ k₂ : ℕ) (a : ℂ) :
    GaussTs2Integrable (ι₁ := ι₁) (ι₂ := ι₂) k₁ k₂ fun _ _ => a :=
  gaussTs2Integrable_of_norm_le_poly aestronglyMeasurable_const (C := ‖a‖) (m₁ := 0) (m₂ := 0)
    fun _ _ => by simp

theorem gaussTs2Integrable_add {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (hF' : GaussTs2Integrable k₁ k₂ F') :
    GaussTs2Integrable k₁ k₂ fun g₁ g₂ => F g₁ g₂ + F' g₁ g₂ := fun p₁ p₁' p₂ p₂' =>
  integrable_of_eq_fun' ((hF p₁ p₁' p₂ p₂').fun_add (hF' p₁ p₁' p₂ p₂')) fun _ =>
    by ring

theorem gaussTs2Integrable_sub {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (hF' : GaussTs2Integrable k₁ k₂ F') :
    GaussTs2Integrable k₁ k₂ fun g₁ g₂ => F g₁ g₂ - F' g₁ g₂ := fun p₁ p₁' p₂ p₂' =>
  integrable_of_eq_fun' ((hF p₁ p₁' p₂ p₂').sub' (hF' p₁ p₁' p₂ p₂')) fun _ =>
    by ring

theorem gaussTs2Integrable_const_mul {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (a : ℂ) :
    GaussTs2Integrable k₁ k₂ fun g₁ g₂ => a * F g₁ g₂ := fun p₁ p₁' p₂ p₂' =>
  integrable_of_eq_fun' ((hF p₁ p₁' p₂ p₂').const_mul a) fun _ => by ring

theorem gaussTs2Integrable_sum {α ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} (s : Finset α) {F : α → (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : ∀ a ∈ s, GaussTs2Integrable k₁ k₂ (F a)) :
    GaussTs2Integrable k₁ k₂ fun g₁ g₂ => ∑ a ∈ s, F a g₁ g₂ := fun p₁ p₁' p₂ p₂' =>
  integrable_of_eq_fun'
    (integrable_finsetSum s fun a ha => hF a ha p₁ p₁' p₂ p₂') fun _ => by
      rw [Finset.sum_mul]

theorem gaussT2Integrable_smul_const {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (M : Matrix Z Z ℂ) :
    GaussT2Integrable k₁ k₂ fun g₁ g₂ => F g₁ g₂ • M := fun z z' =>
  gaussTs2Integrable_congr (gaussTs2Integrable_const_mul hF (M z z')) fun g₁ g₂ => by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem gaussT2Integrable_sub {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {f f' : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : GaussT2Integrable k₁ k₂ f) (hf' : GaussT2Integrable k₁ k₂ f') :
    GaussT2Integrable k₁ k₂ fun g₁ g₂ => f g₁ g₂ - f' g₁ g₂ := fun z z' =>
  gaussTs2Integrable_sub (hf z z') (hf' z z')

theorem gaussTs2_one {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (k₁ k₂ : ℕ) :
    gaussTs2 (ι₁ := ι₁) (ι₂ := ι₂) k₁ k₂ (fun _ _ => 1) = 1 := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, one_mul, Matrix.one_apply, Prod.mk.injEq]
  have hi : Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    (integrable_gaussQ_mul_conj k₁ p₁ p₁').mul_prod (integrable_gaussQ_mul_conj k₂ p₂ p₂')
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul, integral_gaussQ_mul_conj k₂ p₂ p₂', integral_mul_const,
    integral_gaussQ_mul_conj k₁ p₁ p₁']
  by_cases h1 : p₁ = p₁' <;> by_cases h2 : p₂ = p₂' <;> simp [h1, h2]

theorem gaussTs2_left {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (k₁ k₂ : ℕ)
    {F : (ι₁ → ℂ) → ℂ} (hF : GaussTsIntegrable k₁ F) :
    gaussTs2 (ι₂ := ι₂) k₁ k₂ (fun g₁ _ => F g₁) = gaussTs k₁ F ⊗ₖ 1 := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.kroneckerMap_apply, gaussTs_apply, Matrix.one_apply]
  have hi : Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      (F g.1 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁'))) *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    (hF p₁ p₁').mul_prod (integrable_gaussQ_mul_conj k₂ p₂ p₂')
  have heq : (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      F g.1 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))) =
      fun g => (F g.1 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁'))) *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')) := funext fun _ => by ring
  rw [heq, integral_prod _ hi]
  simp_rw [integral_const_mul, integral_gaussQ_mul_conj k₂ p₂ p₂', integral_mul_const]

theorem gaussTs2_right {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (k₁ k₂ : ℕ)
    {G : (ι₂ → ℂ) → ℂ} (hG : GaussTsIntegrable k₂ G) :
    gaussTs2 (ι₁ := ι₁) k₁ k₂ (fun _ g₂ => G g₂) = 1 ⊗ₖ gaussTs k₂ G := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.kroneckerMap_apply, gaussTs_apply, Matrix.one_apply]
  have hi : Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
        (G g.2 * (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))))
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    (integrable_gaussQ_mul_conj k₁ p₁ p₁').mul_prod (hG p₂ p₂')
  have heq : (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      G g.2 * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))) =
      fun g => (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
        (G g.2 * (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))) := funext fun _ => by ring
  rw [heq, integral_prod _ hi]
  simp_rw [integral_const_mul, integral_mul_const, integral_gaussQ_mul_conj k₁ p₁ p₁']

theorem gaussTs2_add {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (hF' : GaussTs2Integrable k₁ k₂ F') :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => F g₁ g₂ + F' g₁ g₂) = gaussTs2 k₁ k₂ F + gaussTs2 k₁ k₂ F' := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.add_apply]
  rw [← integral_add (hF p₁ p₁' p₂ p₂') (hF' p₁ p₁' p₂ p₂')]
  congr 1; funext g; ring

theorem gaussTs2_sub {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : GaussTs2Integrable k₁ k₂ F) (hF' : GaussTs2Integrable k₁ k₂ F') :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => F g₁ g₂ - F' g₁ g₂) = gaussTs2 k₁ k₂ F - gaussTs2 k₁ k₂ F' := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.sub_apply]
  rw [← integral_sub (hF p₁ p₁' p₂ p₂') (hF' p₁ p₁' p₂ p₂')]
  congr 1; funext g; ring

theorem gaussTs2_const_mul {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (k₁ k₂ : ℕ) (a : ℂ) (F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ) :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => a * F g₁ g₂) = a • gaussTs2 k₁ k₂ F := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1; funext g; ring

theorem gaussTs2_sum {α ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} (s : Finset α) {F : α → (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ}
    (hF : ∀ a ∈ s, GaussTs2Integrable k₁ k₂ (F a)) :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => ∑ a ∈ s, F a g₁ g₂) = ∑ a ∈ s, gaussTs2 k₁ k₂ (F a) := by
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [gaussTs2, Matrix.of_apply, Matrix.sum_apply]
  rw [← integral_finsetSum s fun a ha => hF a ha p₁ p₁' p₂ p₂']
  congr 1; funext g; rw [Finset.sum_mul]

theorem gaussTs2_isHermitian {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℂ} (hF : ∀ g₁ g₂, conj (F g₁ g₂) = F g₁ g₂) :
    (gaussTs2 k₁ k₂ F).IsHermitian := by
  show (gaussTs2 k₁ k₂ F)ᴴ = gaussTs2 k₁ k₂ F
  ext ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩
  simp only [Matrix.conjTranspose_apply, gaussTs2, Matrix.of_apply,
    star_eq_conj', ← integral_conj]
  congr 1; funext g
  simp only [map_mul, Complex.conj_conj, hF g.1 g.2]; ring

theorem gaussTs2_posSemidef_of_nonneg {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F : (ι₁ → ℂ) → (ι₂ → ℂ) → ℝ}
    (hF : GaussTs2Integrable k₁ k₂ fun g₁ g₂ => (F g₁ g₂ : ℂ))
    (hnn : ∀ g₁ g₂, 0 ≤ F g₁ g₂) :
    (gaussTs2 k₁ k₂ fun g₁ g₂ => (F g₁ g₂ : ℂ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (gaussTs2_isHermitian fun g₁ g₂ => Complex.conj_ofReal _) fun ξ => ?_
  have hpt : ∀ g : (ι₁ → ℂ) × (ι₂ → ℂ),
      (F g.1 g.2 : ℂ) * (conj (gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1) *
        gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1) =
      ∑ i : TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂,
        ∑ j : TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂,
          star (ξ i) * ξ j * ((F g.1 g.2 : ℂ) * (gaussQ k₁ g.1 i.1 * conj (gaussQ k₁ g.1 j.1) *
            (gaussQ k₂ g.2 i.2 * conj (gaussQ k₂ g.2 j.2)))) := by
    intro g
    have hamp : gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1 =
        ∑ i : TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂,
          conj (gaussQ k₁ g.1 i.1) * conj (gaussQ k₂ g.2 i.2) * ξ i := by
      simp only [gaussAmp_eq_sum', Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by ring
    rw [hamp, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_conj, star_eq_conj']; ring
  have hsum : star ξ ⬝ᵥ (gaussTs2 k₁ k₂ (fun g₁ g₂ => (F g₁ g₂ : ℂ)) *ᵥ ξ) =
      ∫ g : (ι₁ → ℂ) × (ι₂ → ℂ),
        (F g.1 g.2 : ℂ) * ((‖gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1‖ ^ 2 : ℝ) : ℂ)
        ∂((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
    have hnorm : ∀ g : (ι₁ → ℂ) × (ι₂ → ℂ),
        ((‖gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1‖ ^ 2 : ℝ) : ℂ) =
          conj (gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1) *
            gaussAmp k₁ (fun p₁ => gaussAmp k₂ (fun p₂ => ξ (p₁, p₂)) g.2) g.1 := fun g => by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hnorm, hpt]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hF i.1 j.1 i.2 j.2).const_mul (star (ξ i) * ξ j)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hF i.1 j.1 i.2 j.2).const_mul (star (ξ i) * ξ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, gaussTs2, Matrix.of_apply]; ring
  rw [hsum]
  exact integral_nonneg_complex' fun g => by
    rw [← Complex.ofReal_mul]
    exact Complex.zero_le_real.mpr (mul_nonneg (hnn g.1 g.2) (sq_nonneg _))

theorem gaussTs2_mono_real {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {F F' : (ι₁ → ℂ) → (ι₂ → ℂ) → ℝ}
    (hF : GaussTs2Integrable k₁ k₂ fun g₁ g₂ => (F g₁ g₂ : ℂ))
    (hF' : GaussTs2Integrable k₁ k₂ fun g₁ g₂ => (F' g₁ g₂ : ℂ))
    (hle : ∀ g₁ g₂, F g₁ g₂ ≤ F' g₁ g₂) :
    gaussTs2 k₁ k₂ (fun g₁ g₂ => (F g₁ g₂ : ℂ)) ≤
      gaussTs2 k₁ k₂ (fun g₁ g₂ => (F' g₁ g₂ : ℂ)) := by
  rw [Matrix.le_iff, ← gaussTs2_sub hF' hF]
  have hsub : (fun g₁ g₂ => (F' g₁ g₂ : ℂ) - (F g₁ g₂ : ℂ)) =
      fun g₁ g₂ => ((F' g₁ g₂ - F g₁ g₂ : ℝ) : ℂ) := by
    funext g₁ g₂; exact (Complex.ofReal_sub _ _).symm
  rw [hsub]
  exact gaussTs2_posSemidef_of_nonneg (gaussTs2Integrable_congr (gaussTs2Integrable_sub hF' hF)
    fun g₁ g₂ => (Complex.ofReal_sub _ _).symm) fun g₁ g₂ => sub_nonneg.mpr (hle g₁ g₂)

theorem gaussT2_conjTranspose {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} (f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ) :
    (gaussT2 k₁ k₂ f)ᴴ = gaussT2 k₁ k₂ fun g₁ g₂ => (f g₁ g₂)ᴴ := by
  ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
  simp only [Matrix.conjTranspose_apply, gaussT2, gaussTs2, Matrix.of_apply,
    star_eq_conj', ← integral_conj]
  congr 1; funext g
  simp only [map_mul, Complex.conj_conj]; ring

theorem gaussT2_isHermitian {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : ∀ g₁ g₂, (f g₁ g₂).IsHermitian) : (gaussT2 k₁ k₂ f).IsHermitian := by
  show (gaussT2 k₁ k₂ f)ᴴ = gaussT2 k₁ k₂ f
  rw [gaussT2_conjTranspose]
  congr 1; funext g₁ g₂; exact (hf g₁ g₂).eq

theorem gaussT2_sub {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {k₁ k₂ : ℕ} {f f' : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : GaussT2Integrable k₁ k₂ f) (hf' : GaussT2Integrable k₁ k₂ f') :
    gaussT2 k₁ k₂ (fun g₁ g₂ => f g₁ g₂ - f' g₁ g₂) = gaussT2 k₁ k₂ f - gaussT2 k₁ k₂ f' := by
  ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
  simp only [gaussT2, Matrix.of_apply, Matrix.sub_apply]
  have hh := congrFun (congrFun (gaussTs2_sub (hf z z') (hf' z z')) (p₁, p₂)) (p₁', p₂')
  simpa only [gaussTs2, Matrix.of_apply, Matrix.sub_apply] using hh

theorem gaussBra2_mulVec_eq_slice {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Z] [DecidableEq Z] (k₁ k₂ : ℕ) (g₁ : ι₁ → ℂ) (g₂ : ι₂ → ℂ)
    (ξ : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) (z : Z) :
    (gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ) z =
      (gaussBra k₂ g₂ *ᵥ fun p : Z × TensorPowerProfile ι₂ k₂ =>
        gaussAmp k₁ (fun p₁ => ξ (p.1, p₁, p.2)) g₁) z := by
  rw [gaussBra_mulVec_apply, gaussAmp_eq_sum']
  simp only [Matrix.mulVec, dotProduct, gaussBra2, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte, gaussAmp_eq_sum', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₁ _ => by ring
  · intro z' _ hz'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hz']
  · intro h; exact absurd (Finset.mem_univ z) h

theorem gaussBra2_conj_mul_mul_apply {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Z] [DecidableEq Z] (k₁ k₂ : ℕ) (g₁ : ι₁ → ℂ) (g₂ : ι₂ → ℂ) (M : Matrix Z Z ℂ)
    (i j : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂) :
    (((gaussBra2 (Z := Z) k₁ k₂ g₁ g₂)ᴴ * M * gaussBra2 (Z := Z) k₁ k₂ g₁ g₂) :
      Matrix (Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂)
             (Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂) ℂ) i j =
      M i.1 j.1 * (gaussQ k₁ g₁ i.2.1 * conj (gaussQ k₁ g₁ j.2.1) *
        (gaussQ k₂ g₂ i.2.2 * conj (gaussQ k₂ g₂ j.2.2))) := by
  let B : Matrix Z (Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂) ℂ :=
    gaussBra2 k₁ k₂ g₁ g₂
  have h1 : (Bᴴ * M * B) i j = ∑ z : Z, ∑ z' : Z, Bᴴ i z * M z z' * B z' j := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  change (Bᴴ * M * B) i j = _
  rw [h1, Finset.sum_eq_single i.1]
  · rw [Finset.sum_eq_single j.1]
    · simp only [B, Matrix.conjTranspose_apply, gaussBra2, Matrix.of_apply, ↓reduceIte,
        star_eq_conj', map_mul, Complex.conj_conj]; ring
    · intro z' _ hz'
      simp only [B, gaussBra2, Matrix.of_apply, if_neg hz', mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    exact Finset.sum_eq_zero fun z' _ => by
      simp only [B, Matrix.conjTranspose_apply, gaussBra2, Matrix.of_apply, if_neg hz,
        star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gaussBra2_inner_expand {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Z] [DecidableEq Z] (k₁ k₂ : ℕ) (g₁ : ι₁ → ℂ) (g₂ : ι₂ → ℂ) (M : Matrix Z Z ℂ)
    (ξ η : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    star (gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ) ⬝ᵥ (M *ᵥ (gaussBra2 k₁ k₂ g₁ g₂ *ᵥ η)) =
      ∑ i, ∑ j, star (ξ i) * η j * (M i.1 j.1 *
        (gaussQ k₁ g₁ i.2.1 * conj (gaussQ k₁ g₁ j.2.1) *
          (gaussQ k₂ g₂ i.2.2 * conj (gaussQ k₂ g₂ j.2.2)))) := by
  have h1 : star (gaussBra2 k₁ k₂ g₁ g₂ *ᵥ ξ) ⬝ᵥ (M *ᵥ (gaussBra2 k₁ k₂ g₁ g₂ *ᵥ η)) =
      star ξ ⬝ᵥ (((gaussBra2 k₁ k₂ g₁ g₂)ᴴ * M * gaussBra2 k₁ k₂ g₁ g₂) *ᵥ η) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gaussBra2_conj_mul_mul_apply]; ring

theorem integrable_gaussT2_integrand {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Z] [DecidableEq Z] {k₁ k₂ : ℕ} {f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : GaussT2Integrable k₁ k₂ f)
    (ξ η : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
      star (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) ⬝ᵥ (f g.1 g.2 *ᵥ (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ η)))
      ((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
  simp only [gaussBra2_inner_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hf i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2).const_mul (star (ξ i) * η j)

theorem gaussT2_inner {ι₁ ι₂ Z : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype Z] [DecidableEq Z] {k₁ k₂ : ℕ} {f : (ι₁ → ℂ) → (ι₂ → ℂ) → Matrix Z Z ℂ}
    (hf : GaussT2Integrable k₁ k₂ f)
    (ξ η : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂ → ℂ) :
    star ξ ⬝ᵥ (gaussT2 k₁ k₂ f *ᵥ η) =
      ∫ g : (ι₁ → ℂ) × (ι₂ → ℂ),
        star (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ξ) ⬝ᵥ (f g.1 g.2 *ᵥ (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ η))
        ∂((cgaussPi ι₁).prod (cgaussPi ι₂)) := by
  have hint : ∀ i j : Z × TensorPowerProfile ι₁ k₁ × TensorPowerProfile ι₂ k₂,
      Integrable (fun g : (ι₁ → ℂ) × (ι₂ → ℂ) =>
        star (ξ i) * η j * (f g.1 g.2 i.1 j.1 *
          (gaussQ k₁ g.1 i.2.1 * conj (gaussQ k₁ g.1 j.2.1) *
            (gaussQ k₂ g.2 i.2.2 * conj (gaussQ k₂ g.2 j.2.2)))))
        ((cgaussPi ι₁).prod (cgaussPi ι₂)) :=
    fun i j => (hf i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2).const_mul (star (ξ i) * η j)
  simp only [gaussBra2_inner_expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [integral_const_mul, gaussT2, gaussTs2, Matrix.of_apply]; ring


theorem symExtComp_reindex_of_both {Z c : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype c] [DecidableEq c] {k₁ k₂ : ℕ}
    (O : Matrix (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ)
    (h1 : ∀ (σ₁ : Equiv.Perm (Fin k₁)) z w₁ w₂ z' w₁' w₂',
      O (z, permEquiv k₁ σ₁ w₁, w₂) (z', permEquiv k₁ σ₁ w₁', w₂') = O (z, w₁, w₂) (z', w₁', w₂'))
    (h2 : ∀ (σ₂ : Equiv.Perm (Fin k₂)) z w₁ w₂ z' w₁' w₂',
      O (z, w₁, permEquiv k₂ σ₂ w₂) (z', w₁', permEquiv k₂ σ₂ w₂') = O (z, w₁, w₂) (z', w₁', w₂')) :
    DoublySitePermInvariant O := by
  dsimp only [DoublySitePermInvariant]
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  constructor
  · exact sitePermInvariant_iff.2 fun σ₁ ⟨z, w₂⟩ w₁ ⟨z', w₂'⟩ w₁' =>
      h1 σ₁ z w₁ w₂ z' w₁' w₂'
  · refine sitePermInvariant_iff.2 fun σ₂ ⟨z, p₁⟩ w₂ ⟨z', p₁'⟩ w₂' => ?_
    change symExtComp (O.reindex e₁ e₁) ((z, permEquiv k₂ σ₂ w₂), p₁)
        ((z', permEquiv k₂ σ₂ w₂'), p₁') =
      symExtComp (O.reindex e₁ e₁) ((z, w₂), p₁) ((z', w₂'), p₁')
    rw [symExtComp_apply, symExtComp_apply]
    have hcb : centerBlock (O.reindex e₁ e₁) (z, permEquiv k₂ σ₂ w₂) (z', permEquiv k₂ σ₂ w₂') =
        centerBlock (O.reindex e₁ e₁) (z, w₂) (z', w₂') := by
      ext x₁ x₁'; exact h2 σ₂ z x₁ w₂ z' x₁' w₂'
    rw [hcb]

theorem symExtComp2_mul_of_both {Z c : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype c] [DecidableEq c] {k₁ k₂ : ℕ}
    (A B : Matrix (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                  (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ)
    (hA : DoublySitePermInvariant A) :
    symExtComp2 (A * B) = symExtComp2 A * symExtComp2 B := by
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  have hm₁ : (A * B).reindex e₁ e₁ = A.reindex e₁ e₁ * B.reindex e₁ e₁ := by
    simp only [Matrix.reindex_apply]
    exact (Matrix.submatrix_mul_equiv A B e₁.symm e₁.symm e₁.symm).symm
  have hm₂ : (symExtComp (A.reindex e₁ e₁) * symExtComp (B.reindex e₁ e₁)).reindex e₂ e₂ =
      (symExtComp (A.reindex e₁ e₁)).reindex e₂ e₂ *
        (symExtComp (B.reindex e₁ e₁)).reindex e₂ e₂ := by
    simp only [Matrix.reindex_apply]
    exact (Matrix.submatrix_mul_equiv _ _ e₂.symm e₂.symm e₂.symm).symm
  change (symExtComp ((symExtComp ((A * B).reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ =
    (symExtComp ((symExtComp (A.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ *
    (symExtComp ((symExtComp (B.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃
  rw [hm₁, symExtComp_mul_of_left hA.1, hm₂, symExtComp_mul_of_left hA.2]
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv _ _ e₃.symm e₃.symm e₃.symm).symm

theorem symExtComp2_conjTranspose {Z c : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype c] [DecidableEq c] {k₁ k₂ : ℕ}
    (A : Matrix (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
                (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ) :
    symExtComp2 Aᴴ = (symExtComp2 A)ᴴ := by
  let e₁ : (Z × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((Z × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((Z × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((Z × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl Z).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((Z × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (Z × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  change (symExtComp ((symExtComp (Aᴴ.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ =
    ((symExtComp ((symExtComp (A.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃)ᴴ
  have h1 : Aᴴ.reindex e₁ e₁ = (A.reindex e₁ e₁)ᴴ := by
    ext p q; simp [Matrix.reindex_apply]
  have h2 : (symExtComp (A.reindex e₁ e₁))ᴴ.reindex e₂ e₂ =
      ((symExtComp (A.reindex e₁ e₁)).reindex e₂ e₂)ᴴ := by
    ext p q; simp [Matrix.reindex_apply]
  rw [h1, symExtComp_conjTranspose, h2, symExtComp_conjTranspose]
  ext p q; simp [Matrix.reindex_apply]

/-- Action of `symExtComp` when the operator acts as `1` on a dummy factor `B` inside the center
`(Z × B) × TP c k`. -/
theorem symExtComp_act_first {Z B c : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype B] [DecidableEq B] [Fintype c] [DecidableEq c] {k : ℕ}
    (N : Matrix (Z × QIT.TensorPower c k) (Z × QIT.TensorPower c k) ℂ) :
    symExtComp (Matrix.of fun (p q : (Z × B) × QIT.TensorPower c k) =>
        N (p.1.1, p.2) (q.1.1, q.2) * (1 : Matrix B B ℂ) p.1.2 q.1.2) =
      Matrix.of fun (p q : (Z × B) × TensorPowerProfile (c × c) k) =>
        symExtComp N (p.1.1, p.2) (q.1.1, q.2) * (1 : Matrix B B ℂ) p.1.2 q.1.2 := by
  ext ⟨⟨z, b⟩, p⟩ ⟨⟨z', b'⟩, p'⟩
  simp only [symExtComp_apply, Matrix.of_apply]
  have hblk : centerBlock (Matrix.of fun (p q : (Z × B) × QIT.TensorPower c k) =>
        N (p.1.1, p.2) (q.1.1, q.2) * (1 : Matrix B B ℂ) p.1.2 q.1.2) (z, b) (z', b') =
      (1 : Matrix B B ℂ) b b' • centerBlock N z z' := by
    ext w w'
    simp only [centerBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have hleg : ∀ (s : ℂ) (M : Matrix (QIT.TensorPower c k) (QIT.TensorPower c k) ℂ),
      symLegComp (s • M) = s • symLegComp M := fun s M => by
    unfold symLegComp
    have hlift : legLift (s • M) = s • legLift M := by
      ext x y; simp [legLift, Matrix.kroneckerMap_apply, mul_assoc]
    rw [hlift, Matrix.mul_smul, Matrix.smul_mul]
  rw [hblk, hleg, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Action of `symExtComp` when the operator acts as `1` on the tensor-power factor `TP c k`. -/
theorem symExtComp_act_center {Z c : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype c] [DecidableEq c] {k : ℕ} (M : Matrix Z Z ℂ) :
    symExtComp (M ⊗ₖ (1 : Matrix (QIT.TensorPower c k) (QIT.TensorPower c k) ℂ)) =
      M ⊗ₖ (1 : Matrix (TensorPowerProfile (c × c) k) (TensorPowerProfile (c × c) k) ℂ) :=
  symExtComp_kronecker_one M

/-- Helper: `symExtComp2` of `O_pos - O_neg` equals `gaussT2 k₁ k₂ gaussDiff`. -/
theorem symExtComp2_bellDiff {c : Type*} [Fintype c] [DecidableEq c] (k₁ k₂ : ℕ) :
    let O_pos : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
        (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
      Matrix.of fun p q => bellSites k₁ (p.1, p.2.1) (q.1, q.2.1) *
        (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.2.2 q.2.2
    let O_neg : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
        (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
      Matrix.of fun p q => bellSites k₂ (p.1, p.2.2) (q.1, q.2.2) *
        (1 : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ) p.2.1 q.2.1
    symExtComp2 (O_pos - O_neg) = gaussT2 k₁ k₂ (fun g₁ g₂ => gaussDiff g₁ g₂) := by
  dsimp only
  let O_pos : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
      (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
    Matrix.of fun p q => bellSites k₁ (p.1, p.2.1) (q.1, q.2.1) *
      (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.2.2 q.2.2
  let O_neg : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
      (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
    Matrix.of fun p q => bellSites k₂ (p.1, p.2.2) (q.1, q.2.2) *
      (1 : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ) p.2.1 q.2.1
  let e₁ : (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((c × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((c × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (c × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  have hsub : symExtComp2 (O_pos - O_neg) = symExtComp2 O_pos - symExtComp2 O_neg := by
    change (symExtComp ((symExtComp ((O_pos - O_neg).reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ = _
    have hs₁ : (O_pos - O_neg).reindex e₁ e₁ = O_pos.reindex e₁ e₁ - O_neg.reindex e₁ e₁ := rfl
    have hs₂ : ∀ M N : Matrix ((c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁)
        ((c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) ℂ,
        symExtComp (M - N) = symExtComp M - symExtComp N := fun M N => by
      have hleg_sub : ∀ P Q : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ,
          symLegComp (P - Q) = symLegComp P - symLegComp Q := fun P Q => by
        unfold symLegComp
        have hlift : legLift (P - Q) = legLift P - legLift Q := by
          ext x y; simp [legLift, Matrix.kroneckerMap_apply, sub_mul]
        rw [hlift, Matrix.mul_sub, Matrix.sub_mul]
      ext ⟨z, p⟩ ⟨z', p'⟩
      simp only [symExtComp_apply, Matrix.sub_apply]
      have hcb : centerBlock (M - N) z z' = centerBlock M z z' - centerBlock N z z' := by
        ext w w'; simp [centerBlock]
      rw [hcb, hleg_sub, Matrix.sub_apply]
    have hs₃ : ∀ M N : Matrix ((c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂)
        ((c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) ℂ,
        symExtComp (M - N) = symExtComp M - symExtComp N := fun M N => by
      have hleg_sub : ∀ P Q : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ,
          symLegComp (P - Q) = symLegComp P - symLegComp Q := fun P Q => by
        unfold symLegComp
        have hlift : legLift (P - Q) = legLift P - legLift Q := by
          ext x y; simp [legLift, Matrix.kroneckerMap_apply, sub_mul]
        rw [hlift, Matrix.mul_sub, Matrix.sub_mul]
      ext ⟨z, p⟩ ⟨z', p'⟩
      simp only [symExtComp_apply, Matrix.sub_apply]
      have hcb : centerBlock (M - N) z z' = centerBlock M z z' - centerBlock N z z' := by
        ext w w'; simp [centerBlock]
      rw [hcb, hleg_sub, Matrix.sub_apply]
    rw [hs₁, hs₂]; exact congrArg (fun M => M.reindex e₃ e₃) (hs₃ _ _)
  have hpos : symExtComp2 O_pos =
      Matrix.of fun p q =>
        gaussT k₁ (fun g₁ => (gaussY g₁)ᵀ - 1) (p.1, p.2.1) (q.1, q.2.1) *
          (1 : Matrix (TensorPowerProfile (c × c) k₂) (TensorPowerProfile (c × c) k₂) ℂ) p.2.2 q.2.2 := by
    change (symExtComp ((symExtComp (O_pos.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ = _
    have h1 : symExtComp (O_pos.reindex e₁ e₁) =
        Matrix.of fun (p q : (c × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) =>
          symExtComp (bellSites k₁) (p.1.1, p.2) (q.1.1, q.2) *
            (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.1.2 q.1.2 :=
      symExtComp_act_first (bellSites k₁)
    rw [h1]
    have heq1 : (Matrix.of fun (p q : (c × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) =>
          symExtComp (bellSites k₁) (p.1.1, p.2) (q.1.1, q.2) *
            (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.1.2 q.1.2).reindex e₂ e₂ =
        (Matrix.of fun (p q : c × TensorPowerProfile (c × c) k₁) =>
          symExtComp (bellSites k₁) p q) ⊗ₖ
          (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) := by
      ext ⟨⟨z, p₁⟩, w₂⟩ ⟨⟨z', p₁'⟩, w₂'⟩; rfl
    rw [heq1, symExtComp_act_center]
    ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.of_apply, survivor_bell_sum, e₃, Equiv.prodAssoc_symm_apply]
  have hneg : symExtComp2 O_neg =
      Matrix.of fun p q =>
        gaussT k₂ (fun g₂ => (gaussY g₂)ᵀ - 1) (p.1, p.2.2) (q.1, q.2.2) *
          (1 : Matrix (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₁) ℂ) p.2.1 q.2.1 := by
    change (symExtComp ((symExtComp (O_neg.reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ = _
    have heq0 : O_neg.reindex e₁ e₁ =
        (Matrix.of fun (p q : c × QIT.TensorPower c k₂) => bellSites k₂ p q) ⊗ₖ
          (1 : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ) := by
      ext ⟨⟨z, w₂⟩, w₁⟩ ⟨⟨z', w₂'⟩, w₁'⟩; rfl
    rw [heq0, symExtComp_act_center]
    have heq2 : ((Matrix.of fun (p q : c × QIT.TensorPower c k₂) => bellSites k₂ p q) ⊗ₖ
          (1 : Matrix (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₁) ℂ)).reindex e₂ e₂ =
        Matrix.of fun (p q : (c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) =>
          bellSites k₂ (p.1.1, p.2) (q.1.1, q.2) *
            (1 : Matrix (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₁) ℂ) p.1.2 q.1.2 := by
      ext ⟨⟨z, p₁⟩, w₂⟩ ⟨⟨z', p₁'⟩, w₂'⟩; rfl
    rw [heq2, symExtComp_act_first (Z := c) (B := TensorPowerProfile (c × c) k₁) (bellSites k₂)]
    ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, survivor_bell_sum,
      e₃, Equiv.prodAssoc_symm_apply]
  rw [hsub, hpos, hneg]
  ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
  simp only [Matrix.sub_apply, Matrix.of_apply, gaussT2, gaussTs2]
  have hY : ∀ g₁ g₂ : c × c → ℂ,
      gaussDiff g₁ g₂ z z' = ((gaussY g₁)ᵀ - 1) z z' - ((gaussY g₂)ᵀ - 1) z z' := fun g₁ g₂ => by
    simp only [gaussDiff, gaussY, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.transpose_apply, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  have hint_Y : ∀ (k : ℕ), GaussTsIntegrable k (fun g : c × c → ℂ => ((gaussY g)ᵀ - 1) z z') :=
    fun k => by
      have hcont : Continuous fun g : c × c → ℂ => ((gaussY g)ᵀ - 1) z z' := by
        simp only [Matrix.sub_apply, Matrix.transpose_apply, gaussY_apply, gaussD_apply]
        fun_prop
      refine gaussTsIntegrable_of_norm_le_poly hcont.aestronglyMeasurable
        (C := (Fintype.card c : ℝ)⁻¹ + 1) (m := 1) fun g => ?_
      have h1 : ‖(gaussY g)ᵀ z z'‖ ≤ (Fintype.card c : ℝ)⁻¹ * gaussNormSq g := by
        rw [Matrix.transpose_apply, gaussY_apply, norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          ((norm_entry_le' _ _ _).trans (norm_gaussD_le_gaussNormSq g))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      have h2 : ‖(1 : Matrix c c ℂ) z z'‖ ≤ 1 := by
        rw [Matrix.one_apply]; split_ifs <;> norm_num
      have hgn : 0 ≤ gaussNormSq g := gaussNormSq_nonneg g
      have hc : (0 : ℝ) ≤ (Fintype.card c : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      calc ‖((gaussY g)ᵀ - 1) z z'‖ ≤ ‖(gaussY g)ᵀ z z'‖ + ‖(1 : Matrix c c ℂ) z z'‖ :=
            norm_sub_le _ _
        _ ≤ (Fintype.card c : ℝ)⁻¹ * gaussNormSq g + 1 := add_le_add h1 h2
        _ ≤ ((Fintype.card c : ℝ)⁻¹ + 1) * (1 + gaussNormSq g) ^ 1 := by
            rw [pow_one]; nlinarith
  have hi1 : Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
      (((gaussY g.1)ᵀ - 1) z z' * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁'))) *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))
      ((cgaussPi (c × c)).prod (cgaussPi (c × c))) :=
    (hint_Y k₁ p₁ p₁').mul_prod (integrable_gaussQ_mul_conj k₂ p₂ p₂')
  have hi2 : Integrable (fun g : (c × c → ℂ) × (c × c → ℂ) =>
      (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
        (((gaussY g.2)ᵀ - 1) z z' * (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))))
      ((cgaussPi (c × c)).prod (cgaussPi (c × c))) :=
    (integrable_gaussQ_mul_conj k₁ p₁ p₁').mul_prod (hint_Y k₂ p₂ p₂')
  have heq : (fun g : (c × c → ℂ) × (c × c → ℂ) =>
      gaussDiff g.1 g.2 z z' * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁') *
        (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')))) =
      fun g =>
        (((gaussY g.1)ᵀ - 1) z z' * (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁'))) *
          (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂')) -
        (gaussQ k₁ g.1 p₁ * conj (gaussQ k₁ g.1 p₁')) *
          (((gaussY g.2)ᵀ - 1) z z' * (gaussQ k₂ g.2 p₂ * conj (gaussQ k₂ g.2 p₂'))) :=
    funext fun g => by rw [hY g.1 g.2]; ring
  rw [heq, integral_sub hi1 hi2, integral_prod _ hi1, integral_prod _ hi2]
  simp_rw [integral_const_mul, integral_gaussQ_mul_conj k₂ p₂ p₂', integral_mul_const,
    integral_gaussQ_mul_conj k₁ p₁ p₁', gaussT_apply, Matrix.one_apply]
  ring

/-- Helper: `symExtComp2` of `1 ⊗ (siteCountProj w K₁ ⊗ siteCountProj w K₂)`. -/
theorem symExtComp2_siteCountProj2 {c : Type*} [Fintype c] [DecidableEq c]
    (k₁ k₂ : ℕ) (w : c → ℂ) (K₁ K₂ : ℕ) :
    let O : Matrix (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂)
        (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ℂ :=
      (1 : Matrix c c ℂ) ⊗ₖ (siteCountProj k₁ w K₁ ⊗ₖ siteCountProj k₂ w K₂)
    symExtComp2 O = (1 : Matrix c c ℂ) ⊗ₖ (countProj k₁ w K₁ ⊗ₖ countProj k₂ w K₂) := by
  dsimp only
  let e₁ : (c × QIT.TensorPower c k₁ × QIT.TensorPower c k₂) ≃
      ((c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) :=
    ((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  let e₂ : ((c × QIT.TensorPower c k₂) × TensorPowerProfile (c × c) k₁) ≃
      ((c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) :=
    (Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl c).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let e₃ : ((c × TensorPowerProfile (c × c) k₁) × TensorPowerProfile (c × c) k₂) ≃
      (c × TensorPowerProfile (c × c) k₁ × TensorPowerProfile (c × c) k₂) :=
    Equiv.prodAssoc _ _ _
  change (symExtComp ((symExtComp (((1 : Matrix c c ℂ) ⊗ₖ
    (siteCountProj k₁ w K₁ ⊗ₖ siteCountProj k₂ w K₂)).reindex e₁ e₁)).reindex e₂ e₂)).reindex e₃ e₃ = _
  have h1 : ((1 : Matrix c c ℂ) ⊗ₖ (siteCountProj k₁ w K₁ ⊗ₖ siteCountProj k₂ w K₂)).reindex e₁ e₁ =
      ((1 : Matrix (c × QIT.TensorPower c k₂) (c × QIT.TensorPower c k₂) ℂ) ⊗ₖ
        siteCountProj k₁ w K₁) *
      (Matrix.of fun (p q : (c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) =>
        (1 : Matrix c c ℂ) p.1.1 q.1.1 * siteCountProj k₂ w K₂ p.1.2 q.1.2 *
          (1 : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ) p.2 q.2) := by
    ext ⟨⟨z, w₂⟩, w₁⟩ ⟨⟨z', w₂'⟩, w₁'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
      e₁, Equiv.symm_trans_apply, Equiv.prodAssoc_apply, Equiv.symm_symm,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Equiv.refl_symm, Equiv.refl_apply,
      ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hz : z = z' <;> by_cases hw2 : w₂ = w₂' <;> by_cases hw1 : w₁ = w₁' <;>
      simp [hz, hw2, hw1]
  rw [h1, symExtComp_mul_of_left (sitePermInvariant_kronecker_siteCountProj k₁ w K₁),
    symExtComp_kronecker_siteCountProj k₁ w K₁]
  have hmid : symExtComp (Matrix.of fun (p q : (c × QIT.TensorPower c k₂) × QIT.TensorPower c k₁) =>
      (1 : Matrix c c ℂ) p.1.1 q.1.1 * siteCountProj k₂ w K₂ p.1.2 q.1.2 *
        (1 : Matrix (QIT.TensorPower c k₁) (QIT.TensorPower c k₁) ℂ) p.2 q.2) =
      ((1 : Matrix c c ℂ) ⊗ₖ siteCountProj k₂ w K₂) ⊗ₖ
        (1 : Matrix (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₁) ℂ) :=
    symExtComp_act_center ((1 : Matrix c c ℂ) ⊗ₖ siteCountProj k₂ w K₂)
  rw [hmid]
  have h2 : (((1 : Matrix (c × QIT.TensorPower c k₂) (c × QIT.TensorPower c k₂) ℂ) ⊗ₖ
        countProj k₁ w K₁) *
      (((1 : Matrix c c ℂ) ⊗ₖ siteCountProj k₂ w K₂) ⊗ₖ
        (1 : Matrix (TensorPowerProfile (c × c) k₁) (TensorPowerProfile (c × c) k₁) ℂ))).reindex e₂ e₂ =
      ((1 : Matrix (c × TensorPowerProfile (c × c) k₁) (c × TensorPowerProfile (c × c) k₁) ℂ) ⊗ₖ
        siteCountProj k₂ w K₂) *
      (Matrix.of fun (p q : (c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) =>
        (1 : Matrix c c ℂ) p.1.1 q.1.1 * countProj k₁ w K₁ p.1.2 q.1.2 *
          (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.2 q.2) := by
    ext ⟨⟨z, p₁⟩, w₂⟩ ⟨⟨z', p₁'⟩, w₂'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
      e₂, Equiv.symm_trans_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_symm,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Equiv.refl_symm, Equiv.refl_apply,
      ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hz : z = z' <;> by_cases hp1 : p₁ = p₁' <;> by_cases hw2 : w₂ = w₂' <;>
      simp [hz, hp1, hw2] <;> ring
  rw [h2, symExtComp_mul_of_left (sitePermInvariant_kronecker_siteCountProj k₂ w K₂),
    symExtComp_kronecker_siteCountProj k₂ w K₂,
    show (Matrix.of fun (p q : (c × TensorPowerProfile (c × c) k₁) × QIT.TensorPower c k₂) =>
        (1 : Matrix c c ℂ) p.1.1 q.1.1 * countProj k₁ w K₁ p.1.2 q.1.2 *
          (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) p.2 q.2) =
      ((1 : Matrix c c ℂ) ⊗ₖ countProj k₁ w K₁) ⊗ₖ
        (1 : Matrix (QIT.TensorPower c k₂) (QIT.TensorPower c k₂) ℂ) from rfl,
    symExtComp_act_center ((1 : Matrix c c ℂ) ⊗ₖ countProj k₁ w K₁)]
  ext ⟨z, p₁, p₂⟩ ⟨z', p₁', p₂'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e₃, Equiv.prodAssoc_symm_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hz : z = z' <;> by_cases hp1 : p₁ = p₁' <;> by_cases hp2 : p₂ = p₂' <;>
    simp [hz, hp1, hp2] <;> ring

/-- Lifting `sitesLens ℛ p` on `1` gives `regPresProj ℛ (Finset.univ.image p)`. -/
theorem sitesLens_op_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), Function.Injective p →
      (sitesLens ℛ p).op 1 = regPresProj ℛ (Finset.univ.image p)
  | 0, p, _ => by
      change (LAppCountsAAux.unitLens (Ω := Ω)).op (1 : Matrix PUnit PUnit ℂ) = regPresProj ℛ ∅
      rw [LAppCountsAAux.unitLens_op_one]
      simp [regPresProj]
  | m + 1, p, hp => by
      have hp' : Function.Injective (fun t : Fin m => p t.succ) :=
        fun _ _ h => Fin.succ_injective _ (hp h)
      have h0 : p 0 ∉ Finset.univ.image (fun t : Fin m => p t.succ) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro t ht; exact Fin.succ_ne_zero t (hp ht)
      have himg : Finset.univ.image p = insert (p 0) (Finset.univ.image (fun t : Fin m => p t.succ)) := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨t, rfl⟩; exact Fin.cases (Or.inl rfl) (fun t' => Or.inr ⟨t', rfl⟩) t
        · rintro (rfl | ⟨t', rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨t'.succ, rfl⟩
      rw [sitesLens]
      refine (congrArg _ (show (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) m) _ ℂ) =
          (1 : Matrix (TC.Dat k) _ ℂ) ⊗ₖ (1 : Matrix (QIT.TensorPower (TC.Dat k) m) _ ℂ) from
          Matrix.one_kronecker_one.symm)).trans ?_
      refine (TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ _ hp')
          (indep_sitesLens ℛ _ fun t h => Fin.succ_ne_zero t (hp h.symm)) _ _).trans ?_
      rw [sitesLens_op_one ℛ _ hp', himg, regPresProj, regPresProj,
        Finset.noncommProd_insert_of_notMem _ _ _ _ h0]
      rfl

/-- Lifting `sitesLens ℛ p` on `siteProjWord m w f` gives `regDirWord`. -/
theorem sitesLens_op_siteProjWord {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (w : TC.Dat k → ℂ) :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), Function.Injective p → ∀ (f : Fin m → Bool),
      (sitesLens ℛ p).op (siteProjWord m w f) =
        regDirWord ℛ (Finset.univ.image p)
          ((Finset.univ.filter fun t : Fin m => f t = true).image p) w
  | 0, p, _, f => by
      have h1 : siteProjWord 0 w f = 1 := by
        ext a b; cases a; cases b
        simp only [siteProjWord, Matrix.of_apply, Fin.prod_univ_zero]
        change (1 : ℂ) = (1 : Matrix PUnit PUnit ℂ) PUnit.unit PUnit.unit
        simp [Matrix.one_apply_eq]
      rw [h1, sitesLens]
      change (LAppCountsAAux.unitLens (Ω := Ω)).op (1 : Matrix PUnit PUnit ℂ) = _
      rw [LAppCountsAAux.unitLens_op_one]
      have hemp : (Finset.univ.image p : Finset (TC.Addr L)) = ∅ := by simp
      rw [hemp]; simp [regDirWord]
  | m + 1, p, hp, f => by
      have hp' : Function.Injective (fun t : Fin m => p t.succ) :=
        fun _ _ h => Fin.succ_injective _ (hp h)
      have h0 : p 0 ∉ Finset.univ.image (fun t : Fin m => p t.succ) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro t ht; exact Fin.succ_ne_zero t (hp ht)
      have himg : Finset.univ.image p = insert (p 0) (Finset.univ.image (fun t : Fin m => p t.succ)) := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨t, rfl⟩; exact Fin.cases (Or.inl rfl) (fun t' => Or.inr ⟨t', rfl⟩) t
        · rintro (rfl | ⟨t', rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨t'.succ, rfl⟩
      have hsplit : siteProjWord (m + 1) w f =
          (if f 0 then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)) ⊗ₖ
            siteProjWord m w (fun t => f t.succ) := by
        ext ⟨a₀, a'⟩ ⟨b₀, b'⟩
        simp only [siteProjWord, Matrix.of_apply, Matrix.kroneckerMap_apply, Fin.prod_univ_succ]
        rfl
      rw [sitesLens, hsplit]
      refine (TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) (sitesLens_lawful ℛ _ hp')
          (indep_sitesLens ℛ _ fun t h => Fin.succ_ne_zero t (hp h.symm)) _ _).trans ?_
      rw [sitesLens_op_siteProjWord ℛ w _ hp',
        show regDirWord ℛ (Finset.univ.image p)
            ((Finset.univ.filter fun t : Fin (m + 1) => f t = true).image p) w =
          ℛ.op1 (p 0) (if p 0 ∈ (Finset.univ.filter fun t : Fin (m + 1) => f t = true).image p
            then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)) *
          (Finset.univ.image fun t : Fin m => p t.succ).noncommProd
            (fun a => ℛ.op1 a (if a ∈ (Finset.univ.filter fun t : Fin (m + 1) => f t = true).image p
              then Matrix.vecMulVec w (star w) else 1 - Matrix.vecMulVec w (star w)))
            (fun x _ y _ hxy => ℛ.op1_commute hxy _ _) by
          rw [regDirWord, himg, Finset.noncommProd_insert_of_notMem _ _ _ _ h0]]
      congr 1
      · congr 1
        have hmem0 : p 0 ∈ (Finset.univ.filter fun t : Fin (m + 1) => f t = true).image p ↔
            f 0 = true := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨t, ht, hpt⟩ => by rwa [← hp hpt], fun h => ⟨0, h, rfl⟩⟩
        by_cases hf0 : f 0 = true <;> simp [hf0, hmem0]
      · refine Finset.noncommProd_congr rfl (fun a ha => ?_)
          (fun x _ y _ hxy => ℛ.op1_commute hxy _ _)
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp ha
        have hmem : p t.succ ∈ (Finset.univ.filter fun s : Fin (m + 1) => f s = true).image p ↔
            p t.succ ∈ (Finset.univ.filter fun s : Fin m => f s.succ = true).image
              (fun s => p s.succ) := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨s, hs, hps⟩ => ⟨t, by rwa [hp hps] at hs, rfl⟩,
            fun ⟨s, hs, hps⟩ => ⟨s.succ, hs, hps⟩⟩
        simp only [hmem]

/-- Lifting `sitesLens ℛ p` on `siteCountProj m w K` gives `regCountProj`. -/
theorem sitesLens_op_siteCountProj {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1)
    {m : ℕ} (p : Fin m → TC.Addr L) (hp : Function.Injective p) (K : ℕ) :
    (sitesLens ℛ p).op (siteCountProj m w K) =
      regCountProj ℛ (Finset.univ.image p) w K := by
  rw [siteCountProj_eq_sum_siteProjWord m hw K, TC.Lens.op_sum, regCountProj]
  refine Finset.sum_nbij'
    (fun f => (Finset.univ.filter fun t : Fin m => f t = true).image p)
    (fun A => fun t : Fin m => decide (p t ∈ A)) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.image_subset_image (Finset.subset_univ _), by
      rw [Finset.card_image_of_injective _ hp, hf.2]⟩
  · intro A hA
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have himg : (Finset.univ.filter fun t : Fin m => decide (p t ∈ A) = true).image p = A := by
      ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro ha; obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (hsub ha); exact ⟨t, ha, rfl⟩
    rw [← Finset.card_image_of_injective _ hp, himg, hcard]
  · intro f _; funext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : f t = true
    · simp [h, show ∃ s, f s = true ∧ p s = p t from ⟨t, h, rfl⟩]
    · simp only [h, decide_eq_false_iff_not, not_exists, not_and, Bool.false_eq_true, iff_false]
      intro s hs hps; exact h (by rwa [← hp hps])
  · intro A hA
    have hsub := (Finset.mem_powersetCard.mp hA).1
    ext a; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq]
    exact ⟨fun ⟨_, ht, he⟩ => he ▸ ht,
      fun ha => let ⟨t, _, ht⟩ := Finset.mem_image.mp (hsub ha); ⟨t, ht ▸ ha, ht⟩⟩
  · intro f _; exact sitesLens_op_siteProjWord ℛ w p hp f

/-- Lifting `sitesLens ℛ p` on `siteSum m A` gives `∑ t, ℛ.op1 (p t) A`. -/
theorem sitesLens_op_siteSum {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (A : CMatrix (TC.Dat k)) :
    ∀ {m : ℕ} (p : Fin m → TC.Addr L), Function.Injective p →
      (sitesLens ℛ p).op (siteSum m A) = ∑ t : Fin m, ℛ.op1 (p t) A *
        regPresProj ℛ (Finset.univ.image p)
  | 0, p, _ => by
      simp [sitesLens, siteSum]
  | m + 1, p, hp => by
      have hp' : Function.Injective (fun t : Fin m => p t.succ) :=
        fun _ _ h => Fin.succ_injective _ (hp h)
      have hind := indep_sitesLens ℛ (fun t : Fin m => p t.succ)
        fun t h => Fin.succ_ne_zero t (hp h.symm)
      have hs := sitesLens_lawful ℛ (fun t : Fin m => p t.succ) hp'
      have h0 : p 0 ∉ Finset.univ.image (fun t : Fin m => p t.succ) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro t ht; exact Fin.succ_ne_zero t (hp ht)
      have himg : Finset.univ.image p = insert (p 0) (Finset.univ.image (fun t : Fin m => p t.succ)) := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨t, rfl⟩; exact Fin.cases (Or.inl rfl) (fun t' => Or.inr ⟨t', rfl⟩) t
        · rintro (rfl | ⟨t', rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨t'.succ, rfl⟩
      have hsum : siteSum (m + 1) A = A ⊗ₖ 1 + 1 ⊗ₖ siteSum m A := by
        ext ⟨a₀, a'⟩ ⟨b₀, b'⟩
        simp only [siteSum, Matrix.sum_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
          Fin.sum_univ_succ, siteOp_apply]
        congr 1
        · by_cases ha : a' = b'
          · subst ha
            simp [Fin.forall_fin_succ]
          · have hne : ¬ ∀ s : Fin m,
                tensorPowerEquiv m a' s = tensorPowerEquiv m b' s :=
              fun h => ha ((tensorPowerEquiv m).injective (funext h))
            simp [Fin.forall_fin_succ, ha, hne]
        · rw [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hab : a₀ = b₀
          · subst hab; simp [Fin.forall_fin_succ, siteOp_apply]
          · simp [Fin.forall_fin_succ, hab, (Fin.succ_ne_zero t).symm]
      rw [sitesLens, hsum]
      refine (TC.Lens.op_add _ _ _).trans ?_
      change ((ℛ.lens (p 0)).pair (sitesLens ℛ fun t => p t.succ)).op (A ⊗ₖ 1) +
          ((ℛ.lens (p 0)).pair (sitesLens ℛ fun t => p t.succ)).op (1 ⊗ₖ siteSum m A) = _
      rw [TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) hs hind A 1,
        TC.Lens.op_pair_kronecker (ℛ.lawful (p 0)) hs hind 1 (siteSum m A),
        sitesLens_op_one ℛ _ hp', sitesLens_op_siteSum ℛ A _ hp',
        Fin.sum_univ_succ,
        show regPresProj ℛ (Finset.univ.image p) =
          ℛ.op1 (p 0) 1 * regPresProj ℛ (Finset.univ.image fun t : Fin m => p t.succ) by
          rw [regPresProj, himg, Finset.noncommProd_insert_of_notMem _ _ _ _ h0]; rfl,
        show (ℛ.lens (p 0)).op A = ℛ.op1 (p 0) A from rfl,
        show (ℛ.lens (p 0)).op 1 = ℛ.op1 (p 0) 1 from rfl, Finset.mul_sum]
      congr 1
      · rw [← Matrix.mul_assoc, ← ℛ.op1_mul, Matrix.mul_one]
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hcomm : Commute (ℛ.op1 (p 0) 1) (ℛ.op1 (p t.succ) A) :=
          ℛ.op1_commute (fun h => Fin.succ_ne_zero t (hp h.symm)) 1 A
        rw [← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc]

/-- Lifting `centerSitesLens ℛ Y p` on `bellSites m` gives `Ssum ℛ Y (image p) * regPresProj`. -/
theorem centerSitesLens_op_bellSites {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {Y : TC.Addr L} {m : ℕ} (p : Fin m → TC.Addr L)
    (hp : Function.Injective p) (hY : ∀ t, Y ≠ p t) :
    (centerSitesLens ℛ Y p).op (bellSites m) =
      Ssum ℛ Y (Finset.univ.image p) * regPresProj ℛ (Finset.univ.image p) := by
  have hind := indep_sitesLens ℛ p hY
  have hs := sitesLens_lawful ℛ p hp
  unfold bellSites
  rw [TC.Lens.op_smul, TC.Lens.op_sum]
  simp_rw [TC.Lens.op_sum, centerSitesLens, TC.Lens.op_pair_kronecker (ℛ.lawful Y) hs hind,
    sitesLens_op_siteSum ℛ _ p hp, Finset.mul_sum, ← Matrix.mul_assoc]
  have hswap : ∑ i : TC.Dat k, ∑ j : TC.Dat k, ∑ t : Fin m,
        ℛ.op1 Y (Matrix.single i j 1) * ℛ.op1 (p t) (Matrix.single i j 1) *
          regPresProj ℛ (Finset.univ.image p) =
      ∑ t : Fin m, (∑ i : TC.Dat k, ∑ j : TC.Dat k,
        ℛ.op1 Y (Matrix.single i j 1) * ℛ.op1 (p t) (Matrix.single i j 1)) *
          regPresProj ℛ (Finset.univ.image p) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, ∑ t, _
        = ∑ j, ∑ t, ∑ i, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t, ∑ j, ∑ i, _ := Finset.sum_comm
      _ = ∑ t, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [show ∀ M : CMatrix (TC.Dat k), (ℛ.lens Y).op M = ℛ.op1 Y M from fun _ => rfl]
  rw [hswap, ← Finset.sum_mul, ← smul_mul_assoc, Finset.smul_sum,
    show Ssum ℛ Y (Finset.univ.image p) = ∑ t : Fin m, ℛ.bellAt Y (p t) from
      Finset.sum_image fun _ _ _ _ h => hp h]
  congr 1; refine Finset.sum_congr rfl fun t _ => ?_
  rw [TC.Regs.bellAt]
  have hbp : LC.bellProj (TC.Dat k) = (Fintype.card (TC.Dat k) : ℂ)⁻¹ •
      ∑ i : TC.Dat k, ∑ j : TC.Dat k, Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single i j (1 : ℂ) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    rw [LC.bellProj_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hx : x₁ = x₂
    · by_cases hy : y₁ = y₂
      · subst hx; subst hy
        rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single x₁]
        · rw [Finset.sum_eq_single y₁]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg fun h => hy h.2]
        have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
            (if a = x₁ ∧ b = y₁ then (1 : ℂ) else 0) *
              (if a = x₂ ∧ b = y₂ then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
            by_cases h1 : a = x₁ ∧ b = y₁
            · rw [if_pos h1, one_mul, if_neg fun h2 => hy (h1.2.symm.trans h2.2)]
            · rw [if_neg h1, zero_mul]
        rw [hz, mul_zero]
    · rw [if_neg fun h => hx h.1]
      have hz : ∑ a : TC.Dat k, ∑ b : TC.Dat k,
          (if a = x₁ ∧ b = y₁ then (1 : ℂ) else 0) *
            (if a = x₂ ∧ b = y₂ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases h1 : a = x₁ ∧ b = y₁
          · rw [if_pos h1, one_mul, if_neg fun h2 => hx (h1.1.symm.trans h2.1)]
          · rw [if_neg h1, zero_mul]
      rw [hz, mul_zero]
  rw [hbp]
  change _ = ((ℛ.lens Y).pair (ℛ.lens (p t))).op _
  rw [TC.Lens.op_smul, TC.Lens.op_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [TC.Lens.op_sum]
  refine Finset.sum_congr rfl fun j _ =>
    (TC.Lens.op_pair_kronecker (ℛ.lawful Y) (ℛ.lawful (p t)) (ℛ.indep Y (p t) (hY t)) _ _).symm

/-- Slice a vector `v : Ω → ℂ` along the fibers of a lawful lens `ℓ : TC.Lens Ω V`. -/
def lensFiber {Ω V : Type*} (ℓ : TC.Lens Ω V) (v₀ : V) : Type _ :=
  {z : Ω // ℓ.get z = some v₀}

def lensSlice {Ω V : Type*} (ℓ : TC.Lens Ω V) (v₀ : V) (v : Ω → ℂ) (z : lensFiber ℓ v₀) : V → ℂ :=
  fun x => v (ℓ.set z.1 x)

theorem sum_lensSlice_quad {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens Ω V} (hℓ : ℓ.Lawful) (v₀ : V) (O : Matrix V V ℂ) (v : Ω → ℂ) :
    (∑ z ∈ Finset.univ.filter (fun z : Ω => ℓ.get z = some v₀),
      star (fun x => v (ℓ.set z x)) ⬝ᵥ (O *ᵥ fun x => v (ℓ.set z x))) =
      star v ⬝ᵥ (ℓ.op O *ᵥ v) := by
  let fib := Finset.univ.filter (fun z : Ω => ℓ.get z = some v₀)
  let pres := Finset.univ.filter (fun ω : Ω => (ℓ.get ω).isSome = true)
  have hrhs : star v ⬝ᵥ (ℓ.op O *ᵥ v) =
      ∑ ω ∈ pres, ∑ ω' ∈ pres, star (v ω) * (ℓ.op O ω ω' * v ω') := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω => (ℓ.get ω).isSome = true)]
    have hz1 : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ¬ (ℓ.get ω).isSome = true),
        ∑ ω' : Ω, star (v ω) * (ℓ.op O ω ω' * v ω') = 0 :=
      Finset.sum_eq_zero fun ω hω => Finset.sum_eq_zero fun ω' _ => by
        have hn : ℓ.get ω = none := by
          cases hg : ℓ.get ω <;> simp_all
        simp [TC.Lens.op_apply, TC.Lens.link, hn]
    rw [hz1, add_zero]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω' : Ω => (ℓ.get ω').isSome = true)]
    have hz2 : ∑ ω' ∈ Finset.univ.filter (fun ω' : Ω => ¬ (ℓ.get ω').isSome = true),
        star (v ω) * (ℓ.op O ω ω' * v ω') = 0 :=
      Finset.sum_eq_zero fun ω' hω' => by
        have hn : ℓ.get ω' = none := by
          cases hg : ℓ.get ω' <;> simp_all
        simp [TC.Lens.op_apply, TC.Lens.link_of_get_right_eq_none hn]
    rw [hz2, add_zero]
  rw [hrhs]
  have hbij : ∑ ω ∈ pres, ∑ ω' ∈ pres, star (v ω) * (ℓ.op O ω ω' * v ω') =
      ∑ p ∈ fib ×ˢ (Finset.univ : Finset V),
        ∑ q ∈ fib ×ˢ (Finset.univ : Finset V),
          star (v (ℓ.set p.1 p.2)) * (ℓ.op O (ℓ.set p.1 p.2) (ℓ.set q.1 q.2) * v (ℓ.set q.1 q.2)) := by
    refine Finset.sum_nbij' (fun ω => (ℓ.set ω v₀, (ℓ.get ω).getD v₀))
      (fun p => ℓ.set p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro ω hω
      have hne : ∃ x, ℓ.get ω = some x := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω).2
      obtain ⟨x, hx⟩ := hne
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [hℓ.get_set, hx]⟩, Finset.mem_univ _⟩
    · intro p hp
      have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hℓ.get_set, hz]⟩
    · intro ω hω
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω).2
      simp only [hx, Option.getD_some, hℓ.set_set, hℓ.set_get ω x hx]
    · intro p hp
      have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      ext
      · simp only [hℓ.set_set, hℓ.set_get p.1 v₀ hz]
      · simp [hℓ.get_set, hz]
    · intro ω hω
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω).2
      have hset : ℓ.set (ℓ.set ω v₀) ((ℓ.get ω).getD v₀) = ω := by
        simp only [hx, Option.getD_some, hℓ.set_set, hℓ.set_get ω x hx]
      rw [hset]
      refine Finset.sum_nbij' (fun ω' => (ℓ.set ω' v₀, (ℓ.get ω').getD v₀))
        (fun q => ℓ.set q.1 q.2) ?_ ?_ ?_ ?_ ?_
      · intro ω' hω'
        obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω').2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [hℓ.get_set, hx']⟩, Finset.mem_univ _⟩
      · intro q hq
        have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hℓ.get_set, hz]⟩
      · intro ω' hω'
        obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω').2
        simp only [hx', Option.getD_some, hℓ.set_set, hℓ.set_get ω' x' hx']
      · intro q hq
        have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
        ext
        · simp only [hℓ.set_set, hℓ.set_get q.1 v₀ hz]
        · simp [hℓ.get_set, hz]
      · intro ω' hω'
        obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hω').2
        simp only [hx', Option.getD_some, hℓ.set_set, hℓ.set_get ω' x' hx']
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hgz := (Finset.mem_filter.mp hz).2
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product, Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun x' _ => ?_
    have hlink : ℓ.link (ℓ.set z x) (ℓ.set z x') = some (x, x') := by
      simp only [TC.Lens.link, hℓ.get_set z x, hℓ.get_set z x', Option.map_some, hℓ.set_set, hgz,
        hℓ.set_get z v₀ hgz, ↓reduceIte]
    rw [TC.Lens.op_apply, hlink, Option.elim_some]
  · intro z' hz' hne
    have hgz' := (Finset.mem_filter.mp hz').2
    refine Finset.sum_eq_zero fun x' _ => ?_
    have hlink : ℓ.link (ℓ.set z x) (ℓ.set z' x') = none := by
      rw [TC.Lens.link, hℓ.get_set z x, hℓ.get_set z' x', hgz, hgz']
      simp only [Option.map_some, Option.bind_some, hℓ.set_set]
      rw [if_neg]
      intro heq
      apply hne
      calc z' = ℓ.set (ℓ.set z' x') v₀ := by rw [hℓ.set_set, hℓ.set_get z' v₀ hgz']
        _ = ℓ.set (ℓ.set z x') v₀ := by rw [← heq]
        _ = z := by rw [hℓ.set_set, hℓ.set_get z v₀ hgz]
    rw [TC.Lens.op_apply, hlink, Option.elim_none, zero_mul, mul_zero]
  · intro h; exact absurd hz h

/-- `Q₁ * Q₂` is a Hermitian idempotent when `S₁, S₂` are disjoint and `w` is unit. -/
theorem regCountProj_pair_isHermitian_idem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {S₁ S₂ : Finset (TC.Addr L)} (hdisj : Disjoint S₁ S₂)
    {w : TC.Dat k → ℂ} (hw : star w ⬝ᵥ w = 1) (K₁ K₂ : ℕ) :
    let Q := regCountProj ℛ S₁ w K₁ * regCountProj ℛ S₂ w K₂
    Q.IsHermitian ∧ Q * Q = Q := by
  dsimp only
  have h1 := regCountProj_isHermitian ℛ S₁ w K₁
  have h2 := regCountProj_isHermitian ℛ S₂ w K₂
  have hsq1 : regCountProj ℛ S₁ w K₁ * regCountProj ℛ S₁ w K₁ = regCountProj ℛ S₁ w K₁ := by
    simpa using regCountProj_mul_regCountProj ℛ S₁ hw K₁ K₁
  have hsq2 : regCountProj ℛ S₂ w K₂ * regCountProj ℛ S₂ w K₂ = regCountProj ℛ S₂ w K₂ := by
    simpa using regCountProj_mul_regCountProj ℛ S₂ hw K₂ K₂
  have hc := regCountProj_commute_of_disjoint ℛ hdisj w K₁ K₂
  exact ⟨by show (regCountProj ℛ S₁ w K₁ * regCountProj ℛ S₂ w K₂)ᴴ = _
            rw [Matrix.conjTranspose_mul, h1.eq, h2.eq, hc.eq],
         by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (regCountProj ℛ S₂ w K₂), ← hc.eq,
              Matrix.mul_assoc, hsq2, ← Matrix.mul_assoc, hsq1]⟩

/-- Helper: `‖ℛ.op1 Y 1‖ ≤ 1`. -/
theorem norm_op1_one_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (Y : TC.Addr L) : ‖ℛ.op1 Y 1‖ ≤ 1 := by
  refine TC.norm_le_of_sum_norm_sq_le zero_le_one fun v => ?_
  have hH : (ℛ.op1 Y 1).IsHermitian := ℛ.op1_isHermitian Y Matrix.isHermitian_one
  have hsq : ℛ.op1 Y 1 * ℛ.op1 Y 1 = ℛ.op1 Y 1 := by rw [← ℛ.op1_mul, Matrix.mul_one]
  have hle : ℛ.op1 Y 1 ≤ 1 := by
    rw [Matrix.le_iff, show (1 - ℛ.op1 Y 1) = (1 - ℛ.op1 Y 1)ᴴ * (1 - ℛ.op1 Y 1) by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq, sub_self, sub_zero]]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  rw [TC.sum_norm_sq_mulVec_eq, hH.eq, hsq]
  simpa using TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle) v

/-- Helper: `ℛ.bellAt Y a = ℛ.bellAt Y a * ℛ.op1 Y 1` for `Y ≠ a`. -/
theorem bellAt_mul_op1_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {Y a : TC.Addr L} (hYa : Y ≠ a) :
    ℛ.bellAt Y a * ℛ.op1 Y 1 = ℛ.bellAt Y a := by
  rw [TC.Regs.bellAt, ℛ.op2_mul_op1_left hYa, Matrix.one_kronecker_one, Matrix.mul_one]

/-- Helper: `regCountProj` commutes with `ℛ.op1 Y 1` when `Y ∉ S`. -/
theorem commute_regCountProj_op1_of_notMem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) {S : Finset (TC.Addr L)} {Y : TC.Addr L} (hY : Y ∉ S)
    (w : TC.Dat k → ℂ) (K : ℕ) (M : CMatrix (TC.Dat k)) :
    Commute (regCountProj ℛ S w K) (ℛ.op1 Y M) :=
  regCountProj_commute_op1 ℛ S hY w K M


end LAppSignedFAux.LA

section PointwiseSigned

set_option maxHeartbeats 2400000 in
/-- **Pointwise-in-`η` version of `LAppSignedLA.signedBellSum_sq_le_of_tails`** (FL13): keeps the
bad-count terms inside the discrete layer-cake sum `∑' j : ℕ` so consumers can maximize only the
bounded part over the outer net and integrate the nonnegative excess terms over `g` by Tonelli. -/
theorem signedBellSum_sq_le_pointwise {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}
    (ℛ : TC.Regs Ω L k) (Y : TC.Addr L)
    (S_pos S_neg : ι → Finset (TC.Addr L)) (I : Finset ι)
    (hdisj : ∀ ω ∈ I, Disjoint (S_pos ω) (S_neg ω))
    (hY : ∀ ω ∈ I, Y ∉ S_pos ω ∧ Y ∉ S_neg ω)
    (ξ : ι → Ω → ℂ)
    (hsupp : ∀ ω ∈ I, regPresProj ℛ (S_pos ω ∪ S_neg ω) *ᵥ ξ ω = ξ ω)
    {r_scale c₁ u₀ : ℝ} (hr : (2 : ℝ) ^ k ≤ r_scale) (hc₁ : 0 < c₁) (hu₀ : 1 ≤ u₀) :
    let n : ℝ := (2 : ℝ) ^ k
    let a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / n)
    ∑ ω ∈ I, ∑ x, ‖((Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) *ᵥ ξ ω) x‖ ^ 2 ≤
      (a * u₀) ^ 2 * (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2) +
        (∑' j : ℕ,
          let u : ℝ := u₀ + j
          let R : ℕ := ⌊c₁ * u * r_scale⌋₊
          let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * r_scale)
          (a * (u + 1)) ^ 2 *
            ((∑ z ∈ sphereNet (TC.Dat k),
              ∑ ω ∈ I,
                ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
                    (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                  (star (ξ ω) ⬝ᵥ
                    ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                      regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re) +
             4 * Real.exp (-(u * n)) * (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2))) := by
  classical
  dsimp only
  set n : ℝ := (2 : ℝ) ^ k
  have hcard_dat : (Fintype.card (TC.Dat k) : ℝ) = n := by rw [TC.card_dat]; simp [n]
  have hn1 : 1 ≤ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hr_pos : 0 < r_scale := lt_of_lt_of_le (by linarith) hr
  set a : ℝ := 144 * Real.sqrt (1 + c₁) * Real.sqrt (r_scale / n)
  have ha_pos : 0 < a := by positivity
  -- Per-`ω` Gaussian measure matching `signedBellSum_sq_le_of_tails` with `B = 1`, `C_B = 1`.
  have hper_ω : ∀ ω ∈ I,
      let k₁ := (S_pos ω).card
      let k₂ := (S_neg ω).card
      let η' := ℛ.op1 Y 1 *ᵥ ξ ω
      ∃ (Iω : Finset Ω)
        (ψ : Ω → ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) ×
            (TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁)) →
          TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁ ×
            TensorPowerProfile (TC.Dat k × TC.Dat k) k₂ → ℂ),
        (∑ x, ‖((Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) *ᵥ ξ ω) x‖ ^ 2 ≤
          ∫ g, ‖gaussDiff g.1 g.2‖ ^ 2 ∂(∑ z ∈ Iω, ∑ α, gaussNu2 k₁ k₂ (ψ z α))) ∧
        ((∑ z ∈ Iω, ∑ α, gaussNu2 k₁ k₂ (ψ z α)).real Set.univ = ∑ x, ‖η' x‖ ^ 2) ∧
        (∀ (w : TC.Dat k → ℂ), star w ⬝ᵥ w = 1 → ∀ K₁ K₂ : ℕ,
          ∑ z ∈ Iω, ∑ α, countWeight2 k₁ k₂ w K₁ K₂ (ψ z α) =
            (star η' ⬝ᵥ
              ((regCountProj ℛ (S_pos ω) w K₁ * regCountProj ℛ (S_neg ω) w K₂) *ᵥ η')).re) := by
    intro ω hω
    set k₁ := (S_pos ω).card
    set k₂ := (S_neg ω).card
    set η' := ℛ.op1 Y 1 *ᵥ ξ ω
    let p₁ : Fin k₁ → TC.Addr L := fun t => ((S_pos ω).equivFin.symm t).val
    let p₂ : Fin k₂ → TC.Addr L := fun t => ((S_neg ω).equivFin.symm t).val
    have hp₁ : Function.Injective p₁ := fun _ _ h => (S_pos ω).equivFin.symm.injective (Subtype.ext h)
    have hp₂ : Function.Injective p₂ := fun _ _ h => (S_neg ω).equivFin.symm.injective (Subtype.ext h)
    have himg₁ : Finset.univ.image p₁ = S_pos ω := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, p₁]
      exact ⟨fun ⟨t, ht⟩ => ht ▸ ((S_pos ω).equivFin.symm t).property,
        fun hx => ⟨(S_pos ω).equivFin ⟨x, hx⟩, by simp⟩⟩
    have himg₂ : Finset.univ.image p₂ = S_neg ω := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, p₂]
      exact ⟨fun ⟨t, ht⟩ => ht ▸ ((S_neg ω).equivFin.symm t).property,
        fun hx => ⟨(S_neg ω).equivFin ⟨x, hx⟩, by simp⟩⟩
    have hYp₁ : ∀ t, Y ≠ p₁ t := fun t h => (hY ω hω).1 (h ▸ ((S_pos ω).equivFin.symm t).property)
    have hYp₂ : ∀ t, Y ≠ p₂ t := fun t h => (hY ω hω).2 (h ▸ ((S_neg ω).equivFin.symm t).property)
    have hind₁₂ : (sitesLens ℛ p₁).Indep (sitesLens ℛ p₂) := by
      have haux : ∀ {m : ℕ} (q : Fin m → TC.Addr L), (∀ t, q t ∉ S_neg ω) →
          (sitesLens ℛ q).Indep (sitesLens ℛ p₂) := by
        intro m; induction m with
        | zero => intro _ _; exact (LAppCountsAAux.indep_unitLens _).symm
        | succ m ih =>
          intro q hq
          have hq0 : (ℛ.lens (q 0)).Indep (sitesLens ℛ p₂) :=
            indep_sitesLens ℛ p₂ fun t h => hq 0 (h ▸ ((S_neg ω).equivFin.symm t).property)
          exact hq0.pair_left (ih (fun t => q t.succ) fun t => hq t.succ)
      exact haux p₁ fun t h => Finset.disjoint_left.mp (hdisj ω hω)
        ((S_pos ω).equivFin.symm t).property h
    let ℓ₁₂ := (sitesLens ℛ p₁).pair (sitesLens ℛ p₂)
    have hℓ₁₂ : ℓ₁₂.Lawful :=
      (sitesLens_lawful ℛ p₁ hp₁).pair (sitesLens_lawful ℛ p₂ hp₂) hind₁₂
    have hY₁₂ : (ℛ.lens Y).Indep ℓ₁₂ :=
      (indep_sitesLens ℛ p₁ hYp₁).pair_right (indep_sitesLens ℛ p₂ hYp₂)
    let ℓ := (ℛ.lens Y).pair ℓ₁₂
    have hℓ : ℓ.Lawful := (ℛ.lawful Y).pair hℓ₁₂ hY₁₂
    let v₀ : TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂ :=
      (fun _ => 0, (QIT.tensorPowerEquiv k₁).symm (fun _ _ => 0), (QIT.tensorPowerEquiv k₂).symm (fun _ _ => 0))
    let Iω := Finset.univ.filter (fun z : Ω => ℓ.get z = some v₀)
    have hψ_ex : ∀ z : Ω,
        ∃ f : ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) ×
            (TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁)) →
          TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁ ×
            TensorPowerProfile (TC.Dat k × TC.Dat k) k₂ → ℂ,
        ∀ O, DoublySitePermInvariant O →
          star (fun x => η' (ℓ.set z x)) ⬝ᵥ (O *ᵥ fun x => η' (ℓ.set z x)) =
            ∑ α, star (f α) ⬝ᵥ (symExtComp2 O *ᵥ f α) :=
      fun z => exists_symExt2_vector (fun x => η' (ℓ.set z x))
    choose ψ hψ using hψ_ex
    refine ⟨Iω, ψ, ?_, ?_, ?_⟩
    · let O_pos : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ :=
        Matrix.of fun (p q : TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) =>
          bellSites k₁ (p.1, p.2.1) (q.1, q.2.1) *
            (1 : Matrix (QIT.TensorPower (TC.Dat k) k₂) (QIT.TensorPower (TC.Dat k) k₂) ℂ) p.2.2 q.2.2
      let O_neg : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ :=
        Matrix.of fun (p q : TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) =>
          bellSites k₂ (p.1, p.2.2) (q.1, q.2.2) *
            (1 : Matrix (QIT.TensorPower (TC.Dat k) k₁) (QIT.TensorPower (TC.Dat k) k₁) ℂ) p.2.1 q.2.1
      let O_Δ := O_pos - O_neg
      have hO_inv : DoublySitePermInvariant O_Δ :=
        LAppSignedFAux.LA.symExtComp_reindex_of_both O_Δ
          (fun σ₁ y w₁ w₂ y' w₁' w₂' => by
            simp only [O_Δ, O_pos, O_neg, Matrix.sub_apply, Matrix.of_apply]
            have hb1 := (sitePermInvariant_bellSites (c := TC.Dat k) k₁).apply σ₁ y w₁ y' w₁'
            have ho1 : (1 : Matrix (QIT.TensorPower (TC.Dat k) k₁) _ ℂ)
                (permEquiv k₁ σ₁ w₁) (permEquiv k₁ σ₁ w₁') =
                (1 : Matrix (QIT.TensorPower (TC.Dat k) k₁) _ ℂ) w₁ w₁' := by
              simp [Matrix.one_apply, (permEquiv (a := TC.Dat k) k₁ σ₁).injective.eq_iff]
            rw [hb1, ho1])
          (fun σ₂ y w₁ w₂ y' w₁' w₂' => by
            simp only [O_Δ, O_pos, O_neg, Matrix.sub_apply, Matrix.of_apply]
            have hb2 := (sitePermInvariant_bellSites (c := TC.Dat k) k₂).apply σ₂ y w₂ y' w₂'
            have ho2 : (1 : Matrix (QIT.TensorPower (TC.Dat k) k₂) _ ℂ)
                (permEquiv k₂ σ₂ w₂) (permEquiv k₂ σ₂ w₂') =
                (1 : Matrix (QIT.TensorPower (TC.Dat k) k₂) _ ℂ) w₂ w₂' := by
              simp [Matrix.one_apply, (permEquiv (a := TC.Dat k) k₂ σ₂).injective.eq_iff]
            rw [hb2, ho2])
      have hO_sq_inv : DoublySitePermInvariant (O_Δᴴ * O_Δ) := by
        let e₁ := ((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm (QIT.TensorPower (TC.Dat k) k₁)
          (QIT.TensorPower (TC.Dat k) k₂))).trans (Equiv.prodAssoc _ _ _).symm
        let e₂ := (Equiv.prodAssoc (TC.Dat k) (QIT.TensorPower (TC.Dat k) k₂)
          (TensorPowerProfile (TC.Dat k × TC.Dat k) k₁)).trans
          (((Equiv.refl (TC.Dat k)).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
        refine ⟨?_, ?_⟩
        · have hm : (O_Δᴴ * O_Δ).reindex e₁ e₁ =
              (O_Δ.reindex e₁ e₁)ᴴ * O_Δ.reindex e₁ e₁ := by
            simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
            exact (Matrix.submatrix_mul_equiv O_Δᴴ O_Δ e₁.symm e₁.symm e₁.symm).symm
          rw [hm]; exact hO_inv.1.conjTranspose.mul hO_inv.1
        · have hm1 : (O_Δᴴ * O_Δ).reindex e₁ e₁ =
              (O_Δ.reindex e₁ e₁)ᴴ * O_Δ.reindex e₁ e₁ := by
            simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
            exact (Matrix.submatrix_mul_equiv O_Δᴴ O_Δ e₁.symm e₁.symm e₁.symm).symm
          rw [hm1, symExtComp_mul_of_left hO_inv.1.conjTranspose, symExtComp_conjTranspose]
          have hm2 : ((symExtComp (O_Δ.reindex e₁ e₁))ᴴ *
              symExtComp (O_Δ.reindex e₁ e₁)).reindex e₂ e₂ =
              ((symExtComp (O_Δ.reindex e₁ e₁)).reindex e₂ e₂)ᴴ *
                (symExtComp (O_Δ.reindex e₁ e₁)).reindex e₂ e₂ := by
            simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
            exact (Matrix.submatrix_mul_equiv _ _ e₂.symm e₂.symm e₂.symm).symm
          rw [hm2]; exact hO_inv.2.conjTranspose.mul hO_inv.2
      have hO_op : ℓ.op O_Δ =
          (Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) * regPresProj ℛ (S_pos ω ∪ S_neg ω) := by
        have hY_law := ℛ.lawful Y
        have h1_law := sitesLens_lawful ℛ p₁ hp₁
        have h2_law := sitesLens_lawful ℛ p₂ hp₂
        have hY1 : (ℛ.lens Y).Indep (sitesLens ℛ p₁) := indep_sitesLens ℛ p₁ hYp₁
        have hY2 : (ℛ.lens Y).Indep (sitesLens ℛ p₂) := indep_sitesLens ℛ p₂ hYp₂
        have hp_eq : ℓ.op O_pos = Ssum ℛ Y (S_pos ω) * regPresProj ℛ (S_pos ω ∪ S_neg ω) := by
          ext x y
          have hpair_comm : ℓ.op O_pos x y =
              (((ℛ.lens Y).pair (sitesLens ℛ p₁)).op (bellSites k₁) * (sitesLens ℛ p₂).op 1) x y := by
            rw [← TC.Lens.op_pair_kronecker (hY_law.pair h1_law hY1) h2_law (hY2.pair_left hind₁₂)]
            simp only [TC.Lens.op_apply, ℓ, ℓ₁₂, O_pos, Matrix.of_apply, Matrix.kroneckerMap_apply]
            have hlk : (((ℛ.lens Y).pair (sitesLens ℛ p₁)).pair (sitesLens ℛ p₂)).link x y =
                (ℓ.link x y).map fun pq => (((pq.1.1, pq.1.2.1), pq.1.2.2), ((pq.2.1, pq.2.2.1), pq.2.2.2)) := by
              simp only [TC.Lens.link, TC.Lens.pair, ℓ, ℓ₁₂]
              cases hy1 : (ℛ.lens Y).get x <;> cases h11 : (sitesLens ℛ p₁).get x <;>
                cases h21 : (sitesLens ℛ p₂).get x <;>
                cases hy2 : (ℛ.lens Y).get y <;> cases h12 : (sitesLens ℛ p₁).get y <;>
                cases h22 : (sitesLens ℛ p₂).get y <;> try simp
              rename_i y1 s1 t1 y2 s2 t2
              have hset_eq : (ℛ.lens Y).set ((sitesLens ℛ p₁).set ((sitesLens ℛ p₂).set x t2) s2) y2 =
                  (sitesLens ℛ p₂).set ((ℛ.lens Y).set ((sitesLens ℛ p₁).set x s2) y2) t2 := by
                rw [hind₁₂.set_comm, hY2.set_comm]
              simp only [hY2.get_left_set_right, hind₁₂.get_left_set_right, hy1, h11,
                Option.isSome_some, and_self, ↓reduceIte, hset_eq]
            rw [hlk]; cases ℓ.link x y <;> simp
          rw [hpair_comm]
          change (((ℛ.lens Y).pair (sitesLens ℛ p₁)).op (bellSites k₁) * (sitesLens ℛ p₂).op 1) x y = _
          rw [show ((ℛ.lens Y).pair (sitesLens ℛ p₁)) = centerSitesLens ℛ Y p₁ from rfl,
            LAppSignedFAux.LA.centerSitesLens_op_bellSites ℛ p₁ hp₁ hYp₁,
            LAppSignedFAux.LA.sitesLens_op_one ℛ p₂ hp₂, himg₁, himg₂, Matrix.mul_assoc,
            show regPresProj ℛ (S_pos ω) * regPresProj ℛ (S_neg ω) =
              regPresProj ℛ (S_pos ω ∪ S_neg ω) by
                unfold regPresProj; exact (Finset.noncommProd_union_of_disjoint (hdisj ω hω) _ _).symm]
        have hn_eq : ℓ.op O_neg = Ssum ℛ Y (S_neg ω) * regPresProj ℛ (S_pos ω ∪ S_neg ω) := by
          ext x y
          have hpair_comm : ℓ.op O_neg x y =
              (((ℛ.lens Y).pair (sitesLens ℛ p₂)).op (bellSites k₂) * (sitesLens ℛ p₁).op 1) x y := by
            rw [← TC.Lens.op_pair_kronecker (hY_law.pair h2_law hY2) h1_law (hY1.pair_left hind₁₂.symm)]
            simp only [TC.Lens.op_apply, ℓ, ℓ₁₂, O_neg, Matrix.of_apply, Matrix.kroneckerMap_apply]
            have hlk : (((ℛ.lens Y).pair (sitesLens ℛ p₂)).pair (sitesLens ℛ p₁)).link x y =
                (ℓ.link x y).map fun pq => (((pq.1.1, pq.1.2.2), pq.1.2.1), ((pq.2.1, pq.2.2.2), pq.2.2.1)) := by
              simp only [TC.Lens.link, TC.Lens.pair, ℓ, ℓ₁₂]
              cases hy1 : (ℛ.lens Y).get x <;> cases h11 : (sitesLens ℛ p₁).get x <;>
                cases h21 : (sitesLens ℛ p₂).get x <;>
                cases hy2 : (ℛ.lens Y).get y <;> cases h12 : (sitesLens ℛ p₁).get y <;>
                cases h22 : (sitesLens ℛ p₂).get y <;> try simp
              rename_i y1 s1 t1 y2 s2 t2
              have hset_eq : (ℛ.lens Y).set ((sitesLens ℛ p₂).set ((sitesLens ℛ p₁).set x s2) t2) y2 =
                  (ℛ.lens Y).set ((sitesLens ℛ p₁).set ((sitesLens ℛ p₂).set x t2) s2) y2 := by
                rw [hind₁₂.set_comm]
              simp only [hY1.get_left_set_right, hind₁₂.get_right_set_left, hy1, h21,
                Option.isSome_some, and_self, ↓reduceIte, hset_eq]
            rw [hlk]; cases ℓ.link x y <;> simp
          rw [hpair_comm]
          change (((ℛ.lens Y).pair (sitesLens ℛ p₂)).op (bellSites k₂) * (sitesLens ℛ p₁).op 1) x y = _
          rw [show ((ℛ.lens Y).pair (sitesLens ℛ p₂)) = centerSitesLens ℛ Y p₂ from rfl,
            LAppSignedFAux.LA.centerSitesLens_op_bellSites ℛ p₂ hp₂ hYp₂,
            LAppSignedFAux.LA.sitesLens_op_one ℛ p₁ hp₁, himg₁, himg₂, Matrix.mul_assoc,
            show regPresProj ℛ (S_neg ω) * regPresProj ℛ (S_pos ω) =
              regPresProj ℛ (S_pos ω ∪ S_neg ω) by
                unfold regPresProj; rw [Finset.union_comm]
                exact (Finset.noncommProd_union_of_disjoint (hdisj ω hω).symm _ _).symm]
        rw [TC.Lens.op_sub, hp_eq, hn_eq, sub_mul]
      have hη'_pres : regPresProj ℛ (S_pos ω ∪ S_neg ω) *ᵥ η' = η' := by
        dsimp only [η']
        have hcommY := regPresProj_commute_op1 ℛ (S_pos ω ∪ S_neg ω)
          (by simp [Finset.mem_union]; exact ⟨(hY ω hω).1, (hY ω hω).2⟩) 1
        rw [Matrix.mulVec_mulVec, hcommY.eq, ← Matrix.mulVec_mulVec, hsupp ω hω]
      have hΔ_eq : (Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) *ᵥ ξ ω = ℓ.op O_Δ *ᵥ η' := by
        rw [hO_op, ← Matrix.mulVec_mulVec, hη'_pres]; dsimp only [η']
        rw [Matrix.mulVec_mulVec, Matrix.sub_mul]
        congr 1; unfold Ssum; rw [Matrix.sum_mul, Matrix.sum_mul]; congr 1
        · exact (Finset.sum_congr rfl fun a ha =>
            LAppSignedFAux.LA.bellAt_mul_op1_one ℛ (fun h => (hY ω hω).1 (by subst h; exact ha))).symm
        · exact (Finset.sum_congr rfl fun a ha =>
            LAppSignedFAux.LA.bellAt_mul_op1_one ℛ (fun h => (hY ω hω).2 (by subst h; exact ha))).symm
      rw [hΔ_eq, LAppSignedFAux.LA.normSq_mulVec_eq', TC.Lens.op_conjTranspose hℓ,
        ← TC.Lens.op_mul hℓ, ← LAppSignedFAux.LA.sum_lensSlice_quad hℓ v₀ (O_Δᴴ * O_Δ) η',
        Complex.re_sum]
      have hstep : ∑ z ∈ Iω, (star (fun x => η' (ℓ.set z x)) ⬝ᵥ
            ((O_Δᴴ * O_Δ) *ᵥ fun x => η' (ℓ.set z x))).re ≤
          ∑ z ∈ Iω, ∑ α, ∫ g, ‖gaussDiff g.1 g.2‖ ^ 2 ∂gaussNu2 k₁ k₂ (ψ z α) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hψ z (O_Δᴴ * O_Δ) hO_sq_inv,
          LAppSignedFAux.LA.symExtComp2_mul_of_both O_Δᴴ O_Δ
            ⟨hO_inv.1.conjTranspose, fun σ => by
              rw [show Matrix.reindex _ _ O_Δᴴ = (Matrix.reindex _ _ O_Δ)ᴴ by ext; rfl,
                symExtComp_conjTranspose]
              ext a b
              simpa only [Matrix.submatrix_apply, Matrix.conjTranspose_apply] using
                congrArg (fun M => star (M b a)) (hO_inv.2 σ)⟩,
          LAppSignedFAux.LA.symExtComp2_conjTranspose, LAppSignedFAux.LA.symExtComp2_bellDiff,
          Complex.re_sum]
        refine Finset.sum_le_sum fun α _ => ?_
        rw [← LAppSignedFAux.LA.normSq_mulVec_eq']
        refine (norm_gaussT2_mulVec_sq_le (gaussT2Integrable_gaussDiff k₁ k₂)
          (gaussT2Integrable_gaussDiff_sq k₁ k₂) (ψ z α)).trans ?_
        rw [integral_gaussNu2_eq_inner k₁ k₂ (ψ z α) (gaussTs2Integrable_norm_gaussDiff_sq k₁ k₂)]
        have hle : gaussT2 k₁ k₂ (fun g₁ g₂ => (gaussDiff g₁ g₂)ᴴ * gaussDiff g₁ g₂) ≤
            (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ
              gaussTs2 k₁ k₂ (fun g₁ g₂ => ((‖gaussDiff g₁ g₂‖ ^ 2 : ℝ) : ℂ)) := by
          rw [← gaussT2_smul_const, Matrix.le_iff,
            ← LAppSignedFAux.LA.gaussT2_sub
              (LAppSignedFAux.LA.gaussT2Integrable_smul_const
                (gaussTs2Integrable_norm_gaussDiff_sq k₁ k₂) 1)
              (gaussT2Integrable_gaussDiff_sq k₁ k₂)]
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
            (LAppSignedFAux.LA.gaussT2_isHermitian fun g₁ g₂ =>
              (show (((‖gaussDiff g₁ g₂‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ)).IsHermitian by
                ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
                  smul_eq_mul, mul_ite, mul_one, mul_zero]; split_ifs <;> simp_all).sub
                (Matrix.isHermitian_conjTranspose_mul_self _))
            fun ζ => ?_
          rw [LAppSignedFAux.LA.gaussT2_inner
            (LAppSignedFAux.LA.gaussT2Integrable_sub
              (LAppSignedFAux.LA.gaussT2Integrable_smul_const
                (gaussTs2Integrable_norm_gaussDiff_sq k₁ k₂) 1)
              (gaussT2Integrable_gaussDiff_sq k₁ k₂))]
          refine LAppSignedFAux.LA.integral_nonneg_complex' fun g => ?_
          have hpt := (neg_smul_one_le_of_norm_le (Matrix.isHermitian_conjTranspose_mul_self (gaussDiff g.1 g.2)) (by
            rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq])).2
          rw [show ((‖gaussDiff g.1 g.2‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) -
              (gaussDiff g.1 g.2)ᴴ * gaussDiff g.1 g.2 =
              (‖gaussDiff g.1 g.2‖ ^ 2) • (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) -
                (gaussDiff g.1 g.2)ᴴ * gaussDiff g.1 g.2 by ext i j; simp]
          exact (Matrix.le_iff.mp hpt).dotProduct_mulVec_nonneg _
        have hre := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (ψ z α))).1
        rwa [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at hre
      refine hstep.trans_eq ?_
      have hint_nu : ∀ z ∈ Iω, ∀ α,
          Integrable (fun g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
            ‖gaussDiff g.1 g.2‖ ^ 2) (gaussNu2 k₁ k₂ (ψ z α)) := fun z _ α => by
        have hmeas : Measurable fun g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
            ENNReal.ofReal (∑ y, ‖(gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ψ z α) y‖ ^ 2) := by
          refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun y _ => ?_)
          have hcont : Continuous fun g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
              (gaussBra2 k₁ k₂ g.1 g.2 *ᵥ ψ z α) y := by
            simp only [Matrix.mulVec, dotProduct, gaussBra2, Matrix.of_apply]
            refine continuous_finsetSum _ fun i _ => ?_
            by_cases hy : y = i.1
            · simp only [hy, ↓reduceIte]
              exact (((Complex.continuous_conj.comp (continuous_gaussQ k₁ i.2.1)).comp continuous_fst).mul
                ((Complex.continuous_conj.comp (continuous_gaussQ k₂ i.2.2)).comp continuous_snd)).mul
                continuous_const
            · simp only [hy, ↓reduceIte]
              exact continuous_const
          exact hcont.measurable.norm.pow_const 2
        rw [gaussNu2, integrable_withDensity_iff_integrable_smul' hmeas
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        have hi := LAppSignedFAux.LA.integrable_gaussT2_integrand
          (LAppSignedFAux.LA.gaussT2Integrable_smul_const
            (gaussTs2Integrable_norm_gaussDiff_sq (c := TC.Dat k) k₁ k₂)
            (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ)) (ψ z α) (ψ z α)
        refine (LAppSignedFAux.LA.integrable_complex_re' hi).congr (ae_of_all _ fun g => ?_)
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.re_ofReal_mul,
          LAppSignedFAux.LA.re_star_dotProduct_self', mul_comm]
      rw [integral_finsetSum_measure (fun z hz => integrable_finsetSum_measure.mpr fun α _ => hint_nu z hz α)]
      exact Finset.sum_congr rfl fun z hz => (integral_finsetSum_measure (fun α _ => hint_nu z hz α)).symm
    · rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
        ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      simp_rw [Measure.coe_finsetSum, Finset.sum_apply,
        ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      change ∑ z ∈ Iω, ∑ α, (gaussNu2 k₁ k₂ (ψ z α)).real Set.univ = ∑ x, ‖η' x‖ ^ 2
      simp_rw [gaussNu2_real_univ]
      have h1_inv : DoublySitePermInvariant
          (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ) := by
        let e₁ : (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) ≃
            ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) × QIT.TensorPower (TC.Dat k) k₁) :=
          ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
        let e₂ : ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁) ≃
            ((TC.Dat k × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁) × QIT.TensorPower (TC.Dat k) k₂) :=
          (Equiv.prodAssoc _ _ _).trans
            (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
        have hre₁ : (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ).reindex e₁ e₁ = 1 := by
          ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
        have hre₂ : (1 : Matrix ((TC.Dat k × QIT.TensorPower (TC.Dat k) k₂) × TensorPowerProfile (TC.Dat k × TC.Dat k) k₁) _ ℂ).reindex e₂ e₂ = 1 := by
          ext a b; simp [Matrix.reindex_apply, Matrix.one_apply]
        exact ⟨by show SitePermInvariant ((1 : Matrix _ _ ℂ).reindex e₁ e₁)
                  rw [hre₁]; exact SitePermInvariant.one,
               by show SitePermInvariant ((symExtComp ((1 : Matrix _ _ ℂ).reindex e₁ e₁)).reindex e₂ e₂)
                  rw [hre₁, symExtComp_one, hre₂]; exact SitePermInvariant.one⟩
      have h1_sym : symExtComp2
          (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ) = 1 := by
        unfold symExtComp2; simp [symExtComp_one]
      have hc : ((∑ z ∈ Iω, ∑ α, ∑ i, ‖ψ z α i‖ ^ 2 : ℝ) : ℂ) = star η' ⬝ᵥ (ℓ.op 1 *ᵥ η') := by
        rw [← LAppSignedFAux.LA.sum_lensSlice_quad hℓ v₀ 1 η', Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hψ z 1 h1_inv, h1_sym, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Matrix.one_mulVec, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Complex.ofReal_pow, ← Complex.conj_mul', Pi.star_apply, LAppSignedFAux.LA.star_eq_conj']
      have hre := congrArg Complex.re hc; rw [Complex.ofReal_re] at hre; rw [hre]
      have hℓ1 : ℓ.op 1 = ℛ.op1 Y 1 * regPresProj ℛ (S_pos ω ∪ S_neg ω) := by
        rw [show (1 : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ) =
            1 ⊗ₖ (1 ⊗ₖ 1) by rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one],
          TC.Lens.op_pair_kronecker (ℛ.lawful Y) hℓ₁₂ hY₁₂,
          TC.Lens.op_pair_kronecker (sitesLens_lawful ℛ p₁ hp₁) (sitesLens_lawful ℛ p₂ hp₂) hind₁₂,
          LAppSignedFAux.LA.sitesLens_op_one ℛ p₁ hp₁, LAppSignedFAux.LA.sitesLens_op_one ℛ p₂ hp₂,
          himg₁, himg₂]; unfold regPresProj; congr 1
        exact (Finset.noncommProd_union_of_disjoint (hdisj ω hω)
          (f := fun a => ℛ.op1 a 1)
          (comm := fun a _ b _ hne => ℛ.op1_commute hne 1 1)).symm
      have hfix : ℓ.op 1 *ᵥ η' = η' := by
        rw [hℓ1, ← Matrix.mulVec_mulVec]
        have hY_not : Y ∉ S_pos ω ∪ S_neg ω := by
          simp [Finset.mem_union, (hY ω hω).1, (hY ω hω).2]
        have hcommY := regPresProj_commute_op1 ℛ (S_pos ω ∪ S_neg ω) hY_not 1
        dsimp only [η']
        rw [Matrix.mulVec_mulVec (ξ ω), hcommY.eq, ← Matrix.mulVec_mulVec,
          hsupp ω hω, Matrix.mulVec_mulVec (ξ ω), ← ℛ.op1_mul, Matrix.mul_one]
      rw [hfix, LAppSignedFAux.LA.re_star_dotProduct_self']
    · intro w hw K₁ K₂
      let O_K : Matrix (TC.Dat k × QIT.TensorPower (TC.Dat k) k₁ × QIT.TensorPower (TC.Dat k) k₂) _ ℂ :=
        (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ (siteCountProj k₁ w K₁ ⊗ₖ siteCountProj k₂ w K₂)
      have hO_K_inv : DoublySitePermInvariant O_K :=
        LAppSignedFAux.LA.symExtComp_reindex_of_both O_K
          (fun σ₁ y w₁ w₂ y' w₁' w₂' => by
            have hs := (sitePermInvariant_kronecker_siteCountProj (Z := TC.Dat k) k₁ w K₁).apply
              σ₁ y w₁ y' w₁'
            simp only [O_K, Matrix.kroneckerMap_apply, Matrix.one_apply] at hs ⊢
            by_cases hy : y = y'
            · simp only [hy, ite_true, one_mul] at hs ⊢; rw [hs]
            · simp [hy])
          (fun σ₂ y w₁ w₂ y' w₁' w₂' => by
            have hs := (sitePermInvariant_kronecker_siteCountProj (Z := TC.Dat k) k₂ w K₂).apply
              σ₂ y w₂ y' w₂'
            simp only [O_K, Matrix.kroneckerMap_apply, Matrix.one_apply] at hs ⊢
            by_cases hy : y = y'
            · simp only [hy, ite_true, one_mul] at hs ⊢; rw [hs]
            · simp [hy])
      have hc : ((∑ z ∈ Iω, ∑ α, countWeight2 k₁ k₂ w K₁ K₂ (ψ z α) : ℝ) : ℂ) =
          star η' ⬝ᵥ (ℓ.op O_K *ᵥ η') := by
        rw [← LAppSignedFAux.LA.sum_lensSlice_quad hℓ v₀ O_K η', Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hψ z O_K hO_K_inv, LAppSignedFAux.LA.symExtComp2_siteCountProj2, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun α _ => countWeight2_eq_inner k₁ k₂ hw K₁ K₂ (ψ z α)
      have hre := congrArg Complex.re hc; rw [Complex.ofReal_re] at hre; rw [hre]
      have hO_K_op : ℓ.op O_K =
          ℛ.op1 Y 1 * (regCountProj ℛ (S_pos ω) w K₁ * regCountProj ℛ (S_neg ω) w K₂) := by
        dsimp only [O_K, ℓ, ℓ₁₂]
        rw [TC.Lens.op_pair_kronecker (ℛ.lawful Y) hℓ₁₂ hY₁₂,
          TC.Lens.op_pair_kronecker (sitesLens_lawful ℛ p₁ hp₁) (sitesLens_lawful ℛ p₂ hp₂) hind₁₂,
          LAppSignedFAux.LA.sitesLens_op_siteCountProj ℛ hw p₁ hp₁ K₁,
          LAppSignedFAux.LA.sitesLens_op_siteCountProj ℛ hw p₂ hp₂ K₂, himg₁, himg₂]; rfl
      rw [hO_K_op, ← Matrix.mulVec_mulVec]
      have hcommY : ℛ.op1 Y 1 *ᵥ
          ((regCountProj ℛ (S_pos ω) w K₁ * regCountProj ℛ (S_neg ω) w K₂) *ᵥ η') =
          (regCountProj ℛ (S_pos ω) w K₁ * regCountProj ℛ (S_neg ω) w K₂) *ᵥ η' := by
        have hc1 := LAppSignedFAux.LA.commute_regCountProj_op1_of_notMem ℛ (hY ω hω).1 w K₁ 1
        have hc2 := LAppSignedFAux.LA.commute_regCountProj_op1_of_notMem ℛ (hY ω hω).2 w K₂ 1
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hc1.eq, Matrix.mul_assoc, ← hc2.eq,
          ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        dsimp only [η']; rw [Matrix.mulVec_mulVec (ξ ω), ← ℛ.op1_mul, Matrix.mul_one]
      rw [hcommY]
  choose Iω ψ hψ_sq hψ_mass hψ_cw using hper_ω
  -- Bound each `ω`'s integral via the discrete layer-cake sum `j : ℕ`.
  let μω (ω : ι) (hω : ω ∈ I) :
      Measure ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) :=
    ∑ z ∈ Iω ω hω, ∑ α, gaussNu2 (S_pos ω).card (S_neg ω).card (ψ ω hω z α)
  let badTerm (j : ℕ) : ℝ :=
    let u : ℝ := u₀ + j
    let R : ℕ := ⌊c₁ * u * r_scale⌋₊
    let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * r_scale)
    (a * (u + 1)) ^ 2 *
      ((∑ z ∈ sphereNet (TC.Dat k), ∑ ω ∈ I,
        ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
            (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
          (star (ξ ω) ⬝ᵥ ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
            regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re) +
       4 * Real.exp (-(u * n)) * (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2))
  have hS_meas : ∀ j : ℕ, MeasurableSet {g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) |
      a * (u₀ + (j : ℝ)) < ‖gaussDiff g.1 g.2‖} :=
    fun _ => measurableSet_lt measurable_const continuous_gaussDiff_norm.measurable
  have htail_ω : ∀ (ω : ι) (hω : ω ∈ I) (j : ℕ),
      let u : ℝ := u₀ + j
      let R : ℕ := ⌊c₁ * u * r_scale⌋₊
      let δ : ℝ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * r_scale)
      (μω ω hω).real {g | a * u < ‖gaussDiff g.1 g.2‖} ≤
        (∑ z ∈ sphereNet (TC.Dat k),
          ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
              (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
            (star (ξ ω) ⬝ᵥ ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
              regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re) +
        4 * Real.exp (-(u * n)) * ∑ x, ‖ξ ω x‖ ^ 2 := by
    intro ω hω j
    dsimp only
    set u := u₀ + (j : ℝ)
    have hu1 : 1 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) j]
    set R := ⌊c₁ * u * r_scale⌋₊
    set δ := 24 * Real.sqrt (1 + c₁) * u * Real.sqrt (n * r_scale)
    set k₁ := (S_pos ω).card; set k₂ := (S_neg ω).card
    set η' := ℛ.op1 Y 1 *ᵥ ξ ω
    set S := {g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) | a * u < ‖gaussDiff g.1 g.2‖}
    have hS : MeasurableSet S := hS_meas j
    have hmeas_sum : (μω ω hω).real S = ∑ z ∈ Iω ω hω, ∑ α, (gaussNu2 k₁ k₂ (ψ ω hω z α)).real S := by
      dsimp only [μω]
      rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
        ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Measure.coe_finsetSum, Finset.sum_apply, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]; rfl
    have hFint : GaussTs2Integrable k₁ k₂
        (fun g₁ g₂ : TC.Dat k × TC.Dat k → ℂ => ((S.indicator (fun _ => (1 : ℝ)) (g₁, g₂) : ℝ) : ℂ)) :=
      gaussTs2Integrable_of_norm_le k₁ k₂
        (Complex.continuous_ofReal.measurable.comp (measurable_const.indicator hS)).aestronglyMeasurable
        (M := 1) fun g₁ g₂ => by
          rw [Complex.norm_real]; by_cases hg : (g₁, g₂) ∈ S <;> simp [hg]
    have hle_op := gaussTs2_indicator_norm_diff_le (c := TC.Dat k) k₁ k₂ (r_scale := r_scale)
      (by rw [hcard_dat]; exact hr) hc₁.le hu1
    dsimp only at hle_op; rw [hcard_dat] at hle_op
    have heq_f : (fun g₁ g₂ : TC.Dat k × TC.Dat k → ℂ =>
        ((S.indicator (fun _ => (1 : ℝ)) (g₁, g₂) : ℝ) : ℂ)) =
        fun g₁ g₂ => if a * u < ‖gaussDiff g₁ g₂‖ then (1 : ℂ) else 0 := by
      funext g₁ g₂; by_cases hg : a * u < ‖gaussDiff g₁ g₂‖ <;> simp [S, Set.indicator, hg]
    rw [← heq_f] at hle_op; rw [hmeas_sum]
    have hbound_pt : ∀ z ∈ Iω ω hω, ∀ α,
        (gaussNu2 k₁ k₂ (ψ ω hω z α)).real S ≤
          (∑ z' ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
              countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α)) +
          4 * Real.exp (-(u * n)) * (gaussNu2 k₁ k₂ (ψ ω hω z α)).real Set.univ := by
      intro z _ α
      have hre := (Complex.nonneg_iff.mp (((Matrix.PosSemidef.one (n := TC.Dat k)).kronecker
        (Matrix.le_iff.mp hle_op)).dotProduct_mulVec_nonneg (ψ ω hω z α))).1
      have hkron_add : ∀ {α β : Type} (A : Matrix α α ℂ) (B C : Matrix β β ℂ),
          A ⊗ₖ (B + C) = A ⊗ₖ B + A ⊗ₖ C := fun A B C => by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kroneckerMap_apply, mul_add]
      have hkron_sum : ∀ {α β γ : Type} (s : Finset γ) (A : Matrix α α ℂ) (B : γ → Matrix β β ℂ),
          A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ₖ B i) := fun s A B => by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
      have hkr_sub : ∀ (B C : Matrix (TensorPowerProfile (TC.Dat k × TC.Dat k) k₁ ×
            TensorPowerProfile (TC.Dat k × TC.Dat k) k₂)
            (TensorPowerProfile (TC.Dat k × TC.Dat k) k₁ ×
            TensorPowerProfile (TC.Dat k × TC.Dat k) k₂) ℂ),
          (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ (B - C) =
            (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ B -
            (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ) ⊗ₖ C := fun B C => by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
      rw [hkr_sub, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at hre
      rw [← integral_indicator_one hS,
        show S.indicator (1 : ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) → ℝ) =
          S.indicator (fun _ => (1 : ℝ)) from rfl,
        integral_gaussNu2_eq_inner k₁ k₂ (ψ ω hω z α) hFint]
      refine hre.trans (le_of_eq ?_)
      rw [hkron_add, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, Complex.re_ofReal_mul, Matrix.one_mulVec,
        LAppSignedFAux.LA.re_star_dotProduct_self',
        gaussNu2_real_univ k₁ k₂ (ψ ω hω z α)]
      congr 1
      simp only [hkron_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun z' hz' => Finset.sum_congr rfl fun p _ => ?_
      have hw' := LAppCountsAAux.star_star_dotProduct_star_eq_one
        (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz'))
      exact (congrArg Complex.re (countWeight2_eq_inner k₁ k₂ hw' p.1 p.2 (ψ ω hω z α))).symm
    have hη'_le : ∑ x, ‖η' x‖ ^ 2 ≤ ∑ x, ‖ξ ω x‖ ^ 2 := by
      have hn : ‖ℛ.op1 Y (1 : CMatrix (TC.Dat k))‖ ≤ 1 :=
        (LAppBellWordsAux.norm_op1_le ℛ Y (1 : CMatrix (TC.Dat k))).trans (TC.norm_one_le (n := TC.Dat k))
      calc ∑ x, ‖(ℛ.op1 Y 1 *ᵥ ξ ω) x‖ ^ 2
          ≤ ‖ℛ.op1 Y (1 : CMatrix (TC.Dat k))‖ ^ 2 * ∑ x, ‖ξ ω x‖ ^ 2 :=
            TC.sum_norm_sq_mulVec_le _ _
        _ ≤ 1 ^ 2 * ∑ x, ‖ξ ω x‖ ^ 2 := by gcongr
        _ = ∑ x, ‖ξ ω x‖ ^ 2 := by ring
    have hcw_eq : ∀ z' ∈ sphereNet (TC.Dat k), ∀ p : ℕ × ℕ,
        (star η' ⬝ᵥ ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1 *
          regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2) *ᵥ η')).re ≤
        (star (ξ ω) ⬝ᵥ ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1 *
          regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2) *ᵥ ξ ω)).re := by
      intro z' hz' p
      have hw' := LAppCountsAAux.star_star_dotProduct_star_eq_one
        (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz'))
      set P := regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1 *
        regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2
      have hc := regCountProj_commute_of_disjoint ℛ (hdisj ω hω) (star (WithLp.ofLp z')) p.1 p.2
      have h1_p : (regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1).IsHermitian ∧
          regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1 *
            regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1 =
          regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1 :=
        ⟨regCountProj_isHermitian ℛ (S_pos ω) _ p.1,
          by rw [regCountProj_mul_regCountProj ℛ (S_pos ω) hw', if_pos rfl]⟩
      have h2_p : (regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2).IsHermitian ∧
          regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2 *
            regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2 =
          regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2 :=
        ⟨regCountProj_isHermitian ℛ (S_neg ω) _ p.2,
          by rw [regCountProj_mul_regCountProj ℛ (S_neg ω) hw', if_pos rfl]⟩
      have hP_herm : Pᴴ = P := by
        dsimp only [P]; rw [Matrix.conjTranspose_mul, h1_p.1.eq, h2_p.1.eq, hc.symm.eq]
      have hP_sq : P * P = P := by
        dsimp only [P]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (regCountProj ℛ (S_neg ω) _ _), hc.symm.eq,
          Matrix.mul_assoc, h2_p.2, ← Matrix.mul_assoc, h1_p.2]
      have hc1 := LAppSignedFAux.LA.commute_regCountProj_op1_of_notMem ℛ (hY ω hω).1 (star (WithLp.ofLp z')) p.1 1
      have hc2 := LAppSignedFAux.LA.commute_regCountProj_op1_of_notMem ℛ (hY ω hω).2 (star (WithLp.ofLp z')) p.2 1
      have hcomm : Commute P (ℛ.op1 Y 1) := hc1.mul_left hc2
      have hY_herm : (ℛ.op1 Y (1 : CMatrix (TC.Dat k)))ᴴ = ℛ.op1 Y 1 := by
        rw [ℛ.op1_conjTranspose, Matrix.conjTranspose_one]
      have hY_sq : ℛ.op1 Y (1 : CMatrix (TC.Dat k)) * ℛ.op1 Y 1 = ℛ.op1 Y 1 := by
        rw [← ℛ.op1_mul, Matrix.mul_one]
      have h1 : (star η' ⬝ᵥ (P *ᵥ η')).re = ∑ x, ‖(ℛ.op1 Y 1 *ᵥ (P *ᵥ ξ ω)) x‖ ^ 2 := by
        have hmat : ℛ.op1 Y 1 * (P * ℛ.op1 Y 1) = (ℛ.op1 Y 1 * P)ᴴ * (ℛ.op1 Y 1 * P) := by
          calc ℛ.op1 Y 1 * (P * ℛ.op1 Y 1)
              = ℛ.op1 Y 1 * (ℛ.op1 Y 1 * P) := by rw [hcomm.eq]
            _ = (ℛ.op1 Y 1 * ℛ.op1 Y 1) * P := by rw [Matrix.mul_assoc]
            _ = ℛ.op1 Y 1 * P := by rw [hY_sq]
            _ = P * ℛ.op1 Y 1 := hcomm.symm.eq
            _ = (P * P) * ℛ.op1 Y 1 := by rw [hP_sq]
            _ = P * (P * ℛ.op1 Y 1) := by rw [Matrix.mul_assoc]
            _ = P * (ℛ.op1 Y 1 * P) := by rw [hcomm.eq]
            _ = P * ((ℛ.op1 Y 1 * ℛ.op1 Y 1) * P) := by rw [hY_sq]
            _ = (P * ℛ.op1 Y 1) * (ℛ.op1 Y 1 * P) := by simp only [Matrix.mul_assoc]
            _ = (ℛ.op1 Y 1 * P)ᴴ * (ℛ.op1 Y 1 * P) := by rw [Matrix.conjTranspose_mul, hY_herm, hP_herm]
        have hquad : ∀ (M : CMatrix Ω) (v : Ω → ℂ),
            star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := fun M v => by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
        rw [show ℛ.op1 Y 1 *ᵥ (P *ᵥ ξ ω) = (ℛ.op1 Y 1 * P) *ᵥ ξ ω from
              Matrix.mulVec_mulVec _ _ _,
          ← LAppSignedFAux.LA.re_star_dotProduct_self', hquad, ← hmat]
        congr 1; dsimp only [η']
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hY_herm,
          Matrix.mulVec_mulVec (ξ ω) P, Matrix.mulVec_mulVec (ξ ω) (ℛ.op1 Y 1)]
      have h2 : (star (ξ ω) ⬝ᵥ (P *ᵥ ξ ω)).re = ∑ x, ‖(P *ᵥ ξ ω) x‖ ^ 2 := by
        rw [← LAppSignedFAux.LA.re_star_dotProduct_self',
          show star (P *ᵥ ξ ω) ⬝ᵥ (P *ᵥ ξ ω) = star (ξ ω) ⬝ᵥ ((Pᴴ * P) *ᵥ ξ ω) by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec],
          hP_herm, hP_sq]
      rw [h1, h2]
      have hn : ‖ℛ.op1 Y (1 : CMatrix (TC.Dat k))‖ ≤ 1 :=
        (LAppBellWordsAux.norm_op1_le ℛ Y (1 : CMatrix (TC.Dat k))).trans (TC.norm_one_le (n := TC.Dat k))
      calc ∑ x, ‖(ℛ.op1 Y 1 *ᵥ (P *ᵥ ξ ω)) x‖ ^ 2
          ≤ ‖ℛ.op1 Y (1 : CMatrix (TC.Dat k))‖ ^ 2 * ∑ x, ‖(P *ᵥ ξ ω) x‖ ^ 2 :=
            TC.sum_norm_sq_mulVec_le _ _
        _ ≤ 1 ^ 2 * ∑ x, ‖(P *ᵥ ξ ω) x‖ ^ 2 := by gcongr
        _ = _ := by ring
    calc ∑ z ∈ Iω ω hω, ∑ α, (gaussNu2 k₁ k₂ (ψ ω hω z α)).real S
        ≤ ∑ z ∈ Iω ω hω, ∑ α,
            ((∑ z' ∈ sphereNet (TC.Dat k),
              ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                  (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α)) +
            4 * Real.exp (-(u * n)) * (gaussNu2 k₁ k₂ (ψ ω hω z α)).real Set.univ) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun α _ => hbound_pt z hz α
      _ = (∑ z' ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
              ∑ z ∈ Iω ω hω, ∑ α,
                countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α)) +
          4 * Real.exp (-(u * n)) * (μω ω hω).real Set.univ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
          · calc ∑ z ∈ Iω ω hω, ∑ α, ∑ z' ∈ sphereNet (TC.Dat k),
                    ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                        (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                      countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α)
                = ∑ z ∈ Iω ω hω, ∑ z' ∈ sphereNet (TC.Dat k), ∑ α,
                    ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                        (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                      countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ z' ∈ sphereNet (TC.Dat k), ∑ z ∈ Iω ω hω, ∑ α,
                    ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                        (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                      countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α) :=
                  Finset.sum_comm
              _ = ∑ z' ∈ sphereNet (TC.Dat k), ∑ z ∈ Iω ω hω,
                    ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                        (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
                      ∑ α, countWeight2 k₁ k₂ (star (WithLp.ofLp z')) p.1 p.2 (ψ ω hω z α) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · dsimp only [μω]
            rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
              ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
            simp_rw [Measure.coe_finsetSum, Finset.sum_apply,
              ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]; rfl
      _ = (∑ z' ∈ sphereNet (TC.Dat k),
            ∑ p ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter
                (fun p => R < p.1 + p.2 ∨ δ < |(p.1 : ℝ) - (p.2 : ℝ)|),
              (star η' ⬝ᵥ ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z')) p.1 *
                regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z')) p.2) *ᵥ η')).re) +
          4 * Real.exp (-(u * n)) * ∑ x, ‖η' x‖ ^ 2 := by
          rw [hψ_mass ω hω]; congr 1
          refine Finset.sum_congr rfl fun z' hz' => Finset.sum_congr rfl fun p _ => ?_
          exact hψ_cw ω hω _ (LAppCountsAAux.star_star_dotProduct_star_eq_one
            (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz'))) p.1 p.2
      _ ≤ _ := add_le_add
          (Finset.sum_le_sum fun z' hz' => Finset.sum_le_sum fun p _ => hcw_eq z' hz' p)
          (mul_le_mul_of_nonneg_left hη'_le (by positivity))
  have hbad_nn : ∀ j : ℕ, 0 ≤ badTerm j := fun j => by
    dsimp only [badTerm]
    refine mul_nonneg (sq_nonneg _) (add_nonneg ?_ (by positivity))
    refine Finset.sum_nonneg fun z hz => Finset.sum_nonneg fun ω hω => Finset.sum_nonneg fun p _ => ?_
    have hw := LAppCountsAAux.star_star_dotProduct_star_eq_one
      (LAppCountsAAux.star_ofLp_dotProduct_ofLp_eq_one (norm_of_mem_sphereNet hz))
    have hP_pos : (regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
        regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2).PosSemidef := by
      have hc := regCountProj_commute_of_disjoint ℛ (hdisj ω hω) (star (WithLp.ofLp z)) p.1 p.2
      have h1 := regCountProj_posSemidef ℛ (S_pos ω) hw p.1
      have h2 := regCountProj_posSemidef ℛ (S_neg ω) hw p.2
      have h1_p : (regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1).IsHermitian ∧
          regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
            regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 =
          regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 :=
        ⟨regCountProj_isHermitian ℛ (S_pos ω) _ p.1,
          by rw [regCountProj_mul_regCountProj ℛ (S_pos ω) hw, if_pos rfl]⟩
      have h2_p : (regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2).IsHermitian ∧
          regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2 *
            regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2 =
          regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2 :=
        ⟨regCountProj_isHermitian ℛ (S_neg ω) _ p.2,
          by rw [regCountProj_mul_regCountProj ℛ (S_neg ω) hw, if_pos rfl]⟩
      have hmul : regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
          regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2 =
          (regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
            regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2)ᴴ *
          (regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
            regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) := by
        rw [Matrix.conjTranspose_mul, h1_p.1.eq, h2_p.1.eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc (regCountProj ℛ (S_pos ω) _ _), h1_p.2, hc.eq,
          ← Matrix.mul_assoc, h2_p.2, ← hc.eq]
      rw [hmul]; exact Matrix.posSemidef_conjTranspose_mul_self _
    exact (Complex.nonneg_iff.mp (hP_pos.dotProduct_mulVec_nonneg (ξ ω))).1
  have hbad_summable : Summable badTerm := by
    let Mcard : ℕ := I.sup fun ω => (S_pos ω).card + (S_neg ω).card
    have hJ0 : ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
        ∀ ω ∈ I, (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
          (fun p => ⌊c₁ * (u₀ + j) * r_scale⌋₊ < p.1 + p.2 ∨
            24 * Real.sqrt (1 + c₁) * (u₀ + j) * Real.sqrt (n * r_scale) < |(p.1 : ℝ) - (p.2 : ℝ)|) = ∅ := by
      refine ⟨Nat.ceil ((Mcard + 1 : ℝ) / (c₁ * r_scale)) + Mcard + 1, fun j hj ω hω => ?_⟩
      ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and, not_or, not_lt]
      rintro ⟨hp1, hp2⟩
      have hcard_le : p.1 + p.2 ≤ Mcard :=
        le_trans (Nat.add_le_add (Nat.le_of_lt_succ hp1) (Nat.le_of_lt_succ hp2))
          (Finset.le_sup (f := fun ω => (S_pos ω).card + (S_neg ω).card) hω)
      have hj_r : ((Nat.ceil ((Mcard + 1 : ℝ) / (c₁ * r_scale)) : ℝ) + Mcard + 1) ≤ (j : ℝ) := by
        exact_mod_cast hj
      constructor
      · refine hcard_le.trans (Nat.le_floor ?_)
        have h1 : (Mcard + 1 : ℝ) / (c₁ * r_scale) ≤ (j : ℝ) :=
          (Nat.le_ceil _).trans (by linarith [Nat.cast_nonneg (α := ℝ) Mcard])
        have h2 : (Mcard + 1 : ℝ) ≤ c₁ * (j : ℝ) * r_scale := by
          have hpos : 0 < c₁ * r_scale := by positivity
          have := (div_le_iff₀ hpos).1 h1; linarith
        nlinarith [show (0 : ℝ) ≤ u₀ by linarith]
      · have hp1_le : (p.1 : ℝ) ≤ (Mcard : ℝ) := by
          exact_mod_cast (Nat.le_add_right p.1 p.2).trans hcard_le
        have hp2_le : (p.2 : ℝ) ≤ (Mcard : ℝ) := by
          exact_mod_cast (Nat.le_add_left p.2 p.1).trans hcard_le
        have habs : |(p.1 : ℝ) - (p.2 : ℝ)| ≤ (Mcard : ℝ) := by
          rw [abs_le]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
        refine habs.trans ?_
        have hsq : 1 ≤ Real.sqrt (1 + c₁) := Real.one_le_sqrt.2 (by linarith)
        have hnr : 1 ≤ Real.sqrt (n * r_scale) := Real.one_le_sqrt.2 (by nlinarith)
        have hprod : 1 ≤ Real.sqrt (1 + c₁) * Real.sqrt (n * r_scale) :=
          one_le_mul_of_one_le_of_one_le hsq hnr
        nlinarith [show (0 : ℝ) ≤ u₀ by linarith, Nat.cast_nonneg (α := ℝ) Mcard,
          Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨J₀, hJ₀⟩ := hJ0
    have htail_sum : Summable (fun j : ℕ =>
        (a * (u₀ + j + 1)) ^ 2 * (4 * Real.exp (-((u₀ + j) * n)) * (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2))) := by
      have hconst : 0 ≤ a ^ 2 * 4 * (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2) := by positivity
      have hdom : ∀ j : ℕ, (a * (u₀ + j + 1)) ^ 2 * (4 * Real.exp (-((u₀ + j) * n)) *
            (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2)) ≤
          (128 * a ^ 2 * (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2) * Real.exp (-(u₀ * n / 2))) *
            (Real.exp (-(1 / 2 : ℝ))) ^ j := fun j => by
        have hsq : (u₀ + j + 1) ^ 2 ≤ 4 * (u₀ + j) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have he : ((u₀ + j) * n / 2) ^ 2 / 2 ≤ Real.exp ((u₀ + j) * n / 2) := by
          simpa using Real.pow_div_factorial_le_exp ((u₀ + j) * n / 2) (by positivity) 2
        have h1 : (u₀ + j) ^ 2 * Real.exp (-((u₀ + j) * n / 2)) ≤ 8 := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
          have hsqn : 1 ≤ n ^ 2 := by nlinarith [hn1]
          nlinarith [sq_nonneg (u₀ + j)]
        have hsplit : Real.exp (-((u₀ + j) * n)) =
            Real.exp (-((u₀ + j) * n / 2)) * Real.exp (-(u₀ * n / 2)) * Real.exp (-(j * n / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hjn : Real.exp (-(j * n / 2)) ≤ (Real.exp (-(1 / 2 : ℝ))) ^ j := by
          rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        calc (a * (u₀ + j + 1)) ^ 2 * (4 * Real.exp (-((u₀ + j) * n)) * (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2))
            = 4 * a ^ 2 * (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2) *
                ((u₀ + j + 1) ^ 2 * Real.exp (-((u₀ + j) * n))) := by ring
          _ ≤ 4 * a ^ 2 * (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2) *
                (4 * ((u₀ + j) ^ 2 * Real.exp (-((u₀ + j) * n / 2))) *
                  Real.exp (-(u₀ * n / 2)) * Real.exp (-(j * n / 2))) := by
              rw [hsplit]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have he1 : 0 ≤ Real.exp (-((u₀ + j) * n / 2)) * Real.exp (-(u₀ * n / 2)) *
                  Real.exp (-(j * n / 2)) := by positivity
              have := mul_le_mul_of_nonneg_right hsq he1
              linarith
          _ ≤ 4 * a ^ 2 * (∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2) *
                (4 * 8 * Real.exp (-(u₀ * n / 2)) * (Real.exp (-(1 / 2 : ℝ))) ^ j) := by gcongr
          _ = _ := by ring
      have hgeom : Summable fun j : ℕ => (Real.exp (-(1 / 2 : ℝ))) ^ j :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; norm_num)
      exact Summable.of_nonneg_of_le (fun j => by positivity) hdom (hgeom.mul_left _)
    refine (summable_nat_add_iff J₀).1 (htail_sum.comp_injective (add_left_injective J₀) |> fun h => ?_)
    refine h.congr fun j => ?_
    dsimp only [badTerm]
    have hem := fun ω hω => hJ₀ (j + J₀) (Nat.le_add_left _ _) ω hω
    have hzero : ∑ z ∈ sphereNet (TC.Dat k), ∑ ω ∈ I,
        ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
            (fun p => ⌊c₁ * (u₀ + ↑(j + J₀)) * r_scale⌋₊ < p.1 + p.2 ∨
              24 * Real.sqrt (1 + c₁) * (u₀ + ↑(j + J₀)) * Real.sqrt (n * r_scale) <
                |(p.1 : ℝ) - (p.2 : ℝ)|),
          (star (ξ ω) ⬝ᵥ ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
            regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun ω hω => by rw [hem ω hω]; simp
    dsimp only [Function.comp_apply]
    rw [hzero, zero_add]
  let Matt : Measure ((TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ)) :=
    ∑ ω ∈ I.attach, μω ω.1 ω.2
  have hM_mass : Matt.real Set.univ ≤ ∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2 := by
    dsimp only [Matt]
    rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    trans ∑ ω ∈ I.attach, ∑ x, ‖ξ ω.1 x‖ ^ 2
    · refine Finset.sum_le_sum fun ω _ => ?_
      change (μω ω.1 ω.2).real Set.univ ≤ _
      rw [hψ_mass ω.1 ω.2]
      have hn : ‖ℛ.op1 Y (1 : CMatrix (TC.Dat k))‖ ≤ 1 :=
        (LAppBellWordsAux.norm_op1_le ℛ Y (1 : CMatrix (TC.Dat k))).trans (TC.norm_one_le (n := TC.Dat k))
      calc ∑ x, ‖(ℛ.op1 Y 1 *ᵥ ξ ω.1) x‖ ^ 2
          ≤ ‖ℛ.op1 Y (1 : CMatrix (TC.Dat k))‖ ^ 2 * ∑ x, ‖ξ ω.1 x‖ ^ 2 :=
            TC.sum_norm_sq_mulVec_le _ _
        _ ≤ 1 ^ 2 * ∑ x, ‖ξ ω.1 x‖ ^ 2 := by gcongr
        _ = _ := by ring
    · exact le_of_eq (Finset.sum_attach I fun ω => ∑ x, ‖ξ ω x‖ ^ 2)
  have hM_tail : ∀ j : ℕ, (a * (u₀ + j + 1)) ^ 2 *
      Matt.real {g | a * (u₀ + j) < ‖gaussDiff g.1 g.2‖} ≤ badTerm j := fun j => by
    dsimp only [Matt, badTerm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    calc ∑ ω ∈ I.attach, (μω ω.1 ω.2).real {g | a * (u₀ + j) < ‖gaussDiff g.1 g.2‖}
        ≤ ∑ ω ∈ I.attach,
            ((∑ z ∈ sphereNet (TC.Dat k),
              ∑ p ∈ (Finset.range ((S_pos ω.1).card + 1) ×ˢ Finset.range ((S_neg ω.1).card + 1)).filter
                  (fun p => ⌊c₁ * (u₀ + j) * r_scale⌋₊ < p.1 + p.2 ∨
                    24 * Real.sqrt (1 + c₁) * (u₀ + j) * Real.sqrt (n * r_scale) <
                      |(p.1 : ℝ) - (p.2 : ℝ)|),
                (star (ξ ω.1) ⬝ᵥ ((regCountProj ℛ (S_pos ω.1) (star (WithLp.ofLp z)) p.1 *
                  regCountProj ℛ (S_neg ω.1) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω.1)).re) +
            4 * Real.exp (-((u₀ + j) * n)) * ∑ x, ‖ξ ω.1 x‖ ^ 2) :=
          Finset.sum_le_sum fun ω _ => htail_ω ω.1 ω.2 j
      _ = _ := by
          rw [Finset.sum_attach I (fun ω =>
            (∑ z ∈ sphereNet (TC.Dat k),
              ∑ p ∈ (Finset.range ((S_pos ω).card + 1) ×ˢ Finset.range ((S_neg ω).card + 1)).filter
                  (fun p => ⌊c₁ * (u₀ + j) * r_scale⌋₊ < p.1 + p.2 ∨
                    24 * Real.sqrt (1 + c₁) * (u₀ + j) * Real.sqrt (n * r_scale) <
                      |(p.1 : ℝ) - (p.2 : ℝ)|),
                (star (ξ ω) ⬝ᵥ ((regCountProj ℛ (S_pos ω) (star (WithLp.ofLp z)) p.1 *
                  regCountProj ℛ (S_neg ω) (star (WithLp.ofLp z)) p.2) *ᵥ ξ ω)).re) +
            4 * Real.exp (-((u₀ + j) * n)) * ∑ x, ‖ξ ω x‖ ^ 2),
            Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
  have hpt_cake : ∀ g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ),
      ENNReal.ofReal (‖gaussDiff g.1 g.2‖ ^ 2) ≤
        ENNReal.ofReal ((a * u₀) ^ 2) +
        ∑' j : ℕ, {g | a * (u₀ + j) < ‖gaussDiff g.1 g.2‖}.indicator
          (fun _ => ENNReal.ofReal ((a * (u₀ + j + 1)) ^ 2)) g := by
    intro g
    set X := ‖gaussDiff g.1 g.2‖
    by_cases hle : X ≤ a * u₀
    · refine le_add_of_le_of_nonneg (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) hle 2)) (zero_le)
    · push_neg at hle
      set t := X / a - u₀
      have ht_pos : 0 < t := by
        dsimp only [t]; rw [sub_pos, lt_div_iff₀ ha_pos]; linarith
      let j : ℕ := Nat.ceil t - 1
      have hj_pos : 1 ≤ Nat.ceil t := Nat.one_le_iff_ne_zero.2 (by
        intro h0; exact not_le_of_gt ht_pos (by simpa [h0] using Nat.le_ceil t))
      have hj_lo : (j : ℝ) < t := by
        have hlt : Nat.ceil t - 1 < Nat.ceil t := by omega
        by_contra hge; push_neg at hge
        have : Nat.ceil t ≤ j := Nat.ceil_le.2 hge
        omega
      have hj_hi : t ≤ (j : ℝ) + 1 := by
        have heq : (j : ℝ) + 1 = (Nat.ceil t : ℝ) := by
          dsimp only [j]; rw [Nat.cast_sub hj_pos]; norm_num
        rw [heq]; exact Nat.le_ceil t
      have hg_mem : a * (u₀ + (j : ℝ)) < X := by
        have : u₀ + (j : ℝ) < X / a := by linarith
        rwa [lt_div_iff₀ ha_pos, mul_comm] at this
      have hX_le : X ≤ a * (u₀ + (j : ℝ) + 1) := by
        have : X / a ≤ u₀ + (j : ℝ) + 1 := by linarith
        rwa [div_le_iff₀ ha_pos, mul_comm] at this
      calc ENNReal.ofReal (X ^ 2)
          ≤ ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2) :=
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hX_le 2)
        _ = {g' | a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖}.indicator
              (fun _ => ENNReal.ofReal ((a * (u₀ + (j : ℝ) + 1)) ^ 2)) g := by
            rw [Set.indicator]
            exact (if_pos (show g ∈ {g' | a * (u₀ + (j : ℝ)) < ‖gaussDiff g'.1 g'.2‖} from hg_mem)).symm
        _ ≤ ∑' j' : ℕ, {g' | a * (u₀ + j') < ‖gaussDiff g'.1 g'.2‖}.indicator
              (fun _ => ENNReal.ofReal ((a * (u₀ + j' + 1)) ^ 2)) g :=
            ENNReal.le_tsum j
        _ ≤ _ := le_add_of_nonneg_left zero_le
  haveI : ∀ (ω : ι) (hω : ω ∈ I), IsFiniteMeasure (μω ω hω) := fun ω hω =>
    ⟨by dsimp only [μω]; rw [Measure.coe_finsetSum, Finset.sum_apply]
        refine ENNReal.sum_lt_top.2 fun z _ => ?_
        rw [Measure.coe_finsetSum, Finset.sum_apply]
        exact ENNReal.sum_lt_top.2 fun α _ => measure_lt_top _ _⟩
  haveI : IsFiniteMeasure Matt :=
    ⟨by dsimp only [Matt]; rw [Measure.coe_finsetSum, Finset.sum_apply]
        exact ENNReal.sum_lt_top.2 fun ω _ => measure_lt_top _ _⟩
  have hint_diff_ω : ∀ ω ∈ I.attach,
      Integrable (fun g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
        ‖gaussDiff g.1 g.2‖ ^ 2) (μω ω.1 ω.2) := fun ω _ =>
    integrable_finsetSum_measure.mpr fun z _ =>
      integrable_finsetSum_measure.mpr fun α _ => by
    have hmeas : Measurable fun g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
        ENNReal.ofReal (∑ y, ‖(gaussBra2 (S_pos ω.1).card (S_neg ω.1).card g.1 g.2 *ᵥ ψ ω.1 ω.2 z α) y‖ ^ 2) := by
      refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun y _ => ?_)
      have hc : Continuous fun g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
          (gaussBra2 (S_pos ω.1).card (S_neg ω.1).card g.1 g.2 *ᵥ ψ ω.1 ω.2 z α) y := by
        simp only [Matrix.mulVec, dotProduct, gaussBra2, Matrix.of_apply]
        refine continuous_finsetSum _ fun i _ => ?_
        by_cases hy : y = i.1
        · simp only [hy, ↓reduceIte]
          exact (((Complex.continuous_conj.comp (continuous_gaussQ _ i.2.1)).comp continuous_fst).mul
            ((Complex.continuous_conj.comp (continuous_gaussQ _ i.2.2)).comp continuous_snd)).mul continuous_const
        · simp only [hy, ↓reduceIte]; exact continuous_const
      exact hc.measurable.norm.pow_const 2
    rw [gaussNu2, integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hi := LAppSignedFAux.LA.integrable_gaussT2_integrand
      (LAppSignedFAux.LA.gaussT2Integrable_smul_const
        (gaussTs2Integrable_norm_gaussDiff_sq (c := TC.Dat k) (S_pos ω.1).card (S_neg ω.1).card)
        (1 : Matrix (TC.Dat k) (TC.Dat k) ℂ)) (ψ ω.1 ω.2 z α) (ψ ω.1 ω.2 z α)
    refine (LAppSignedFAux.LA.integrable_complex_re' hi).congr (ae_of_all _ fun g => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.re_ofReal_mul,
      LAppSignedFAux.LA.re_star_dotProduct_self', mul_comm]
  have hint_diff : Integrable (fun g : (TC.Dat k × TC.Dat k → ℂ) × (TC.Dat k × TC.Dat k → ℂ) =>
      ‖gaussDiff g.1 g.2‖ ^ 2) Matt := integrable_finsetSum_measure.mpr hint_diff_ω
  have hlin : ∫⁻ g, ENNReal.ofReal (‖gaussDiff g.1 g.2‖ ^ 2) ∂Matt ≤
      ENNReal.ofReal ((a * u₀) ^ 2 * ∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2 + ∑' j : ℕ, badTerm j) := by
    calc ∫⁻ g, ENNReal.ofReal (‖gaussDiff g.1 g.2‖ ^ 2) ∂Matt
        ≤ ∫⁻ g, (ENNReal.ofReal ((a * u₀) ^ 2) +
            ∑' j : ℕ, {g | a * (u₀ + j) < ‖gaussDiff g.1 g.2‖}.indicator
              (fun _ => ENNReal.ofReal ((a * (u₀ + j + 1)) ^ 2)) g) ∂Matt :=
          lintegral_mono hpt_cake
      _ = ENNReal.ofReal ((a * u₀) ^ 2) * Matt Set.univ +
            ∑' j : ℕ, ENNReal.ofReal ((a * (u₀ + j + 1)) ^ 2) *
              Matt {g | a * (u₀ + j) < ‖gaussDiff g.1 g.2‖} := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_tsum fun j => (measurable_const.indicator (hS_meas j)).aemeasurable]
          congr 1; refine tsum_congr fun j => lintegral_indicator_const (hS_meas j) _
      _ ≤ ENNReal.ofReal ((a * u₀) ^ 2 * ∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2) +
            ∑' j : ℕ, ENNReal.ofReal (badTerm j) := by
          refine add_le_add ?_ (ENNReal.tsum_le_tsum fun j => ?_)
          · rw [show Matt Set.univ = ENNReal.ofReal (Matt.real Set.univ) from
                (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm,
              ← ENNReal.ofReal_mul (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hM_mass (sq_nonneg _))
          · rw [show Matt {g | a * (u₀ + j) < ‖gaussDiff g.1 g.2‖} =
                ENNReal.ofReal (Matt.real {g | a * (u₀ + j) < ‖gaussDiff g.1 g.2‖}) from
                (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm,
              ← ENNReal.ofReal_mul (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hM_tail j)
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hbad_nn hbad_summable,
            ← ENNReal.ofReal_add (by positivity) (tsum_nonneg hbad_nn)]
  have hfinal : ∫ g, ‖gaussDiff g.1 g.2‖ ^ 2 ∂Matt ≤
      (a * u₀) ^ 2 * ∑ ω ∈ I, ∑ x, ‖ξ ω x‖ ^ 2 + ∑' j : ℕ, badTerm j := by
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) (tsum_nonneg hbad_nn)),
      ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ => sq_nonneg _)]
    exact hlin
  calc ∑ ω ∈ I, ∑ x, ‖((Ssum ℛ Y (S_pos ω) - Ssum ℛ Y (S_neg ω)) *ᵥ ξ ω) x‖ ^ 2
      ≤ ∑ ω ∈ I.attach, ∫ g, ‖gaussDiff g.1 g.2‖ ^ 2 ∂μω ω.1 ω.2 := by
        rw [← Finset.sum_attach I]; exact Finset.sum_le_sum fun ω _ => hψ_sq ω.1 ω.2
    _ = ∫ g, ‖gaussDiff g.1 g.2‖ ^ 2 ∂Matt := (integral_finsetSum_measure hint_diff_ω).symm
    _ ≤ _ := hfinal

end PointwiseSigned

end

end Indefinite.LApp
