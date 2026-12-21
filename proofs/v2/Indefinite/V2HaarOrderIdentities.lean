import Indefinite.V2HaarCoeff
import Indefinite.LCOrders
import Indefinite.LCPhaseA
import Indefinite.LCTableGA

/-!
# The two order tests and their common parity

Conjugation by the alignment partial isometry exchanges the order tests.
The identities, path restrictions and Hermiticity statements are closed
under real convex combinations of all seven compressed coefficients.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix QIT

namespace Indefinite.LApp.Haar
noncomputable section

open Indefinite.LC

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

/-- The order comparison and parity identities for one common set of tests. -/
structure OrderIdentities (S : TC.Sectors k D) (x : Coeff k P) : Prop where
  second_eq : x.Msecond =
    (outRefOp P (Lab2 k) (Lab2 k) (alignSecond S))ᴴ * x.Mfirst *
      outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)
  intertwine : x.Mfirst * outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) =
    outRefOp P (Lab2 k) (Lab2 k) (alignSecond S) * x.Msecond
  first_path : outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0) * x.Mfirst = x.Mfirst
  second_path : outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) * x.Msecond = x.Msecond
  first_parity : outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * x.Mfirst =
    x.Mfirst * outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  second_parity : outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * x.Msecond =
    x.Msecond * outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  mark_parity : outRefOp P (Lab2 k) (Lab2 k) (parityZ S) * x.MW =
    x.MW * outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  first_hermitian : x.Mfirst.IsHermitian
  second_hermitian : x.Msecond.IsHermitian
  mark_hermitian : x.MW.IsHermitian
  w_hermitian : ∀ H, (x.BL H).IsHermitian
  u_hermitian : ∀ H, (x.BUsum H).IsHermitian
  v_hermitian : ∀ H, (x.BVsum H).IsHermitian
  g_hermitian : ∀ H, (x.BGsum H).IsHermitian

/-- A continuous real-linear readout of matrix coefficients. -/
private structure Readout (X Ω : Type) [TopologicalSpace X] [Add X] [SMul ℝ X] where
  val : X → CMatrix Ω
  cont : Continuous val
  mix : ∀ x y : X, ∀ a b : ℝ, val (a • x + b • y) = a • val x + b • val y

namespace Readout

variable {X Ω : Type} [TopologicalSpace X] [Add X] [SMul ℝ X]

private def adjoint (f : Readout X Ω) : Readout X Ω where
  val x := (f.val x)ᴴ
  cont := f.cont.matrix_conjTranspose
  mix x y a b := by
    simp only [f.mix, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial]

variable [Fintype Ω]

private def left (f : Readout X Ω) (A : CMatrix Ω) : Readout X Ω where
  val x := A * f.val x
  cont := continuous_const.mul f.cont
  mix x y a b := by
    rw [f.mix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]

private def right (f : Readout X Ω) (A : CMatrix Ω) : Readout X Ω where
  val x := f.val x * A
  cont := f.cont.mul continuous_const
  mix x y a b := by
    rw [f.mix, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]

end Readout

private theorem readout_eq {S : TC.Sectors k D} {p : ℝ} {x : Coeff k P}
    (hx : ∀ T : Set (Coeff k P), Convex ℝ T → IsClosed T →
      (∀ W : WeightData S p P, Coeff.ofWeight W ∈ T) → x ∈ T)
    {Ω : Type} (f g : Readout (Coeff k P) Ω)
    (h : ∀ W : WeightData S p P, f.val (Coeff.ofWeight W) = g.val (Coeff.ofWeight W)) :
    f.val x = g.val x := by
  refine hx {y | f.val y = g.val y} ?_ (isClosed_eq f.cont g.cont) h
  intro y hy z hz a b _ _ _
  change f.val y = g.val y at hy
  change f.val z = g.val z at hz
  change f.val (a • y + b • z) = g.val (a • y + b • z)
  rw [f.mix, g.mix, hy, hz]

private theorem bu_sum_hermitian {S : TC.Sectors k D} {p : ℝ} (W : WeightData S p P)
    (H : PIdx k) : (W.BUsum H).IsHermitian := by
  show (∑ t : Fin P.L, W.BU H t)ᴴ = ∑ t : Fin P.L, W.BU H t
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun t _ => (LC.BU_isHermitian W H t).eq

/-- The same simultaneous identities hold for any limit of convex combinations
of the finite weighted tests. No protocol accuracy condition is needed. -/
theorem order_identities_of_transfer (S : TC.Sectors k D) (p : ℝ) (x : Coeff k P)
    (hx : ∀ T : Set (Coeff k P), Convex ℝ T → IsClosed T →
      (∀ W : WeightData S p P, Coeff.ofWeight W ∈ T) → x ∈ T) :
    OrderIdentities S x := by
  let A := outRefOp P (Lab2 k) (Lab2 k) (alignSecond S)
  let Z := outRefOp P (Lab2 k) (Lab2 k) (parityZ S)
  let proj (i : Fin 2) := outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S i)
  let F : Readout (Coeff k P) (OmegaOut2 P k) :=
    ⟨Coeff.Mfirst, continuous_snd.fst, fun _ _ _ _ => rfl⟩
  let G : Readout (Coeff k P) (OmegaOut2 P k) :=
    ⟨Coeff.Msecond, continuous_snd.snd.fst, fun _ _ _ _ => rfl⟩
  let M : Readout (Coeff k P) (OmegaOut2 P k) :=
    ⟨Coeff.MW, continuous_fst, fun _ _ _ _ => rfl⟩
  let BL (H : PIdx k) : Readout (Coeff k P) (RefEnv2 P.L k) :=
    ⟨fun y => y.BL H, (continuous_apply H).comp continuous_snd.snd.snd.fst,
      fun _ _ _ _ => rfl⟩
  let BU (H : PIdx k) : Readout (Coeff k P) (RefEnv2 P.L k) :=
    ⟨fun y => y.BUsum H, (continuous_apply H).comp continuous_snd.snd.snd.snd.fst,
      fun _ _ _ _ => rfl⟩
  let BV (H : PIdx k) : Readout (Coeff k P) (RefEnv2 P.L k) :=
    ⟨fun y => y.BVsum H, (continuous_apply H).comp continuous_snd.snd.snd.snd.snd.fst,
      fun _ _ _ _ => rfl⟩
  let BG (H : PIdx k) : Readout (Coeff k P) (RefEnv2 P.L k) :=
    ⟨fun y => y.BGsum H, (continuous_apply H).comp continuous_snd.snd.snd.snd.snd.snd,
      fun _ _ _ _ => rfl⟩
  exact
    ⟨readout_eq hx G ((F.left Aᴴ).right A) LC.M_second_eq,
     readout_eq hx (F.right A) (G.left A) LC.M_first_mul_alignSecond,
     readout_eq hx (F.left (proj 0)) F LC.wtCtrlPathProj_mul_Mfirst,
     readout_eq hx (G.left (proj 1)) G LC.wtCtrlPathProj_mul_Msecond,
     readout_eq hx (F.left Z) (F.right Z) LC.parityZ_comm_Mfirst,
     readout_eq hx (G.left Z) (G.right Z) LC.parityZ_comm_Msecond,
     readout_eq hx (M.left Z) (M.right Z) LC.phase_parityZ_comm_MW,
     readout_eq hx F.adjoint F (fun W => (LC.Mfirst_isHermitian W).eq),
     readout_eq hx G.adjoint G (fun W => (LC.Msecond_isHermitian W).eq),
     readout_eq hx M.adjoint M (fun W => (LC.phase_MW_isHermitian W).eq),
     fun H => readout_eq hx (BL H).adjoint (BL H) (fun W => (LC.phase_BL_isHermitian W H).eq),
     fun H => readout_eq hx (BU H).adjoint (BU H) (fun W => (bu_sum_hermitian W H).eq),
     fun H => readout_eq hx (BV H).adjoint (BV H) (fun W => (LC.BVsum_isHermitian W H).eq),
     fun H => readout_eq hx (BG H).adjoint (BG H) (fun W => (LC.BGsum_isHermitian W H).eq)⟩

end
end Indefinite.LApp.Haar
