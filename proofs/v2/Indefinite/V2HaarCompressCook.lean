import Indefinite.V2HaarCoeff
import Indefinite.V2HaarCompressBase

/-!
One branch of the sample isometry. All seven test coefficients use the same
inverse filters, the same directions, and the same mask. Only the evaluation
of the inverse filters involves a cutoff. Everything after that is polynomial.
-/

set_option autoImplicit false
open Matrix QIT

namespace Indefinite.LApp.Haar
open LC

noncomputable section

variable {k L D : ℕ}

def dirK (g : TC.Dat k → ℂ) : CMatrix (TC.Dat k) :=
  (Real.sqrt (Fintype.card (TC.Dat k) : ℝ) : ℂ) • vecMulVec g (star g)

/-- The density of the two-wire Lüders instrument on heads, and its
complementary operation on tails. The ordinary branch carries 1/√2. -/
def rawK (h : Bool) (u v : TC.Dat k → ℂ) : CMatrix (Option (Lab2 k ⊕ Lab2 k)) :=
  if h then Matrix.of fun c' c =>
    match ordPart c', ordPart c with
    | some (s', f', u', v'), some (s, f, i, j) =>
        if s' = s ∧ f' = f then
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * dirK u u' i * dirK v v' j
        else 0
    | _, _ => 0
  else Matrix.diagonal fun c => if (ordPart c).isSome then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1

def rawEnv (b : Fin L → Bool) (x : Draws k L) : CMatrix (Env2 L k) :=
  Matrix.of fun κ' κ =>
    ∏ t, rawK (b t) (x (t, false)) (x (t, true)) (κ' t) (κ t)

def rawRef (b : Fin L → Bool) (x : Draws k L) : CMatrix (RefEnv2 L k) :=
  envToRefEnv (rawEnv b x)

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

def rawOut (b : Fin P.L → Bool) (x : Draws k P.L) : CMatrix (OmegaOut2 P k) :=
  lift P (rawRef b x)

/-- Data needed to build the uncompressed operators for one record:
lifted input weights, input normalizers, normalized local output
weights, and unsampled ordinary indicators. -/
abbrev Weights (k L : ℕ) :=
  (Fin L → CMatrix (Env2 L k)) × (Fin L → CMatrix (Env2 L k)) ×
  (Fin L → CMatrix (TC.Dat k)) × (Fin L → CMatrix (Env2 L k))

def weights (b : Fin L → Bool) (y : Inputs k L) : Weights k L :=
  ((fun i => (wtEnvRegs L k).op1 (.slotIn i) (y.2.1 i)),
   (fun i => (y.2.2.1 i : ℂ) • (1 : CMatrix (Env2 L k))),
   y.2.2.2, (fun i => if b i then 0 else wtOrdProjEnv i))

namespace Weights

variable (z : Weights k L)

def opU (i : Fin L) (Q : CMatrix (TC.Dat k)) : CMatrix (Env2 L k) :=
  z.2.1 i * z.1 i * (wtEnvRegs L k).op1 (.slotIn i) Q * z.1 i

def opD (s : Fin L) (Q : CMatrix (TC.Dat k)) : CMatrix (Env2 L k) :=
  (wtEnvRegs L k).op1 (.slotOut s) (z.2.2.1 s * Q * z.2.2.1 s)

def jRef (i : Fin L) : CMatrix (RefEnv2 L k) :=
  envToRefEnv (z.2.1 i * z.1 i) *
    (wtRefEnvRegs L k).op2 .ref (.slotIn i) (bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) *
    envToRefEnv (z.1 i)

def jOut (z : Weights k P.L) (i : Fin P.L) : CMatrix (OmegaOut2 P k) :=
  lift P (envToRefEnv (z.2.1 i * z.1 i)) *
    (wtOutRegs P S).op2 .out (.slotIn i) (bellProj (TC.Dat k) - (4 ^ k : ℂ)⁻¹ • 1) *
    lift P (envToRefEnv (z.1 i))

def ePair (s t : Fin L) : CMatrix (Env2 L k) :=
  (wtEnvRegs L k).op1 (.slotOut s) (z.2.2.1 s) *
    (wtEnvRegs L k).op2 (.slotOut s) (.slotOut t) (bellProj (TC.Dat k)) *
    (wtEnvRegs L k).op1 (.slotOut s) (z.2.2.1 s)

end Weights

open Weights

section Tests

variable (z : Weights k P.L)

def mark :
    CMatrix (OmegaOut2 P k) :=
  ∑ s ∈ slotsA P,
    lift P (envToRefEnv (wtMarkSignEnv s) * jRef z s) *
      (wtOutRegs P S).op2 .out (.slotOut s) (bellProj (TC.Dat k))

def first :
    CMatrix (OmegaOut2 P k) :=
  ∑ s ∈ slotsA P,
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
      (4 : ℂ) • (lift P (envToRefEnv (z.2.2.2 s * z.2.2.2 t * wtOrdSignEnv s * wtOrdSignEnv t) *
        jRef z s) * jOut P S z t * lift P (envToRefEnv (ePair z s t)))

def second :
    CMatrix (OmegaOut2 P k) :=
  ∑ s ∈ slotsA P,
    ∑ t ∈ Finset.univ.filter (fun t : Fin P.L => P.pattern t = true ∧ (s : ℕ) < t),
      (4 : ℂ) • (lift P (envToRefEnv (z.2.2.2 s * z.2.2.2 t * wtOrdSignEnv s * wtOrdSignEnv t)) *
        jOut P S z s * lift P (jRef z t * envToRefEnv (ePair z s t)))

def varW (H : PIdx k) (s : Fin P.L) : CMatrix (RefEnv2 P.L k) :=
  (4 ^ k : ℂ)⁻¹ • (envToRefEnv (wtMarkSignEnv s) * jRef z s *
    (wtRefEnvRegs P.L k).op1 (.slotOut s) (pauli H)ᵀ)

def varU (H : PIdx k) (t : Fin P.L) : CMatrix (RefEnv2 P.L k) :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
    (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
      (envToRefEnv (z.2.2.2 s * z.2.2.2 t * wtOrdSignEnv s * wtOrdSignEnv t) *
        envToRefEnv (opU z s (pauli H)ᵀ) * jRef z t * envToRefEnv (ePair z s t)))

def varV (H : PIdx k) (t : Fin P.L) : CMatrix (RefEnv2 P.L k) :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin P.L => P.pattern s = false ∧ (s : ℕ) < t),
    (4 ^ k : ℂ)⁻¹ • ((4 : ℂ) •
      (envToRefEnv (z.2.2.2 s * z.2.2.2 t * wtOrdSignEnv s * wtOrdSignEnv t) *
        jRef z s * envToRefEnv (opU z t (pauli H)ᵀ * ePair z s t)))

def varG (H : PIdx k) (s : Fin P.L) : CMatrix (RefEnv2 P.L k) :=
  (-((1 - (4 ^ k : ℂ)⁻¹) * (4 ^ k : ℂ)⁻¹)) • ((2 : ℂ) •
    (envToRefEnv (z.2.2.2 s * wtOrdSignEnv s) * jRef z s *
      envToRefEnv (opD z s (pauli H))))

def rawTests : Coeff k P :=
  (mark P S z, first P S z, second P S z,
    (fun H => ∑ t, if P.pattern t = false then varW P z H t else 0),
    (fun H => ∑ t, if P.pattern t = true then varU P z H t else 0),
    (fun H => ∑ t, if P.pattern t = true then varV P z H t else 0),
    (fun H => ∑ t, if P.pattern t = false then varG P z H t else 0))

end Tests

/-- Compression of one record in the output and reference environments. -/
def sandwich (R : CMatrix (RefEnv2 P.L k)) (O : CMatrix (OmegaOut2 P k)) (T : Coeff k P) :
    Coeff k P :=
  (outRefOp P (Lab2 k) (Lab2 k) (wtCtrlBotProj S 0) * (Oᴴ * T.1 * O),
   outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 0) * (Oᴴ * T.2.1 * O),
   outRefOp P (Lab2 k) (Lab2 k) (wtCtrlPathProj S 1) * (Oᴴ * T.2.2.1 * O),
   (fun H => Rᴴ * T.2.2.2.1 H * R),
   (fun H => Rᴴ * T.2.2.2.2.1 H * R),
   (fun H => Rᴴ * T.2.2.2.2.2.1 H * R),
   (fun H => Rᴴ * T.2.2.2.2.2.2 H * R))

def cook (b : Fin P.L → Bool) (y : Inputs k P.L) : Coeff k P :=
  sandwich P S (rawRef b y.1) (rawOut P b y.1) (rawTests P S (weights b y))

/-- Common kernel for all four inequalities, including the sum over coins. -/
def kernel (a : ℝ) (x : Draws k P.L) : Coeff k P :=
  ∑ b : Fin P.L → Bool, cook P S b (inputs P.pattern a b x)

end

end Indefinite.LApp.Haar
