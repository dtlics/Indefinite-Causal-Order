import Indefinite.LBCore
import Indefinite.TwoDevices

/-!
# Ordinary lower bounds (blueprint), part 12: the fair-coin device

"Use a fresh fair coin at each call to choose one of the two devices above.  Two independent
draws from this mixture have mean squared disturbance `MED²(U,V)/2`" (Appendix I).

The device of `OrdinaryLowerBound.coinMixtureKraus` is
`mixtureKraus p (fun bi => (√2)⁻¹ • basisProjection (if bi.1 then U else V) bi.2)`; the family
inside is `coinInner U V`, with Kraus map `(Δ_U + Δ_V)/2`.

* `coinInner_complete`, `ofKraus_coinInner` : `|(√2)⁻¹|² = 1/2`, `basisProjection_complete`,
  `ICO.SwitchObservable.hidden_basis_kraus_complete`;
* `coinMixture_complete`, `ofKraus_coinMixture` : the two Kraus facts about the device, stated
  for the unfolded family (`ICO.OracleLift.mixtureKraus_complete`,
  `ICO.OracleLift.mixtureKraus_map`); `OrdinaryLowerBound.coinMixtureKraus_complete` and
  `OrdinaryLowerBound.ofKraus_coinMixtureKraus` are these, by `exact`;
* `visibility_half_sum` : `S(A,A) = MED²(U,V)/2` (`visibility_coin_mixture`, `smul_add`);
* `coin_map_split`, `coin_map_same`, `coin_map_first` : the device as `½ E_{p,U} + ½ E_{p,V}`,
  as `E_{p,U}` when `U = V`, and as `(1-p) id + p ofKraus (coinInner U V)`
  (`ofKraus_promiseDephasingKraus`, `promiseDephasing`, `module`).

Difficulty: easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

namespace Indefinite
namespace OLB
noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- With probability `1/2` measure in the basis `U`, otherwise in the basis `V`. -/
def coinInner (U V : Matrix n n ℂ) : Bool × n → Matrix n n ℂ :=
  fun bi => ((Real.sqrt 2)⁻¹ : ℂ) • basisProjection (if bi.1 then U else V) bi.2

/-! ### Private helpers: the coin amplitude `(√2)⁻¹` -/

/-- `(√2)⁻¹ · conj((√2)⁻¹) = 1/2`. -/
private theorem coin_scalar :
    ((Real.sqrt 2)⁻¹ : ℂ) * star ((Real.sqrt 2)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]
    exact Complex.conj_ofReal _
  rw [hs, ← mul_inv, ← Complex.ofReal_mul, h2]
  norm_num

/-- `conj((√2)⁻¹) · (√2)⁻¹ = 1/2`. -/
private theorem coin_scalar' :
    star ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  rw [mul_comm]
  exact coin_scalar

omit [DecidableEq n] in
/-- `(c P)ᴴ (c P) = ½ Pᴴ P` for the coin amplitude `c = (√2)⁻¹`. -/
private theorem coin_adjoint_mul (P : Matrix n n ℂ) :
    (((Real.sqrt 2)⁻¹ : ℂ) • P)ᴴ * (((Real.sqrt 2)⁻¹ : ℂ) • P) =
      ((1 / 2 : ℝ) : ℂ) • (Pᴴ * P) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, coin_scalar']

omit [DecidableEq n] in
/-- `(c P) X (c P)ᴴ = ½ P X Pᴴ` for the coin amplitude `c = (√2)⁻¹`. -/
private theorem coin_sandwich (P X : Matrix n n ℂ) :
    ((Real.sqrt 2)⁻¹ : ℂ) • P * X * (((Real.sqrt 2)⁻¹ : ℂ) • P)ᴴ =
      ((1 / 2 : ℝ) : ℂ) • (P * X * Pᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    coin_scalar]

/-! ### The inner family `coinInner` -/

theorem coinInner_complete (U V : Matrix.unitaryGroup n ℂ) :
    ∑ i, (coinInner (U : Matrix n n ℂ) V i)ᴴ * coinInner (U : Matrix n n ℂ) V i = 1 := by
  have hT : ∀ i, coinInner (U : Matrix n n ℂ) V (true, i) =
      ((Real.sqrt 2)⁻¹ : ℂ) • basisProjection (U : Matrix n n ℂ) i := fun _ => rfl
  have hF : ∀ i, coinInner (U : Matrix n n ℂ) V (false, i) =
      ((Real.sqrt 2)⁻¹ : ℂ) • basisProjection (V : Matrix n n ℂ) i := fun _ => rfl
  -- split the coin, pull out `|(√2)⁻¹|² = 1/2`, and use completeness of both bases
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [hT, hF, coin_adjoint_mul, ← Finset.smul_sum]
  rw [hidden_basis_kraus_complete _ U.2.1 U.2.2, hidden_basis_kraus_complete _ V.2.1 V.2.2,
    ← add_smul]
  have h : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [h, one_smul]

theorem ofKraus_coinInner (U V : Matrix n n ℂ) :
    MatrixMap.ofKraus (coinInner U V) = (1 / 2 : ℝ) • (dephasing U + dephasing V) := by
  have hT : ∀ i, coinInner U V (true, i) = ((Real.sqrt 2)⁻¹ : ℂ) • basisProjection U i :=
    fun _ => rfl
  have hF : ∀ i, coinInner U V (false, i) = ((Real.sqrt 2)⁻¹ : ℂ) • basisProjection V i :=
    fun _ => rfl
  apply LinearMap.ext
  intro X
  have key : MatrixMap.ofKraus (coinInner U V) X =
      ((1 / 2 : ℝ) : ℂ) • (MatrixMap.ofKraus (basisProjection U) X +
        MatrixMap.ofKraus (basisProjection V) X) := by
    simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hT, hF, coin_sandwich, ← Finset.smul_sum, smul_add]
  -- the real scalar `1/2` acts on matrices as the complex scalar `(1/2 : ℂ)` (`Complex.real_smul`)
  rw [key]
  rfl

/-- Completeness of the coin device (the body of `coinMixtureKraus`, unfolded). -/
theorem coinMixture_complete {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (U V : Matrix.unitaryGroup n ℂ) :
    ∑ i, (ICO.OracleLift.mixtureKraus p
        (fun bi : Bool × n => ((Real.sqrt 2)⁻¹ : ℂ) •
          basisProjection (if bi.1 then (U : Matrix n n ℂ) else (V : Matrix n n ℂ)) bi.2) i)ᴴ *
      ICO.OracleLift.mixtureKraus p
        (fun bi : Bool × n => ((Real.sqrt 2)⁻¹ : ℂ) •
          basisProjection (if bi.1 then (U : Matrix n n ℂ) else (V : Matrix n n ℂ)) bi.2) i = 1 := by
  exact ICO.OracleLift.mixtureKraus_complete p hp _ (coinInner_complete U V)

/-- The coin device is `(1-p) id + p (Δ_U + Δ_V)/2` (the body of `coinMixtureKraus`, unfolded). -/
theorem ofKraus_coinMixture {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (U V : Matrix.unitaryGroup n ℂ) :
    MatrixMap.ofKraus (ICO.OracleLift.mixtureKraus p
        (fun bi : Bool × n => ((Real.sqrt 2)⁻¹ : ℂ) •
          basisProjection (if bi.1 then (U : Matrix n n ℂ) else (V : Matrix n n ℂ)) bi.2)) =
      (1 - p) • LinearMap.id +
        p • ((1 / 2 : ℝ) • (dephasing (U : Matrix n n ℂ) + dephasing (V : Matrix n n ℂ))) := by
  rw [← ofKraus_coinInner]
  exact ICO.OracleLift.mixtureKraus_map p hp (coinInner (U : Matrix n n ℂ) V)

/-- **Mean squared disturbance of the coin device** (Appendix I): `S(A,A) = MED²(U,V)/2` for
`A = (Δ_U + Δ_V)/2`. -/
theorem visibility_half_sum [Nonempty n] (U V : Matrix.unitaryGroup n ℂ) :
    visibility ((1 / 2 : ℝ) • (dephasing (U : CMatrix n) + dephasing (V : CMatrix n)))
        ((1 / 2 : ℝ) • (dephasing (U : CMatrix n) + dephasing (V : CMatrix n))) =
      med2 (U : CMatrix n) V / 2 := by
  rw [smul_add]
  exact visibility_coin_mixture U V

/-- The coin device is the fair mixture of the two devices `E_{p,U}` and `E_{p,V}`. -/
theorem coin_map_split {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (U V : Matrix n n ℂ) :
    (1 - p) • (LinearMap.id : MatrixMap n n) + p • ((1 / 2 : ℝ) • (dephasing U + dephasing V)) =
      (1 - 1 / 2 : ℝ) • MatrixMap.ofKraus (promiseDephasingKraus p U) +
        (1 / 2 : ℝ) • MatrixMap.ofKraus (promiseDephasingKraus p V) := by
  rw [ofKraus_promiseDephasingKraus hp U, ofKraus_promiseDephasingKraus hp V]
  simp only [promiseDephasing]
  module

/-- With equal bases the coin device is `E_{p,U}`. -/
theorem coin_map_same {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (U : Matrix n n ℂ) :
    (1 - p) • (LinearMap.id : MatrixMap n n) + p • ((1 / 2 : ℝ) • (dephasing U + dephasing U)) =
      MatrixMap.ofKraus (promiseDephasingKraus p U) := by
  rw [ofKraus_promiseDephasingKraus hp U]
  simp only [promiseDephasing]
  module

theorem coin_map_first (p : ℝ) (U V : Matrix n n ℂ) :
    (1 - p) • (LinearMap.id : MatrixMap n n) + p • ((1 / 2 : ℝ) • (dephasing U + dephasing V)) =
      (1 - p) • LinearMap.id + p • MatrixMap.ofKraus (coinInner U V) := by
  rw [ofKraus_coinInner]

end
end OLB
end Indefinite
