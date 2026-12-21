import ICO.SequentialIsometry
import ICO.MHIsometricHybrid

/-! Literal Kraus histories and pure dilations of the sequential isometry
protocol, with equality to its physical output map. -/
namespace ICO.SequentialPureSemantics
open Matrix QIT ICO.SequentialIsometry ICO.AllChannelDilation
open scoped BigOperators Matrix
noncomputable section
universe u
set_option maxHeartbeats 1800000
variable {A B O I : Type u} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq O]
  [Fintype I] [DecidableEq I]

def Environment {q : ℕ} (p : Protocol A B O q) (I : Type u) : Type u := by
  induction p with
  | @stop B O E _ _ _ _ _ _ post hpost => exact E
  | query pre hpre after ih => exact I×ih

instance environmentFintype {q : ℕ} (p : Protocol A B O q) : Fintype (Environment p I) := by
  induction p with
  | stop post hpost => assumption
  | query pre hpre after ih => exact @instFintypeProd I (Environment after I) _ ih

instance environmentDecidableEq {q : ℕ} (p : Protocol A B O q) : DecidableEq (Environment p I) := by
  induction p with
  | stop post hpost => assumption
  | query pre hpre after ih => exact @instDecidableEqProd I (Environment after I) _ ih

def kraus {q : ℕ} (p : Protocol A B O q) (U : I→CMatrix A) :
    Environment p I→Matrix O B ℂ := by
  induction p with
  | stop post hpost => exact erasedKraus post
  | @query B O M _ _ _ _ _ _ q pre hpre after ih =>
    exact fun e => ih e.2*Matrix.kronecker (U e.1) (1 : CMatrix M)*pre

theorem map_eq_kraus {q : ℕ} (p : Protocol A B O q) (U : I→CMatrix A) :
    p.map U=MatrixMap.ofKraus (kraus p U) := by
  induction p with
  | stop post hpost => rfl
  | @query B O M _ _ _ _ _ _ q pre hpre after ih =>
    change (after.map U).comp ((oracleMap U).comp (singleMap pre)) =
      MatrixMap.ofKraus (fun e : I×Environment after I =>
        kraus after U e.2*Matrix.kronecker (U e.1) (1 : CMatrix M)*pre)
    rw [ih]
    change ((MatrixMap.ofKraus (kraus after U)).comp (oracleMap U)).comp (singleMap pre)=_
    rw [oracleMap,MatrixMap.ofKraus_comp_ofKraus]
    exact (ofKraus_right_mul _ pre).symm

def pureMatrix {q : ℕ} (p : Protocol A B O q) (U : I→CMatrix A) :
    Matrix (O×Environment p I) B ℂ :=
  fun o b => kraus p U o.2 o.1 b

theorem pure_erasure {q : ℕ} (p : Protocol A B O q) (U : I→CMatrix A) (X : CMatrix B) :
    QIT.partialTraceB (pureMatrix p U*X*(pureMatrix p U).conjTranspose)=p.map U X := by
  rw [map_eq_kraus]
  ext o o'
  simp only [QIT.partialTraceB,MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,pureMatrix]

theorem right_mul_complete {X Y Z K : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype K]
    (L : K→Matrix Y X ℂ) (W : Matrix X Z ℂ)
    (hL : ∑ k, (L k).conjTranspose*L k=1) (hW : W.conjTranspose*W=1) :
    (∑ k, (L k*W).conjTranspose*(L k*W))=1 := by
  calc
    _ = W.conjTranspose*(∑ k, (L k).conjTranspose*L k)*W := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _ = _ := by rw [hL,Matrix.mul_one,hW]

theorem product_complete {X Y Z K J : Type u} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype K] [Fintype J]
    (L : J→Matrix Y X ℂ) (W : K→Matrix X Z ℂ)
    (hL : ∑ j, (L j).conjTranspose*L j=1) (hW : ∑ k, (W k).conjTranspose*W k=1) :
    (∑ kj : K×J, (L kj.2*W kj.1).conjTranspose*(L kj.2*W kj.1))=1 := by
  simp only [Fintype.sum_prod_type]
  have he (k : K) : (∑ j, (L j*W k).conjTranspose*(L j*W k))=
      (W k).conjTranspose*(∑ j, (L j).conjTranspose*L j)*W k := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  simp_rw [he,hL,Matrix.mul_one]
  exact hW

theorem erased_complete {E : Type u} [Fintype E] [DecidableEq E]
    (post : Matrix (O×E) B ℂ) (hpost : post.conjTranspose*post=1) :
    (∑ e, (erasedKraus post e).conjTranspose*erasedKraus post e)=1 := by
  ext b c
  have hh := congrArg (fun M : CMatrix B => M b c) hpost
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,erasedKraus]
  rw [Finset.sum_comm]
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type] using hh

theorem kraus_complete {q : ℕ} (p : Protocol A B O q) (U : I→CMatrix A)
    (hU : ∑ i, (U i).conjTranspose*U i=1) :
    (∑ e, (kraus p U e).conjTranspose*kraus p U e)=1 := by
  induction p with
  | stop post hpost => exact erased_complete post hpost
  | @query B O M _ _ _ _ _ _ q pre hpre after ih =>
    have ho : (∑ i, (Matrix.kronecker (U i) (1 : CMatrix M)).conjTranspose*
        Matrix.kronecker (U i) (1 : CMatrix M))=1 := oracle_complete U hU
    have hp : (∑ e : I×Environment after I,
        (kraus after U e.2*Matrix.kronecker (U e.1) (1 : CMatrix M)).conjTranspose*
        (kraus after U e.2*Matrix.kronecker (U e.1) (1 : CMatrix M)))=1 :=
      product_complete (kraus after U) (fun i => Matrix.kronecker (U i) (1 : CMatrix M)) ih ho
    exact right_mul_complete
      (fun e : I×Environment after I => kraus after U e.2*Matrix.kronecker (U e.1) (1 : CMatrix M))
      pre hp hpre

theorem pure_gram {q : ℕ} (p : Protocol A B O q) (U : I→CMatrix A) :
    (pureMatrix p U).conjTranspose*pureMatrix p U=
      ∑ e, (kraus p U e).conjTranspose*kraus p U e := by
  ext b c
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,pureMatrix,Fintype.sum_prod_type,
    Matrix.sum_apply]
  exact Finset.sum_comm

theorem pure_isometry {q : ℕ} (p : Protocol A B O q) (U : I→CMatrix A)
    (hU : ∑ i, (U i).conjTranspose*U i=1) :
    (pureMatrix p U).conjTranspose*pureMatrix p U=1 := by
  rw [pure_gram]
  exact kraus_complete p U hU

#print axioms map_eq_kraus
#print axioms pure_erasure
#print axioms pure_isometry
end
end ICO.SequentialPureSemantics
