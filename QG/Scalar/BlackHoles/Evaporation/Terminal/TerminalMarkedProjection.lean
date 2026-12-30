import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShiftProjection
import QG.Boson.Shear
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Operator.Extend

/-! Volume V, `sp:V:det`. Marked cubic projections from one-leg contractions. -/

noncomputable section

open InnerProductSpace UniformSpace
open scoped BigOperators Classical InnerProductSpace TensorProduct

namespace QG.Scalar.Evaporation.TerminalMarkedProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Tensor2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Completion (E ⊗[ℝ] E)

abbrev Tensor3 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Completion (E ⊗[ℝ] (E ⊗[ℝ] E))

def pure2 (x y : E) : Tensor2 E := (x ⊗ₜ[ℝ] y : E ⊗[ℝ] E)

def pure3 (x y z : E) : Tensor3 E :=
  (x ⊗ₜ[ℝ] (y ⊗ₜ[ℝ] z) : E ⊗[ℝ] (E ⊗[ℝ] E))

private def extendCompletion {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace ℝ U] [NormedSpace ℝ V] (L : U →L[ℝ] V) :
    Completion U →L[ℝ] Completion V :=
  ((Completion.toComplL : V →L[ℝ] Completion V) ∘L L).extend Completion.toComplL

@[simp] private theorem extendCompletion_coe {U V : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedSpace ℝ U] [NormedSpace ℝ V]
    (L : U →L[ℝ] V) (u : U) :
    extendCompletion L (u : Completion U) = (L u : Completion V) :=
  ContinuousLinearMap.extend_eq _ Completion.denseRange_coe
    (Completion.isUniformInducing_coe U) u

private theorem extendCompletion_norm {U V : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedSpace ℝ U] [NormedSpace ℝ V]
    (L : U →L[ℝ] V) : ‖extendCompletion L‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
  intro u
  refine Completion.induction_on u (isClosed_le (by fun_prop) (by fun_prop)) fun x => ?_
  rw [extendCompletion_coe, Completion.norm_coe, Completion.norm_coe]
  exact L.le_opNorm x

def map2 (A B : E →L[ℝ] E) : Tensor2 E →L[ℝ] Tensor2 E :=
  extendCompletion (TensorProduct.mapL A B)

def map3 (A B C : E →L[ℝ] E) : Tensor3 E →L[ℝ] Tensor3 E :=
  extendCompletion (TensorProduct.mapL A (TensorProduct.mapL B C))

theorem map2_norm_le (A B : E →L[ℝ] E) : ‖map2 A B‖ ≤ ‖A‖ * ‖B‖ :=
  (extendCompletion_norm _).trans (TensorProduct.norm_mapL_le _ _)

theorem map3_norm_le (A B C : E →L[ℝ] E) : ‖map3 A B C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := by
  calc
    _ ≤ ‖TensorProduct.mapL A (TensorProduct.mapL B C)‖ := extendCompletion_norm _
    _ ≤ ‖A‖ * ‖TensorProduct.mapL B C‖ := TensorProduct.norm_mapL_le _ _
    _ ≤ ‖A‖ * (‖B‖ * ‖C‖) :=
      mul_le_mul_of_nonneg_left (TensorProduct.norm_mapL_le _ _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

@[simp] theorem map2_pure (A B : E →L[ℝ] E) (x y : E) :
    map2 A B (pure2 x y) = pure2 (A x) (B y) := by
  simp only [map2, pure2, extendCompletion_coe, TensorProduct.mapL_tmul]

@[simp] theorem map3_pure (A B C : E →L[ℝ] E) (x y z : E) :
    map3 A B C (pure3 x y z) = pure3 (A x) (B y) (C z) := by
  simp only [map3, pure3, extendCompletion_coe, TensorProduct.mapL_tmul]

/-- Pairing a completed tensor with a simple tensor. -/
def eval (T : Tensor3 E) (x y z : E) : ℝ := ⟪T, pure3 x y z⟫_ℝ

private def insert (x : E) : Tensor2 E →L[ℝ] Tensor3 E :=
  extendCompletion (TensorProduct.mkL ℝ E (E ⊗[ℝ] E) x)

private theorem insert_norm (x : E) (K : Tensor2 E) :
    ‖insert x K‖ = ‖x‖ * ‖K‖ := by
  refine Completion.induction_on K (isClosed_eq (by fun_prop) (by fun_prop)) fun z => ?_
  rw [insert, extendCompletion_coe, Completion.norm_coe, Completion.norm_coe,
    TensorProduct.mkL_apply_apply, TensorProduct.norm_tmul]

private theorem eval_insert (x y z w : E) (K : Tensor2 E) :
    eval (insert x K) y z w = ⟪x, y⟫_ℝ * ⟪K, pure2 z w⟫_ℝ := by
  unfold eval
  exact Completion.induction_on K
    (isClosed_eq (Continuous.inner (𝕜 := ℝ) (insert x).continuous continuous_const)
      (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)))
    (fun u => by
      rw [insert, extendCompletion_coe, TensorProduct.mkL_apply_apply, pure3, pure2]
      rw [Completion.inner_coe (𝕜 := ℝ) (x ⊗ₜ[ℝ] u) (y ⊗ₜ[ℝ] (z ⊗ₜ[ℝ] w)),
        Completion.inner_coe (𝕜 := ℝ) u (z ⊗ₜ[ℝ] w), TensorProduct.inner_tmul])

private theorem eval_add (T U : Tensor3 E) (x y z : E) :
    eval (T + U) x y z = eval T x y z + eval U x y z :=
  inner_add_left (𝕜 := ℝ) T U (pure3 x y z)

private theorem eval_sub (T U : Tensor3 E) (x y z : E) :
    eval (T - U) x y z = eval T x y z - eval U x y z :=
  inner_sub_left (𝕜 := ℝ) T U (pure3 x y z)

private theorem eval_sum {ι : Type*} [Fintype ι] (T : ι → Tensor3 E) (x y z : E) :
    eval (∑ i, T i) x y z = ∑ i, eval (T i) x y z :=
  sum_inner (𝕜 := ℝ) Finset.univ T (pure3 x y z)

private theorem tensor3_induction {p : Tensor3 E → Prop}
    (hClosed : IsClosed {T | p T}) (hAdd : ∀ T U, p T → p U → p (T + U))
    (hPure : ∀ x y z : E, p (pure3 x y z)) (T : Tensor3 E) : p T := by
  refine Completion.induction_on T hClosed fun t => ?_
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [Completion.coe_add]
    exact hAdd _ _ ha hb
  | tmul x u =>
    induction u using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [TensorProduct.tmul_add, Completion.coe_add]
      exact hAdd _ _ ha hb
    | tmul y z => exact hPure x y z

/-- Simple three-tensor tests determine a completed tensor. -/
theorem ext_eval {T U : Tensor3 E} (h : ∀ x y z : E, eval T x y z = eval U x y z) :
    T = U := by
  apply ext_inner_right ℝ
  intro v
  have hClosed : IsClosed {w : Tensor3 E | ⟪T, w⟫_ℝ = ⟪U, w⟫_ℝ} :=
    isClosed_eq (Continuous.inner (𝕜 := ℝ) (continuous_const (y := T)) continuous_id)
      (Continuous.inner (𝕜 := ℝ) (continuous_const (y := U)) continuous_id)
  refine tensor3_induction hClosed ?_ h v
  intro a b ha hb
  rw [inner_add_right (𝕜 := ℝ) T a b, inner_add_right (𝕜 := ℝ) U a b, ha, hb]

private def swap12Raw : (E ⊗[ℝ] (E ⊗[ℝ] E)) →L[ℝ] (E ⊗[ℝ] (E ⊗[ℝ] E)) :=
  let a := TensorProduct.assocIsometry ℝ E E E
  a.toLinearIsometry.toContinuousLinearMap ∘L
    TensorProduct.mapL (TensorProduct.commIsometry ℝ E E).toLinearIsometry.toContinuousLinearMap
      (ContinuousLinearMap.id ℝ E) ∘L a.symm.toLinearIsometry.toContinuousLinearMap

private def swap23Raw : (E ⊗[ℝ] (E ⊗[ℝ] E)) →L[ℝ] (E ⊗[ℝ] (E ⊗[ℝ] E)) :=
  TensorProduct.mapL (ContinuousLinearMap.id ℝ E)
    (TensorProduct.commIsometry ℝ E E).toLinearIsometry.toContinuousLinearMap

private def swap12 : Tensor3 E →L[ℝ] Tensor3 E := extendCompletion swap12Raw
private def swap23 : Tensor3 E →L[ℝ] Tensor3 E := extendCompletion swap23Raw

private theorem swap12Raw_pure (x y z : E) :
    swap12Raw (x ⊗ₜ[ℝ] (y ⊗ₜ[ℝ] z)) = y ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] z) := by
  simp [swap12Raw, ← TensorProduct.assoc_tmul]

private theorem swap23Raw_pure (x y z : E) :
    swap23Raw (x ⊗ₜ[ℝ] (y ⊗ₜ[ℝ] z)) = x ⊗ₜ[ℝ] (z ⊗ₜ[ℝ] y) := by
  simp [swap23Raw]

private theorem swap12_norm_le : ‖swap12 (E := E)‖ ≤ 1 := by
  apply (extendCompletion_norm _).trans
  unfold swap12Raw
  have h1 := (TensorProduct.assocIsometry ℝ E E E).toLinearIsometry.norm_toContinuousLinearMap_le
  have h2 := (TensorProduct.assocIsometry ℝ E E E).symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have h3 := (TensorProduct.commIsometry ℝ E E).toLinearIsometry.norm_toContinuousLinearMap_le
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by
      refine Bound.mul_le_one h1 ?_ (.inl (norm_nonneg _))
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (Bound.mul_le_one ((TensorProduct.norm_mapL_le _ _).trans
          (Bound.mul_le_one h3 ContinuousLinearMap.norm_id_le (.inl (norm_nonneg _))))
          h2 (.inl (norm_nonneg _))))

private theorem swap23_norm_le : ‖swap23 (E := E)‖ ≤ 1 := by
  apply (extendCompletion_norm _).trans
  apply (TensorProduct.norm_mapL_le _ _).trans
  exact Bound.mul_le_one ContinuousLinearMap.norm_id_le
    (TensorProduct.commIsometry ℝ E E).toLinearIsometry.norm_toContinuousLinearMap_le
    (.inl (norm_nonneg _))

private theorem transfer_eval (A : Tensor3 E →L[ℝ] Tensor3 E) (T : Tensor3 E)
    (x y z x' y' z' : E)
    (h : ∀ a b c : E, eval (A (pure3 a b c)) x y z = eval (pure3 a b c) x' y' z') :
    eval (A T) x y z = eval T x' y' z' := by
  have hClosed : IsClosed {U : Tensor3 E | eval (A U) x y z = eval U x' y' z'} := by
    unfold eval
    exact isClosed_eq (Continuous.inner (𝕜 := ℝ) A.continuous (continuous_const (y := pure3 x y z)))
      (Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const (y := pure3 x' y' z')))
  refine tensor3_induction hClosed ?_ h T
  intro a b ha hb
  rw [map_add, eval_add, eval_add, ha, hb]

private theorem eval_pure (x y z a b c : E) :
    eval (pure3 x y z) a b c = ⟪x, a⟫_ℝ * (⟪y, b⟫_ℝ * ⟪z, c⟫_ℝ) := by
  calc
    _ = ⟪x ⊗ₜ[ℝ] (y ⊗ₜ[ℝ] z), a ⊗ₜ[ℝ] (b ⊗ₜ[ℝ] c)⟫_ℝ :=
      Completion.inner_coe (𝕜 := ℝ) (x ⊗ₜ[ℝ] (y ⊗ₜ[ℝ] z)) (a ⊗ₜ[ℝ] (b ⊗ₜ[ℝ] c))
    _ = _ := by rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul]

private theorem eval_swap12 (T : Tensor3 E) (x y z : E) :
    eval (swap12 T) x y z = eval T y x z := by
  apply transfer_eval
  intro a b c
  have h : swap12 (pure3 a b c) = pure3 b a c := by
    simp only [swap12, pure3, extendCompletion_coe, swap12Raw_pure]
  rw [h, eval_pure, eval_pure]
  ring

private theorem eval_swap23 (T : Tensor3 E) (x y z : E) :
    eval (swap23 T) x y z = eval T x z y := by
  apply transfer_eval
  intro a b c
  have h : swap23 (pure3 a b c) = pure3 a c b := by
    simp only [swap23, pure3, extendCompletion_coe, swap23Raw_pure]
  rw [h, eval_pure, eval_pure]
  ring

/-- A completed marked tensor has square-summable ordered Wick coefficients
in every orthonormal list, including a countable white basis. -/
theorem wick_coefficients_sq_summable {ι : Type*} (b : ι → E) (hb : Orthonormal ℝ b)
    (T : Tensor3 E) :
    Summable (fun i : ι × ι × ι => eval T (b i.1) (b i.2.1) (b i.2.2) ^ 2) ∧
      (∑' i : ι × ι × ι, eval T (b i.1) (b i.2.1) (b i.2.2) ^ 2) ≤ ‖T‖ ^ 2 := by
  let v (i : ι × ι × ι) := pure3 (b i.1) (b i.2.1) (b i.2.2)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change eval (v i) (b j.1) (b j.2.1) (b j.2.2) = _
    rw [eval_pure]
    simp only [orthonormal_iff_ite.mp hb, Prod.ext_iff]
    by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2.1 = j.2.1 <;>
      by_cases h₃ : i.2.2 = j.2.2 <;> simp [h₁, h₂, h₃]
  have hEntry (i : ι × ι × ι) :
      ‖⟪v i, T⟫_ℝ‖ ^ 2 = eval T (b i.1) (b i.2.1) (b i.2.2) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    exact congrArg (fun x : ℝ => x ^ 2) (real_inner_comm T (v i))
  exact ⟨by simpa only [hEntry] using hv.inner_products_summable T,
    by simpa only [hEntry] using hv.tsum_inner_products_le T⟩

variable [CompleteSpace E]

theorem eval_map3 (A B C : E →L[ℝ] E) (T : Tensor3 E) (x y z : E) :
    eval (map3 A B C T) x y z = eval T (A.adjoint x) (B.adjoint y) (C.adjoint z) := by
  apply transfer_eval
  intro a b c
  simp only [map3_pure, eval_pure, ContinuousLinearMap.adjoint_inner_right]

/-- A cubic form with represented one-leg contractions. Its uncontracted
coefficients need not define a vector of the completed triple tensor product. -/
structure OneLeg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  cubic : QG.Boson.RealTrilinear E
  kernel : E → Tensor2 E
  kernel_eq : ∀ x y z, ⟪kernel x, pure2 y z⟫_ℝ = cubic x y z
  swap₁ : ∀ x y z, cubic x y z = cubic y x z
  swap₂ : ∀ x y z, cubic x y z = cubic x z y

/-- Apply the tensor construction to the installed cut shear after supplying
its represented one-leg kernels. -/
def OneLeg.ofShear {c : QG.ScalarModel.Constants} (A : QG.Boson.Shear c)
    (kernel : QG.Boson.realFrameSpace → Tensor2 QG.Boson.realFrameSpace)
    (h : ∀ x y z, ⟪kernel x, pure2 y z⟫_ℝ = A.A x y z) :
    OneLeg ↥QG.Boson.realFrameSpace :=
  ⟨A.A, kernel, h, A.swap₁, A.swap₂⟩

variable (K : OneLeg E)

private def rankOneTensor (u v : E) : Tensor3 E := insert u (K.kernel v)

private theorem eval_rankOneTensor (u v x y z : E) :
    eval (rankOneTensor K u v) x y z = K.cubic ((rankOne ℝ u v).adjoint x) y z := by
  rw [rankOneTensor, eval_insert, K.kernel_eq, adjoint_rankOne, rankOne_apply, map_smul,
    smul_apply, smul_apply, smul_eq_mul, real_inner_comm]

section Finite

variable {ι : Type*} [Fintype ι]

/-- The tensor after inserting one finite rank operator and two bounded
operators. The cyclic placements are obtained by tensor-slot permutations. -/
def firstMarked (u v : ι → E) : Tensor3 E := ∑ i, rankOneTensor K (u i) (v i)

private theorem eval_firstMarked (u v : ι → E) (D : E →L[ℝ] E)
    (hD : D = ∑ i, rankOne ℝ (u i) (v i)) (x y z : E) :
    eval (firstMarked K u v) x y z = K.cubic (D.adjoint x) y z := by
  simp only [firstMarked, eval_sum, eval_rankOneTensor, hD, map_sum,
    FunLike.coe_sum, Finset.sum_apply]

omit [CompleteSpace E] in
private theorem firstMarked_norm (u v : ι → E) :
    ‖firstMarked K u v‖ ≤ ∑ i, ‖u i‖ * ‖K.kernel (v i)‖ := by
  simpa only [firstMarked, rankOneTensor, insert_norm] using
    norm_sum_le Finset.univ (fun i => rankOneTensor K (u i) (v i))

def complement (P : E →L[ℝ] E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P

/-- The sum of the three terms in which the first marked slot is specified.
Its coefficients are \(B_3 - (I-P)^{\otimes3}B_3\). -/
def marked (P : E →L[ℝ] E) (u v : ι → E) : Tensor3 E :=
  let T := firstMarked K u v
  let I := ContinuousLinearMap.id ℝ E
  let C := complement P
  T + map3 C I I (swap12 T) + map3 C C I (swap23 (swap12 T))

omit [CompleteSpace E] in
private theorem compl_apply (P : E →L[ℝ] E) (x : E) : complement P x = x - P x := rfl

private theorem compl_adjoint (P : E →L[ℝ] E) : (complement P).adjoint = complement P.adjoint := by
  simp only [complement, map_sub, ContinuousLinearMap.adjoint_id]

theorem eval_marked (P : E →L[ℝ] E) (u v : ι → E)
    (hP : P = ∑ i, rankOne ℝ (u i) (v i)) (x y z : E) :
    eval (marked K P u v) x y z = K.cubic x y z -
      K.cubic ((complement P).adjoint x) ((complement P).adjoint y) ((complement P).adjoint z) := by
  simp only [marked, eval_add, eval_map3, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, eval_swap12, eval_swap23, eval_firstMarked K u v P hP]
  let C := (complement P).adjoint
  have hx : P.adjoint x = x - C x := by dsimp only [C]; rw [compl_adjoint, compl_apply, sub_sub_cancel]
  have hy : P.adjoint y = y - C y := by dsimp only [C]; rw [compl_adjoint, compl_apply, sub_sub_cancel]
  have hz : P.adjoint z = z - C z := by dsimp only [C]; rw [compl_adjoint, compl_apply, sub_sub_cancel]
  rw [K.swap₁ (P.adjoint y) (C x) z, K.swap₁ (P.adjoint z) (C x) (C y),
    K.swap₂ (C x) (P.adjoint z) (C y), hx, hy, hz]
  simp only [map_sub, sub_apply]
  abel

def telescope (P₀ P₁ : E →L[ℝ] E) (u v : ι → E) : Tensor3 E :=
  let T := firstMarked K u v
  let I := ContinuousLinearMap.id ℝ E
  let C₀ := complement P₀
  let C₁ := complement P₁
  map3 I C₀ C₀ T + map3 C₁ I C₀ (swap12 T) + map3 C₁ C₁ I (swap23 (swap12 T))

private theorem eval_telescope (P₀ P₁ : E →L[ℝ] E) (u v : ι → E)
    (hD : P₁ - P₀ = ∑ i, rankOne ℝ (u i) (v i)) (x y z : E) :
    eval (telescope K P₀ P₁ u v) x y z =
      K.cubic ((complement P₀).adjoint x) ((complement P₀).adjoint y) ((complement P₀).adjoint z) -
      K.cubic ((complement P₁).adjoint x) ((complement P₁).adjoint y) ((complement P₁).adjoint z) := by
  simp only [telescope, eval_add, eval_map3, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, eval_swap12, eval_swap23,
    eval_firstMarked K u v (P₁ - P₀) hD]
  let C₀ := (complement P₀).adjoint
  let C₁ := (complement P₁).adjoint
  have hChange (t : E) : (P₁ - P₀).adjoint t = C₀ t - C₁ t := by
    dsimp only [C₀, C₁]
    rw [map_sub, sub_apply, compl_adjoint, compl_adjoint, compl_apply, compl_apply]
    abel
  rw [K.swap₁ ((P₁ - P₀).adjoint y) (C₁ x) (C₀ z),
    K.swap₁ ((P₁ - P₀).adjoint z) (C₁ x) (C₁ y),
    K.swap₂ (C₁ x) ((P₁ - P₀).adjoint z) (C₁ y), hChange, hChange, hChange]
  simp only [map_sub, sub_apply]
  abel

omit [CompleteSpace E] in
private theorem map3_apply_norm_le (A B C : E →L[ℝ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hC : ‖C‖ ≤ 1) (T : Tensor3 E) : ‖map3 A B C T‖ ≤ ‖T‖ := by
  have h : ‖map3 A B C‖ ≤ 1 :=
    (map3_norm_le A B C).trans
      (Bound.mul_le_one (Bound.mul_le_one hA hB (.inl (norm_nonneg _))) hC
        (.inl (by positivity)))
  exact ((map3 A B C).le_opNorm T).trans (mul_le_of_le_one_left (norm_nonneg _) h)

omit [CompleteSpace E] in
private theorem telescope_norm (P₀ P₁ : E →L[ℝ] E) (u v : ι → E)
    (h₀ : ‖complement P₀‖ ≤ 1) (h₁ : ‖complement P₁‖ ≤ 1) :
    ‖telescope K P₀ P₁ u v‖ ≤ 3 * (∑ i, ‖u i‖ * ‖K.kernel (v i)‖) := by
  let T := firstMarked K u v
  let I := ContinuousLinearMap.id ℝ E
  let C₀ := complement P₀
  let C₁ := complement P₁
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hSwap (T : Tensor3 E) : ‖swap12 T‖ ≤ ‖T‖ :=
    (swap12.le_opNorm T).trans (mul_le_of_le_one_left (norm_nonneg _) swap12_norm_le)
  have hSwap' (T : Tensor3 E) : ‖swap23 T‖ ≤ ‖T‖ :=
    (swap23.le_opNorm T).trans (mul_le_of_le_one_left (norm_nonneg _) swap23_norm_le)
  have hFirst := map3_apply_norm_le I C₀ C₀ hI h₀ h₀ T
  have hSecond := (map3_apply_norm_le C₁ I C₀ h₁ hI h₀ _).trans (hSwap T)
  have hThird := (map3_apply_norm_le C₁ C₁ I h₁ h₁ hI _).trans
    ((hSwap' (swap12 T)).trans (hSwap T))
  have hT : ‖T‖ ≤ ∑ i, ‖u i‖ * ‖K.kernel (v i)‖ := firstMarked_norm K u v
  change ‖map3 I C₀ C₀ T + map3 C₁ I C₀ (swap12 T) +
    map3 C₁ C₁ I (swap23 (swap12 T))‖ ≤ _
  calc
    _ ≤ (‖map3 I C₀ C₀ T‖ + ‖map3 C₁ I C₀ (swap12 T)‖) +
        ‖map3 C₁ C₁ I (swap23 (swap12 T))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ (‖T‖ + ‖T‖) + ‖T‖ := add_le_add (add_le_add hFirst hSecond) hThird
    _ ≤ _ := by linarith only [hT]

end Finite

/-- Exact three-slot expansion and tensor norm bound for the replacement of a
finite projection. The bound uses one contraction for each input rank-one leg. -/
theorem marked_sub {ι₀ ι₁ κ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype κ]
    (P₀ P₁ : E →L[ℝ] E) (u₀ v₀ : ι₀ → E) (u₁ v₁ : ι₁ → E) (u v : κ → E)
    (hP₀ : P₀ = ∑ i, rankOne ℝ (u₀ i) (v₀ i))
    (hP₁ : P₁ = ∑ i, rankOne ℝ (u₁ i) (v₁ i))
    (hD : P₁ - P₀ = ∑ i, rankOne ℝ (u i) (v i))
    (h₀ : ‖complement P₀‖ ≤ 1) (h₁ : ‖complement P₁‖ ≤ 1) :
    marked K P₁ u₁ v₁ - marked K P₀ u₀ v₀ = telescope K P₀ P₁ u v ∧
    ‖marked K P₁ u₁ v₁ - marked K P₀ u₀ v₀‖ ≤
      3 * (∑ i, ‖u i‖ * ‖K.kernel (v i)‖) := by
  have hExpansion : marked K P₁ u₁ v₁ - marked K P₀ u₀ v₀ = telescope K P₀ P₁ u v := by
    apply ext_eval
    intro x y z
    rw [eval_sub, eval_marked K P₁ u₁ v₁ hP₁, eval_marked K P₀ u₀ v₀ hP₀,
      eval_telescope K P₀ P₁ u v hD]
    abel
  refine ⟨hExpansion, ?_⟩
  rw [hExpansion]
  exact telescope_norm K P₀ P₁ u v h₀ h₁

theorem map3_projection_laws (Q : E →L[ℝ] E) (hQ : IsStarProjection Q) :
    (map3 Q Q Q ∘L map3 Q Q Q = map3 Q Q Q) ∧
      (∀ T U : Tensor3 E, ⟪map3 Q Q Q T, U⟫_ℝ = ⟪T, map3 Q Q Q U⟫_ℝ) := by
  have hAdj : Q.adjoint = Q := hQ.isSelfAdjoint.star_eq
  have hIdem (x : E) : Q (Q x) = Q x := DFunLike.congr_fun hQ.isIdempotentElem x
  constructor
  · apply DFunLike.ext
    intro T
    apply ext_eval
    intro x y z
    change eval (map3 Q Q Q (map3 Q Q Q T)) x y z = eval (map3 Q Q Q T) x y z
    simp only [eval_map3, hAdj, hIdem]
  · intro T U
    let M := map3 Q Q Q
    have hClosed : IsClosed {V : Tensor3 E | ⟪M T, V⟫_ℝ = ⟪T, M V⟫_ℝ} :=
      isClosed_eq (Continuous.inner (𝕜 := ℝ) (continuous_const (y := M T)) continuous_id)
        (Continuous.inner (𝕜 := ℝ) (continuous_const (y := T)) M.continuous)
    refine tensor3_induction hClosed ?_ ?_ U
    · intro V W hV hW
      rw [map_add, inner_add_right (𝕜 := ℝ) (M T) V W,
        inner_add_right (𝕜 := ℝ) T (M V) (M W), hV, hW]
    · intro x y z
      change eval (map3 Q Q Q T) x y z = ⟪T, map3 Q Q Q (pure3 x y z)⟫_ℝ
      rw [eval_map3, hAdj, map3_pure]
      rfl

/-- Orthogonal projection onto the complement of the shell's three-fold
tensor subspace. -/
def shellError (Q : E →L[ℝ] E) : Tensor3 E →L[ℝ] Tensor3 E :=
  ContinuousLinearMap.id ℝ _ - map3 Q Q Q

theorem shellError_norm_le (Q : E →L[ℝ] E) (hQ : IsStarProjection Q) :
    ‖shellError Q‖ ≤ 1 := by
  let M := map3 Q Q Q
  obtain ⟨hId, hSymm⟩ := map3_projection_laws Q hQ
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  have hIdT : M (M T) = M T := DFunLike.congr_fun hId T
  have hOrth : ⟪M T, T - M T⟫_ℝ = 0 := by
    calc
      _ = ⟪M (M T), T - M T⟫_ℝ := congrArg (fun U => inner ℝ U (T - M T)) hIdT.symm
      _ = ⟪M T, M (T - M T)⟫_ℝ := hSymm (M T) (T - M T)
      _ = 0 := by
        rw [map_sub, hIdT, sub_self]
        exact inner_zero_right (𝕜 := ℝ) (M T)
  have hSq := norm_add_sq_real (M T) (T - M T)
  rw [hOrth, mul_zero, add_zero] at hSq
  have hSum : M T + (T - M T) = T := by abel
  rw [hSum] at hSq
  change ‖T - M T‖ ≤ 1 * ‖T‖
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [hSq, sq_nonneg ‖M T‖]

/-- The shell error of the corrected tensor is bounded by the uncut shell
error plus the exact projection-replacement cost. -/
theorem corrected_shell_error {ι₀ ι₁ κ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype κ]
    (P₀ P₁ Q : E →L[ℝ] E) (hQ : IsStarProjection Q)
    (u₀ v₀ : ι₀ → E) (u₁ v₁ : ι₁ → E) (u v : κ → E)
    (hP₀ : P₀ = ∑ i, rankOne ℝ (u₀ i) (v₀ i))
    (hP₁ : P₁ = ∑ i, rankOne ℝ (u₁ i) (v₁ i))
    (hD : P₁ - P₀ = ∑ i, rankOne ℝ (u i) (v i))
    (h₀ : ‖complement P₀‖ ≤ 1) (h₁ : ‖complement P₁‖ ≤ 1) :
    ‖shellError Q (marked K P₁ u₁ v₁)‖ ≤
      ‖shellError Q (marked K P₀ u₀ v₀)‖ +
        3 * (∑ i, ‖u i‖ * ‖K.kernel (v i)‖) := by
  let T₀ := marked K P₀ u₀ v₀
  let T₁ := marked K P₁ u₁ v₁
  have hDiff := (marked_sub K P₀ P₁ u₀ v₀ u₁ v₁ u v hP₀ hP₁ hD h₀ h₁).2
  have hContract : ‖shellError Q (T₁ - T₀)‖ ≤ ‖T₁ - T₀‖ :=
    ((shellError Q).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (shellError_norm_le Q hQ))
  calc
    ‖shellError Q T₁‖ = ‖shellError Q T₀ + shellError Q (T₁ - T₀)‖ := by
      rw [← map_add]
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (le_refl _) (hContract.trans hDiff))

section ShiftLists

open TerminalShiftProjection

variable {ι : Type*} [Fintype ι]

/-- An orthonormal row of the actual finite shift span. -/
def shiftBasisRow (f : ι → E) (i : Fin (Module.finrank ℝ (shiftSpan f))) : E :=
  (stdOrthonormalBasis ℝ (shiftSpan f) i : E)

omit [CompleteSpace E] in
theorem projection_eq_sum_rankOne (f : ι → E) :
    projection f = ∑ i, rankOne ℝ (shiftBasisRow f i) (shiftBasisRow f i) :=
  (stdOrthonormalBasis ℝ (shiftSpan f)).starProjection_eq_sum_rankOne

/-- The marked tensor of the actual orthogonal projection of a shift list. -/
def markedShift (f : ι → E) : Tensor3 E :=
  marked K (projection f) (shiftBasisRow f) (shiftBasisRow f)

theorem eval_markedShift (f : ι → E) (x y z : E) :
    eval (markedShift K f) x y z = K.cubic x y z -
      K.cubic (complement (projection f) x) (complement (projection f) y)
        (complement (projection f) z) := by
  have hSelf : (projection f).adjoint = projection f :=
    (isSelfAdjoint_starProjection (shiftSpan f)).star_eq
  simp only [markedShift, eval_marked K _ _ _ (projection_eq_sum_rankOne f),
    compl_adjoint, hSelf]

omit [CompleteSpace E] in
private theorem complement_projection_norm_le (f : ι → E) : ‖complement (projection f)‖ ≤ 1 := by
  rw [complement, projection, ← Submodule.starProjection_orthogonal]
  exact Submodule.starProjection_norm_le _

/-- The checked finite rank-one certificate pays for the change of the marked
cubic with only a uniform norm bound on its one-leg contractions. -/
theorem markedShift_sub_le (f g : ι → E) {op budget M : ℝ}
    (hProjection : ProjectionDifferenceBound f g op budget) (hM : 0 ≤ M)
    (hKernel : ∀ v, ‖K.kernel v‖ ≤ M * ‖v‖) :
    ‖markedShift K g - markedShift K f‖ ≤ 3 * M * budget := by
  obtain ⟨_, u, v, s, t, hD, hCost⟩ := hProjection
  let r : ι ⊕ ι → E := Sum.elim u s
  let w : ι ⊕ ι → E := Sum.elim v t
  have hRank : projection g - projection f = ∑ i, rankOne ℝ (r i) (w i) := by
    simpa only [r, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hD
  have hSum : (∑ i, ‖r i‖ * ‖w i‖) ≤ budget := by
    simpa only [r, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib] using hCost
  have hMarked := (marked_sub K (projection f) (projection g) (shiftBasisRow f)
    (shiftBasisRow f) (shiftBasisRow g) (shiftBasisRow g) r w
    (projection_eq_sum_rankOne f) (projection_eq_sum_rankOne g) hRank
    (complement_projection_norm_le f) (complement_projection_norm_le g)).2
  have hContractionCost : (∑ i, ‖r i‖ * ‖K.kernel (w i)‖) ≤ M * budget := by
    calc
      _ ≤ ∑ i, ‖r i‖ * (M * ‖w i‖) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hKernel _) (norm_nonneg _)
      _ = M * ∑ i, ‖r i‖ * ‖w i‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum hM
  exact hMarked.trans ((mul_le_mul_of_nonneg_left hContractionCost (by norm_num)).trans_eq
    (mul_assoc _ _ _).symm)

/-- The shell estimate for actual white shift projections. Its geometric input
is the uncut shell leakage. Its kernel input is a Hilbert norm bound on the
represented one-leg contractions of the original cubic. -/
theorem markedShift_shell_le (f g : ι → E) (Q : E →L[ℝ] E) (hQ : IsStarProjection Q)
    {op budget M leakage : ℝ}
    (hProjection : ProjectionDifferenceBound f g op budget) (hM : 0 ≤ M)
    (hKernel : ∀ v, ‖K.kernel v‖ ≤ M * ‖v‖)
    (hLocal : ‖shellError Q (markedShift K f)‖ ≤ leakage) :
    ‖shellError Q (markedShift K g)‖ ≤ leakage + 3 * M * budget := by
  let T₀ := markedShift K f
  let T₁ := markedShift K g
  have hDiff : ‖T₁ - T₀‖ ≤ 3 * M * budget := markedShift_sub_le K f g hProjection hM hKernel
  have hContract : ‖shellError Q (T₁ - T₀)‖ ≤ ‖T₁ - T₀‖ :=
    ((shellError Q).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (shellError_norm_le Q hQ))
  calc
    ‖shellError Q T₁‖ = ‖shellError Q T₀ + shellError Q (T₁ - T₀)‖ := by
      rw [← map_add]
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hLocal (hContract.trans hDiff))

end ShiftLists

end QG.Scalar.Evaporation.TerminalMarkedProjection
