import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalMarkedProjection

/-! Volume V, `sp:V:det`. Reconstruction of the physical one-leg shear kernel. -/

noncomputable section

open InnerProductSpace UniformSpace
open scoped BigOperators Classical ENNReal InnerProductSpace TensorProduct

namespace QG.Scalar.Evaporation.TerminalMarkedKernel

open TerminalMarkedProjection
open QG.Boson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def pure2Right (x : E) : E →L[ℝ] Tensor2 E :=
  (Completion.toComplL : (E ⊗[ℝ] E) →L[ℝ] Tensor2 E) ∘L TensorProduct.mkL ℝ E E x

private def pure2Left (y : E) : E →L[ℝ] Tensor2 E :=
  (Completion.toComplL : (E ⊗[ℝ] E) →L[ℝ] Tensor2 E) ∘L (TensorProduct.mkL ℝ E E).flip y

private def pairRight (T : Tensor2 E) (x : E) : E →L[ℝ] ℝ :=
  innerSL ℝ T ∘L pure2Right x

private def pairLeft (T : Tensor2 E) (y : E) : E →L[ℝ] ℝ :=
  innerSL ℝ T ∘L pure2Left y

private theorem pairRight_apply (T : Tensor2 E) (x y : E) :
    pairRight T x y = ⟪T, pure2 x y⟫_ℝ := rfl

private theorem pairLeft_apply (T : Tensor2 E) (x y : E) :
    pairLeft T y x = ⟪T, pure2 x y⟫_ℝ := rfl

private theorem ext_basis {ι : Type*} (b : HilbertBasis ι ℝ E) {F G : E →L[ℝ] ℝ}
    (h : ∀ i, F (b i) = G (b i)) : F = G := by
  refine ContinuousLinearMap.ext_on (s := Set.range b) ?_ ?_
  · apply dense_iff_closure_eq.mpr
    change (↑((Submodule.span ℝ (Set.range b)).topologicalClosure) : Set E) = Set.univ
    rw [b.dense_span]
    rfl
  · rintro _ ⟨i, rfl⟩
    exact h i

/-- Agreement with a continuous bilinear form on pairs of Hilbert basis
vectors determines the pairing on all simple tensors. -/
theorem pairing_eq_of_basis {ι : Type*} (b : HilbertBasis ι ℝ E) (T : Tensor2 E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (h : ∀ i j, ⟪T, pure2 (b i) (b j)⟫_ℝ = B (b i) (b j))
    (x y : E) : ⟪T, pure2 x y⟫_ℝ = B x y := by
  have hRight (i : ι) : pairRight T (b i) = B (b i) :=
    ext_basis b fun j => h i j
  have hLeft : pairLeft T y = B.flip y :=
    ext_basis b fun i => DFunLike.congr_fun (hRight i) y
  exact DFunLike.congr_fun hLeft x

/-- Pure tensor tests determine a vector of the completed two-slot space. -/
theorem tensor2_ext {T U : Tensor2 E}
    (h : ∀ x y : E, ⟪T, pure2 x y⟫_ℝ = ⟪U, pure2 x y⟫_ℝ) : T = U := by
  apply ext_inner_right ℝ
  intro v
  have hClosed : IsClosed {w : Tensor2 E | ⟪T, w⟫_ℝ = ⟪U, w⟫_ℝ} :=
    isClosed_eq (Continuous.inner (𝕜 := ℝ) (continuous_const (y := T)) continuous_id)
      (Continuous.inner (𝕜 := ℝ) (continuous_const (y := U)) continuous_id)
  refine Completion.induction_on v hClosed fun t => ?_
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add a b ha hb =>
    rw [Completion.coe_add, inner_add_right (𝕜 := ℝ) T, inner_add_right (𝕜 := ℝ) U, ha, hb]

private theorem pure2_inner (x y z w : E) :
    ⟪pure2 x y, pure2 z w⟫_ℝ = ⟪x, z⟫_ℝ * ⟪y, w⟫_ℝ := by
  calc
    _ = ⟪x ⊗ₜ[ℝ] y, z ⊗ₜ[ℝ] w⟫_ℝ :=
      Completion.inner_coe (𝕜 := ℝ) (x ⊗ₜ[ℝ] y) (z ⊗ₜ[ℝ] w)
    _ = _ := TensorProduct.inner_tmul ℝ x z y w

private def productRow {ι : Type*} (b : HilbertBasis ι ℝ E) (i : ι × ι) : Tensor2 E :=
  pure2 (b i.1) (b i.2)

private theorem productRow_orthonormal {ι : Type*} (b : HilbertBasis ι ℝ E) :
    Orthonormal ℝ (productRow b) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [productRow, productRow, pure2_inner]
  simp only [orthonormal_iff_ite.mp b.orthonormal, Prod.ext_iff]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [h₁, h₂]

private theorem productRow_orthogonal_eq_bot {ι : Type*} (b : HilbertBasis ι ℝ E) :
    (Submodule.span ℝ (Set.range (productRow b)))ᗮ = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro T hT
  have hEntry (i j : ι) : ⟪T, pure2 (b i) (b j)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ T).mp hT (productRow b (i, j))
      (Submodule.subset_span (Set.mem_range_self (i, j)))
  apply tensor2_ext
  intro x y
  rw [inner_zero_left (𝕜 := ℝ)]
  exact pairing_eq_of_basis b T 0 (fun i j => hEntry i j) x y

/-- The complete product Hilbert basis of the two-slot space. -/
def productHilbertBasis {ι : Type*} (b : HilbertBasis ι ℝ E) : HilbertBasis (ι × ι) ℝ (Tensor2 E) :=
  HilbertBasis.mkOfOrthogonalEqBot (productRow_orthonormal b) (productRow_orthogonal_eq_bot b)

@[simp] theorem productHilbertBasis_apply {ι : Type*} (b : HilbertBasis ι ℝ E) (i : ι × ι) :
    productHilbertBasis b i = pure2 (b i.1) (b i.2) := by
  unfold productHilbertBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

private def squaredCoefficients {ι : Type*} (a : ι → ℝ)
    (ha : Summable (fun i => a i ^ 2)) : lp (fun _ : ι => ℝ) 2 :=
  ⟨a, memℓp_gen (by
    have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa only [hTwo, Real.rpow_two, Real.norm_eq_abs, sq_abs] using ha)⟩

private theorem norm_sq_coefficients {ι : Type*} (a : ι → ℝ)
    (ha : Summable (fun i => a i ^ 2)) :
    ‖squaredCoefficients a ha‖ ^ 2 = ∑' i, a i ^ 2 := by
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hNorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (squaredCoefficients a ha)
  change ‖squaredCoefficients a ha‖ ^ (2 : ℝ≥0∞).toReal =
    ∑' i, ‖a i‖ ^ (2 : ℝ≥0∞).toReal at hNorm
  simpa only [hTwo, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hNorm

/-- Reconstruct a two-slot Hilbert vector from square-summable ordered
coefficients in the product basis. -/
def tensorOfCoefficients {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι × ι → ℝ)
    (ha : Summable (fun i => a i ^ 2)) : Tensor2 E :=
  (productHilbertBasis b).repr.symm (squaredCoefficients a ha)

theorem tensorOfCoefficients_pair {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι × ι → ℝ)
    (ha : Summable (fun i => a i ^ 2)) (i j : ι) :
    ⟪tensorOfCoefficients b a ha, pure2 (b i) (b j)⟫_ℝ = a (i, j) := by
  let B := productHilbertBasis b
  have h : B.repr (tensorOfCoefficients b a ha) (i, j) = a (i, j) := by
    change B.repr (B.repr.symm (squaredCoefficients a ha)) (i, j) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [B.repr_apply_apply] at h
  calc
    _ = ⟪tensorOfCoefficients b a ha, B (i, j)⟫_ℝ := by
      rw [show B (i, j) = pure2 (b i) (b j) from productHilbertBasis_apply b (i, j)]
    _ = _ := (real_inner_comm (B (i, j)) (tensorOfCoefficients b a ha)).trans h

theorem tensorOfCoefficients_norm_sq {ι : Type*} (b : HilbertBasis ι ℝ E) (a : ι × ι → ℝ)
    (ha : Summable (fun i => a i ^ 2)) :
    ‖tensorOfCoefficients b a ha‖ ^ 2 = ∑' i, a i ^ 2 := by
  rw [tensorOfCoefficients, LinearIsometryEquiv.norm_map]
  exact norm_sq_coefficients a ha

section Shear

variable {c : QG.ScalarModel.Constants} (A : Shear c) (b : WhiteBasis)

/-- The represented two-leg contraction of the installed white cut shear. -/
def shearKernel (x : realFrameSpace) : Tensor2 realFrameSpace :=
  tensorOfCoefficients b (fun i : ℕ × ℕ => A.A x (b i.1) (b i.2)) (A.hs b x).1

theorem shearKernel_pair (x y z : realFrameSpace) :
    ⟪shearKernel A b x, pure2 y z⟫_ℝ = A.A x y z := by
  refine pairing_eq_of_basis b (shearKernel A b x) (A.A x) ?_ y z
  intro i j
  exact tensorOfCoefficients_pair b _ (A.hs b x).1 i j

theorem shearKernel_norm_sq (x : realFrameSpace) :
    ‖shearKernel A b x‖ ^ 2 = ∑' i : ℕ × ℕ, A.A x (b i.1) (b i.2) ^ 2 :=
  tensorOfCoefficients_norm_sq b _ (A.hs b x).1

/-- Square root of the maintained white contraction cost, with its exact cut factor. -/
def shearKernelBudget : ℝ := Real.sqrt (contractionCost A.C / 2 ^ A.cut.first)

theorem shearKernelBudget_nonneg : 0 ≤ shearKernelBudget A := Real.sqrt_nonneg _

theorem shearKernel_norm_le (x : realFrameSpace) :
    ‖shearKernel A b x‖ ≤ shearKernelBudget A * ‖x‖ := by
  have hCost : 0 ≤ contractionCost A.C / 2 ^ A.cut.first :=
    div_nonneg (contractionCost_nonneg A.C) (by positivity)
  have h := (A.hs b x).2
  rw [← shearKernel_norm_sq A b x] at h
  apply le_of_sq_le_sq _ (mul_nonneg (shearKernelBudget_nonneg A) (norm_nonneg x))
  rw [mul_pow, shearKernelBudget, Real.sq_sqrt hCost]
  exact h

/-- The represented contraction is characterized by its simple-tensor pairings. -/
theorem shearKernel_unique (x : realFrameSpace) (T : Tensor2 realFrameSpace)
    (h : ∀ y z : realFrameSpace, ⟪T, pure2 y z⟫_ℝ = A.A x y z) :
    T = shearKernel A b x :=
  tensor2_ext fun y z => (h y z).trans (shearKernel_pair A b x y z).symm

theorem shearKernel_basis_independent (b' : WhiteBasis) : shearKernel A b = shearKernel A b' := by
  funext x
  exact shearKernel_unique A b' x (shearKernel A b x) (shearKernel_pair A b x)

/-- An automatic one-leg witness for the physical shear, using the canonical white basis. -/
def shearOneLeg : OneLeg realFrameSpace :=
  OneLeg.ofShear A (shearKernel A whiteBasis) (shearKernel_pair A whiteBasis)

theorem shearOneLeg_norm_le (x : realFrameSpace) :
    ‖(shearOneLeg A).kernel x‖ ≤ shearKernelBudget A * ‖x‖ :=
  shearKernel_norm_le A whiteBasis x

section Shell

open TerminalShiftProjection

variable {ι : Type*} [Fintype ι]

/-- The marked projection replacement bound for the actual cut shear. -/
theorem shear_markedShift_sub_le (f g : ι → realFrameSpace) {op budget : ℝ}
    (hProjection : ProjectionDifferenceBound f g op budget) :
    ‖markedShift (shearOneLeg A) g - markedShift (shearOneLeg A) f‖ ≤
      3 * shearKernelBudget A * budget :=
  markedShift_sub_le (shearOneLeg A) f g hProjection
    (shearKernelBudget_nonneg A) (shearOneLeg_norm_le A)

/-- The corrected physical shell error with the contraction cost from the
installed cut shear. The only shell-geometric input is the uncut leakage. -/
theorem shear_markedShift_shell_le (f g : ι → realFrameSpace)
    (S : Submodule ℝ realFrameSpace) [S.HasOrthogonalProjection]
    {op budget leakage : ℝ} (hProjection : ProjectionDifferenceBound f g op budget)
    (hLocal : ‖shellError S.starProjection (markedShift (shearOneLeg A) f)‖ ≤ leakage) :
    ‖shellError S.starProjection (markedShift (shearOneLeg A) g)‖ ≤
      leakage + 3 * shearKernelBudget A * budget :=
  markedShift_shell_le (shearOneLeg A) f g S.starProjection isStarProjection_starProjection
    hProjection (shearKernelBudget_nonneg A) (shearOneLeg_norm_le A) hLocal

end Shell
end Shear

end QG.Scalar.Evaporation.TerminalMarkedKernel
