import QG.Scalar.Scattering.Reserves.AxialClassProjection
import QG.Scalar.Scattering.Reserves.ReserveAxialMeasurableFrame
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! The physical axial rotations and scalar parity on the Cartesian internal fibre. -/

noncomputable section
open Set MeasureTheory Filter AddCircle QG.ScalarModel QG.Scalar.Binding
open scoped Classical Matrix ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre OccupationFibre)
open BindingSourceRotation (spinWeight spinEntry)
open BindingInternalRotation (representation spatial)
open private vacancySO3Frame from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
open private vacancyFrameBasis from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private reserveMomentumAxes axialFrameSeed_residual measurable_axialNormalize
  from QG.Scalar.Scattering.Reserves.ReserveAxialMeasurableFrame
open private vacancyAxes vacancyAxes_proper from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private spatial_one spatial_axis spatial_mul spatial_inv joint_continuous representation_apply
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private lpCongr from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

def axialCircle (a : AxialParameter) : Circle := AddCircle.toCircle a

theorem axialCharacter_power (s : ℤ) (a : AxialParameter) :
    AxialAction.character s a = (axialCircle a : ℂ) ^ s := by
  rw [AxialAction.character, fourier_apply, AddCircle.toCircle_zsmul]
  exact Circle.coe_zpow _ _

private def axialMatrix (a : AxialParameter) : Matrix Axis Axis ℝ :=
  let z : ℂ := axialCircle a
  !![1, 0, 0; 0, z.re, -z.im; 0, z.im, z.re]

private theorem axialCircle_sq (a : AxialParameter) :
    (axialCircle a : ℂ).re ^ 2 + (axialCircle a : ℂ).im ^ 2 = 1 := by
  let z : ℂ := axialCircle a
  change z.re ^ 2 + z.im ^ 2 = 1
  rw [pow_two, pow_two, ← Complex.normSq_apply, ← Complex.sq_norm]
  change ‖(axialCircle a : ℂ)‖ ^ 2 = 1
  rw [Circle.norm_coe, one_pow]

private def standardAxial (a : AxialParameter) : VacancySO3 := by
  refine ⟨axialMatrix a, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axialMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [axialCircle_sq a]
  · rw [Matrix.det_fin_three]
    simp [axialMatrix]
    nlinarith [axialCircle_sq a]

private theorem standardAxial_zero : standardAxial 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [standardAxial, axialMatrix, axialCircle, AddCircle.toCircle_zero]

private theorem standardAxial_add (a b : AxialParameter) :
    standardAxial (a + b) = standardAxial a * standardAxial b := by
  apply Subtype.ext
  change axialMatrix (a + b) = axialMatrix a * axialMatrix b
  have hc : (axialCircle (a + b) : ℂ) = (axialCircle a : ℂ) * (axialCircle b : ℂ) :=
    congrArg ((↑) : Circle → ℂ) (AddCircle.toCircle_add a b)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axialMatrix, hc, Complex.mul_re, Complex.mul_im, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem standardAxial_continuous : Continuous standardAxial := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have hc : Continuous (fun a : AxialParameter => (axialCircle a : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  fin_cases i <;> fin_cases j <;> simp only [axialMatrix, Matrix.of_apply] <;>
    first | exact continuous_const | exact Complex.continuous_re.comp hc |
      exact Complex.continuous_im.comp hc | exact (Complex.continuous_im.comp hc).neg

private def physicalAxialFrame (P : Space3) : VacancySO3 :=
  if hP : P = 0 then 1 else
    (VacancyProperFrame.matrix ⟨reserveMomentumAxes P, vacancyAxes_proper hP
      (axialFrameSeed_residual hP)⟩)

private theorem physicalAxialFrame_col (P : Space3) (hP : P ≠ 0) (i j : Axis) :
    (physicalAxialFrame P).val i j = reserveMomentumAxes P j i := by
  rw [physicalAxialFrame, dite_eq_right hP]
  change vacancyFrameBasis.toBasis.toMatrix (reserveMomentumAxes P) i j = _
  rw [Module.Basis.toMatrix_apply]
  rfl

private theorem physicalAxialFrame_spatial (P : Space3) (hP : P ≠ 0) (j : Axis) :
    spatial (physicalAxialFrame P) (axis j) = reserveMomentumAxes P j := by
  ext i
  rw [spatial_axis, physicalAxialFrame_col P hP]

private theorem physicalAxialFrame_measurable : Measurable physicalAxialFrame := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval_matrix
  intro i j
  have hj : Measurable (fun P => reserveMomentumAxes P j) := by
    fin_cases j
    · exact measurable_axialNormalize
    · exact measurable_reservePlaneE
    · exact measurable_reservePlaneF
  have he : (fun P => (physicalAxialFrame P).val i j) =
      fun P => if P = 0 then (1 : Matrix Axis Axis ℝ) i j else reserveMomentumAxes P j i := by
    funext P
    by_cases hP : P = 0
    · simp [physicalAxialFrame, hP]
    · simp [hP, physicalAxialFrame_col P hP]
  change Measurable (fun P => (physicalAxialFrame P).val i j)
  rw [he]
  exact measurable_const.ite (measurableSet_singleton 0)
    ((PiLp.continuous_apply 2 _ i).measurable.comp hj)

/-- Proper rotation fixing the total momentum, using the oriented transverse
axes of the reserve columns. At zero the coordinate axes are used. -/
def physicalAxial (P : Space3) (a : AxialParameter) : VacancySO3 :=
  physicalAxialFrame P * standardAxial a * (physicalAxialFrame P)⁻¹

theorem physicalAxial_zero (P : Space3) : physicalAxial P 0 = 1 := by
  simp [physicalAxial, standardAxial_zero]

theorem physicalAxial_add (P : Space3) (a b : AxialParameter) :
    physicalAxial P (a + b) = physicalAxial P a * physicalAxial P b := by
  rw [physicalAxial, standardAxial_add]
  simp only [physicalAxial, mul_assoc, inv_mul_cancel_left]

theorem physicalAxial_continuous (P : Space3) : Continuous (physicalAxial P) :=
  (continuous_const.mul standardAxial_continuous).mul continuous_const

theorem physicalAxial_measurable : Measurable (fun z : Space3 × AxialParameter =>
    physicalAxial z.1 z.2) := by
  have hf : Measurable (fun z : Space3 × AxialParameter => physicalAxialFrame z.1) :=
    physicalAxialFrame_measurable.comp measurable_fst
  exact (hf.mul (standardAxial_continuous.measurable.comp measurable_snd)).mul hf.inv

private theorem standardAxial_spatial_zero (a : AxialParameter) :
    spatial (standardAxial a) (axis 0) = axis 0 := by
  ext i
  rw [spatial_axis]
  fin_cases i <;> simp [standardAxial, axialMatrix, axis]

private theorem standardAxial_spatial_e (a : AxialParameter) :
    spatial (standardAxial a) (axis 1) = (axialCircle a : ℂ).re • axis 1 +
      (axialCircle a : ℂ).im • axis 2 := by
  ext i
  rw [spatial_axis]
  fin_cases i <;> simp [standardAxial, axialMatrix, axis, PiLp.add_apply, PiLp.smul_apply]

private theorem standardAxial_spatial_f (a : AxialParameter) :
    spatial (standardAxial a) (axis 2) = -(axialCircle a : ℂ).im • axis 1 +
      (axialCircle a : ℂ).re • axis 2 := by
  ext i
  rw [spatial_axis]
  fin_cases i <;> simp [standardAxial, axialMatrix, axis, PiLp.add_apply, PiLp.smul_apply]

private theorem physicalAxial_on_frame (P : Space3) (a : AxialParameter) (j : Axis) :
    spatial (physicalAxial P a) (spatial (physicalAxialFrame P) (axis j)) =
      spatial (physicalAxialFrame P) (spatial (standardAxial a) (axis j)) := by
  simp only [physicalAxial, spatial_mul, LinearIsometryEquiv.trans_apply, spatial_inv,
    LinearIsometryEquiv.symm_apply_apply]

theorem physicalAxial_fixes (P : Space3) (a : AxialParameter) :
    spatial (physicalAxial P a) P = P := by
  by_cases hP : P = 0
  · simp [hP]
  · have h := physicalAxial_on_frame P a 0
    rw [standardAxial_spatial_zero, physicalAxialFrame_spatial P hP] at h
    change spatial (physicalAxial P a) (NormedSpace.normalize P) = NormedSpace.normalize P at h
    calc
      _ = ‖P‖ • spatial (physicalAxial P a) (NormedSpace.normalize P) := by
        rw [← map_smul, NormedSpace.norm_smul_normalize]
      _ = P := by rw [h, NormedSpace.norm_smul_normalize]

theorem physicalAxial_transverse (P : Space3) (hP : P ≠ 0) (a : AxialParameter) :
    spatial (physicalAxial P a) (reservePlaneE P) =
        (axialCircle a : ℂ).re • reservePlaneE P + (axialCircle a : ℂ).im • reservePlaneF P ∧
    spatial (physicalAxial P a) (reservePlaneF P) =
        -(axialCircle a : ℂ).im • reservePlaneE P + (axialCircle a : ℂ).re • reservePlaneF P := by
  have he := physicalAxial_on_frame P a 1
  have hf := physicalAxial_on_frame P a 2
  rw [standardAxial_spatial_e, map_add, map_smul, map_smul] at he
  rw [standardAxial_spatial_f, map_add, map_smul, map_smul] at hf
  simp only [physicalAxialFrame_spatial P hP] at he hf
  exact ⟨he, hf⟩

/-- The rest-fixing Lorentz transformation with a specified proper spatial matrix. -/
def physicalRotationLorentz (g : VacancySO3) : Lorentz where
  L := (LinearEquiv.refl ℝ ℝ).prodCongr (spatial g).toLinearEquiv
  metric u v := by
    have h : ⟪spatial g u.2, spatial g v.2⟫_ℝ = ⟪u.2, v.2⟫_ℝ :=
      (spatial g).toLinearIsometry.inner_map_map u.2 v.2
    change -u.1 * v.1 + ⟪spatial g u.2, spatial g v.2⟫_ℝ =
      -u.1 * v.1 + ⟪u.2, v.2⟫_ℝ
    rw [h]
  proper := by
    change LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
      (spatial g).toLinearEquiv.toLinearMap) = 1
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    exact (vacancySO3Frame g).rotation.property
  future := zero_lt_one

theorem physicalRotationLorentz_rest (g : VacancySO3) :
    (physicalRotationLorentz g).L (1, 0) = (1, 0) := by
  change (1, spatial g 0) = (1, 0)
  rw [map_zero]

theorem physicalRotationLorentz_spatial (g : VacancySO3) :
    (vacancyLorentzRotation (physicalRotationLorentz g) (physicalRotationLorentz_rest g)).val =
      spatial g := by
  apply LinearIsometryEquiv.ext
  intro q
  exact (congrArg Prod.snd
    (vacancyLorentzRotation_apply (physicalRotationLorentz g) (physicalRotationLorentz_rest g)
      (0, q))).symm

private theorem rowSign_weight_mul_self {n : ℕ} (σ : Spins n) :
    RowSign.weight σ * RowSign.weight σ = 1 := by
  simp only [RowSign.weight, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => by split <;> norm_num)

private theorem rowSign_weight_norm {n : ℕ} (σ : Spins n) : ‖RowSign.weight σ‖ = 1 := by
  have h := congrArg norm (rowSign_weight_mul_self σ)
  simp only [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (RowSign.weight σ)]

private def signCoordinate {n : ℕ} (σ : Spins (n + 1)) :
    BindingSourceFubini.Fibre n ≃ₗᵢ[ℂ] BindingSourceFubini.Fibre n where
  toFun v := RowSign.weight σ • v
  invFun v := RowSign.weight σ • v
  left_inv v := by dsimp only; rw [smul_smul, rowSign_weight_mul_self, one_smul]
  right_inv v := by dsimp only; rw [smul_smul, rowSign_weight_mul_self, one_smul]
  map_add' u v := smul_add _ u v
  map_smul' z v := smul_comm _ z v
  norm_map' v := by
    change ‖RowSign.weight σ • v‖ = ‖v‖
    rw [norm_smul, rowSign_weight_norm, one_mul]

/-- The scalar reflection acts by the physical product of scalar-leg signs. -/
def internalScalarSign : InternalFibre ≃ₗᵢ[ℂ] InternalFibre :=
  lpCongr (fun n => lpCongr (fun σ : Spins (n + 1) => signCoordinate σ))

theorem internalScalarSign_apply (v : InternalFibre) (n : ℕ) (σ : Spins (n + 1)) :
    internalScalarSign v n σ = RowSign.weight σ • v n σ := rfl

theorem internalScalarSign_involutive (v : InternalFibre) :
    internalScalarSign (internalScalarSign v) = v := by
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  rw [internalScalarSign_apply, internalScalarSign_apply, smul_smul,
    rowSign_weight_mul_self, one_smul]

private theorem sign_spinWeight (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (σ τ : Spins n) :
    RowSign.weight σ * spinWeight R σ τ = spinWeight R σ τ * RowSign.weight τ := by
  by_cases h : ∀ i, σ i = sc ↔ τ i = sc
  · have hw : RowSign.weight σ = RowSign.weight τ :=
      Finset.prod_congr rfl (fun i _ => if_congr (h i) rfl rfl)
    rw [hw, mul_comm]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : spinEntry R (σ i) (τ i) = 0 := by
      rcases hσ : σ i with ⟨j, k⟩ | u <;> rcases hτ : τ i with ⟨j', k'⟩ | u'
      · simp [hσ, hτ, sc] at hi
      · simp [spinEntry]
      · simp [spinEntry]
      · simp [hσ, hτ, sc] at hi
    have hw : spinWeight R σ τ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [hw, mul_zero, zero_mul]

theorem internalScalarSign_rotation (g : VacancySO3) (v : InternalFibre) :
    internalScalarSign (representation g v) = representation g (internalScalarSign v) := by
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  rw [internalScalarSign_apply, representation_apply, representation_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [internalScalarSign_apply, map_smul, smul_smul, smul_smul, sign_spinWeight]

/-- The actual internal action of the axial little group with scalar parity. -/
def physicalAxialAction (P : Space3) : AxialAction InternalFibre where
  rotation a := representation (physicalAxial P a)
  rotation_zero v := by rw [physicalAxial_zero, map_one]; rfl
  rotation_add a b v := by rw [physicalAxial_add, map_mul]; rfl
  rotation_continuous v :=
    (BindingInternalRotation.representation_continuous v).comp (physicalAxial_continuous P)
  sign := internalScalarSign
  sign_involutive := internalScalarSign_involutive
  sign_rotation a := internalScalarSign_rotation (physicalAxial P a)

theorem physicalRotation_stronglyMeasurable (w : Space3 → InternalFibre)
    (hw : StronglyMeasurable w) :
    StronglyMeasurable (fun z : Space3 × AxialParameter => representation
      (physicalAxial z.1 z.2) (w z.1)) := by
  let f : Space3 × AxialParameter → InternalFibre × VacancySO3 :=
    fun z => (w z.1, physicalAxial z.1 z.2)
  have hf : StronglyMeasurable f :=
    (hw.comp_measurable measurable_fst).prodMk physicalAxial_measurable.stronglyMeasurable
  change StronglyMeasurable ((fun z : InternalFibre × VacancySO3 => representation z.2 z.1) ∘ f)
  exact joint_continuous.comp_stronglyMeasurable hf

theorem physicalClassProjection_stronglyMeasurable (s : ℤ) (odd : Bool)
    (v : Space3 → InternalFibre) (hv : StronglyMeasurable v) :
    StronglyMeasurable (fun P => (physicalAxialAction P).classProjection s odd (v P)) := by
  refine AxialAction.stronglyMeasurable_classProjection physicalAxialAction s odd v hv ?_ ?_
  · change StronglyMeasurable (fun P => internalScalarSign (v P))
    exact internalScalarSign.continuous.comp_stronglyMeasurable hv
  · exact physicalRotation_stronglyMeasurable

end QG.Scalar.Scattering
