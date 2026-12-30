import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardLengthCoordinates
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! A local Cartesian hard-chart change of coordinates with every leg length
as an exact coordinate, prior to imposing the energy on the conical slab. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open MeasureTheory.Measure (IsAddHaarMeasure addHaarScalarFactor
  addHaarScalarFactor_pos_of_isAddHaarMeasure isAddLeftInvariant_eq_smul)
open scoped Classical ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace QG.Scalar.Binding.PressureHardCartesianChart

open PressureHardLengthCoordinates
open private derivative squaredLengths_derivative closeCLM closeCLM_apply from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardLengthCoordinates

/-- All labelled physical lengths, in the free Cartesian rest chart. -/
def rawLengths (n : ℕ) (x : Shell n) : Fin (n + 1) → ℝ :=
  fun i => ‖vacancyRestClose x i‖

private def rawDerivative (n : ℕ) (x : Shell n) : Shell n →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (1 / (2 * rawLengths n x i)) • (ContinuousLinearMap.proj i).comp (derivative n x)

private theorem strict_rawDerivative {n : ℕ} (x : Shell n)
    (hx : ∀ i, vacancyRestClose x i ≠ 0) :
    HasStrictFDerivAt (rawLengths n) (rawDerivative n x) x := by
  apply hasStrictFDerivAt_pi''
  intro i
  have h := ((ContinuousLinearMap.proj (R := ℝ) i).hasStrictFDerivAt
    (x := squaredLengths n x)).comp x (squaredLengths_derivative n x)
  have hs := h.sqrt (show squaredLengths n x i ≠ 0 from pow_ne_zero _ (norm_ne_zero_iff.mpr (hx i)))
  simpa only [rawLengths, rawDerivative, ContinuousLinearMap.proj_pi, Function.comp_def,
    ContinuousLinearMap.proj_apply, squaredLengths, Real.sqrt_sq (norm_nonneg _)] using hs

private theorem rawDerivative_surjective {n : ℕ} (x : Shell n)
    (hx : ∀ i, vacancyRestClose x i ≠ 0) {u v : Fin (n + 1)} (huv : u ≠ v)
    (hpair : LinearIndependent ℝ ![vacancyRestClose x u, vacancyRestClose x v]) :
    Function.Surjective (rawDerivative n x) := by
  intro p
  obtain ⟨z, hz, hL⟩ := squaredLength_differential_surjective (vacancyRestClose x) hx huv hpair
    (fun i => 2 * rawLengths n x i * p i)
  have hderiv : derivative n x (Fin.init z) = fun i => 2 * rawLengths n x i * p i := by
    funext i
    simpa only [derivative, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.comp_apply, closeCLM_apply,
      vacancyRestClose_init hz, ContinuousLinearMap.proj_apply, add_apply,
      innerSL_apply_apply, two_smul, two_mul] using hL i
  refine ⟨Fin.init z, ?_⟩
  funext i
  simp only [rawDerivative, ContinuousLinearMap.pi_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hderiv, smul_eq_mul]
  have hi : rawLengths n x i ≠ 0 := norm_ne_zero_iff.mpr (hx i)
  field_simp [hi]

private theorem complement_product {n : ℕ} (L : Shell n →L[ℝ] (Fin (n + 1) → ℝ))
    (hL : Function.Surjective L) :
    ∃ (K : Submodule ℝ (Shell n)) (rem : Shell n →L[ℝ] K)
      (D : Shell n ≃L[ℝ] ((Fin (n + 1) → ℝ) × K)),
      (D : Shell n →L[ℝ] ((Fin (n + 1) → ℝ) × K)) = L.prod rem := by
  obtain ⟨S, hS⟩ := L.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hL)
  have hRight (p : Fin (n + 1) → ℝ) : L (S p) = p := DFunLike.congr_fun hS p
  let K := L.toLinearMap.ker
  let remL : Shell n →ₗ[ℝ] K := (LinearMap.id - S.comp L.toLinearMap).codRestrict K (by
    intro y
    change L (y - S (L y)) = 0
    rw [map_sub, hRight, sub_self])
  let rem := remL.toContinuousLinearMap
  have hRem (y : Shell n) : (rem y).val = y - S (L y) := rfl
  have hInj : Function.Injective (L.prod rem) := by
    intro x y h
    have hp : L x = L y := congrArg Prod.fst h
    have hq : (rem x).val = (rem y).val := congrArg (fun z => z.2.val) h
    rw [hRem, hRem, hp] at hq
    exact sub_left_injective hq
  have hSurj : Function.Surjective (L.prod rem) := by
    rintro ⟨p, k⟩
    have hk : L (k : Shell n) = 0 := k.property
    have hLpk : L (S p + (k : Shell n)) = p := by rw [map_add, hRight, hk, add_zero]
    refine ⟨S p + (k : Shell n), Prod.ext hLpk (Subtype.ext ?_)⟩
    change (rem _).val = k.val
    rw [hRem, hLpk]
    abel
  let D := (LinearEquiv.ofBijective (L.prod rem).toLinearMap ⟨hInj, hSurj⟩).toContinuousLinearEquiv
  exact ⟨K, rem, D, rfl⟩

/-- A genuine open Cartesian chart contains the exact vector of lengths as
its first coordinate. Both the chart and its linearized inverse are chosen
locally on the physical zero-momentum domain. -/
theorem exists_rawLengthChart {n : ℕ} (x : Shell n)
    (hx : ∀ i, vacancyRestClose x i ≠ 0) {u v : Fin (n + 1)} (huv : u ≠ v)
    (hpair : LinearIndependent ℝ ![vacancyRestClose x u, vacancyRestClose x v]) :
    ∃ (K : Submodule ℝ (Shell n)) (rem : Shell n →L[ℝ] K)
      (D : Shell n ≃L[ℝ] ((Fin (n + 1) → ℝ) × K))
      (E : OpenPartialHomeomorph (Shell n) ((Fin (n + 1) → ℝ) × K)),
      x ∈ E.source ∧
      (∀ y, E y = (rawLengths n y, rem y)) ∧ HasStrictFDerivAt E (D : Shell n →L[ℝ] _) x := by
  let L := rawDerivative n x
  obtain ⟨K, rem, D, hD⟩ := complement_product L (rawDerivative_surjective x hx huv hpair)
  let f (y : Shell n) := (rawLengths n y, rem y)
  have hf : HasStrictFDerivAt f (D : Shell n →L[ℝ] _) x := by
    rw [hD]
    exact (strict_rawDerivative x hx).prodMk rem.hasStrictFDerivAt
  let E := hf.toOpenPartialHomeomorph f
  exact ⟨K, rem, D, E, hf.mem_toOpenPartialHomeomorph_source, fun _ => rfl, hf⟩

private theorem rawLengths_smoothAt {n : ℕ} {x : Shell n}
    (hx : ∀ i, vacancyRestClose x i ≠ 0) : ContDiffAt ℝ 2 (rawLengths n) x := by
  apply contDiffAt_pi.2
  intro i
  let L := (ContinuousLinearMap.proj i).comp (closeCLM n)
  have hNonzero : L x ≠ 0 := by simpa only [L, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, closeCLM_apply] using hx i
  have h : ContDiffAt ℝ 2 (fun y => ‖L y‖) x :=
    (contDiffAt_norm ℝ hNonzero).comp x L.contDiff.contDiffAt
  simpa only [Function.comp_def, L, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, closeCLM_apply, rawLengths] using h

/-- Near any nondegenerate Cartesian hard tuple, the exact length chart maps
Lebesgue volume to a measure uniformly comparable with the product of
Lebesgue length measure and Haar measure on the complementary coordinates.
The same constants apply to every measurable subset of that neighborhood. -/
theorem exists_rawLength_volumeChart {n : ℕ} (x : Shell n)
    (hx : ∀ i, vacancyRestClose x i ≠ 0) {u v : Fin (n + 1)} (huv : u ≠ v)
    (hpair : LinearIndependent ℝ ![vacancyRestClose x u, vacancyRestClose x v]) :
    ∃ (K : Submodule ℝ (Shell n))
      (E : OpenPartialHomeomorph (Shell n) ((Fin (n + 1) → ℝ) × K))
      (U : Set (Shell n)) (a b : ℝ≥0∞),
      IsOpen U ∧ x ∈ U ∧ U ⊆ E.source ∧
      (∀ y, (E y).1 = rawLengths n y) ∧
      0 < a ∧ a < ⊤ ∧ 0 < b ∧ b < ⊤ ∧
      ∀ S ⊆ U, MeasurableSet S →
        let ν := (volume : Measure (Fin (n + 1) → ℝ)).prod (Measure.addHaar (G := K))
        a * volume S ≤ ν (E '' S) ∧ ν (E '' S) ≤ b * volume S := by
  obtain ⟨K, rem, D, E, hxE, hE, hDeriv⟩ := exists_rawLengthChart x hx huv hpair
  let g (y : Shell n) := D.symm (E y)
  have hg₂ : ContDiffAt ℝ 2 g x := by
    have he : ContDiffAt ℝ 2 E x := by
      convert (rawLengths_smoothAt hx).prodMk rem.contDiff.contDiffAt using 1
      exact funext hE
    exact D.symm.contDiff.contDiffAt.comp x he
  have hgd : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ (Shell n)) x := by
    convert D.symm.hasStrictFDerivAt.comp x hDeriv using 1
    apply DFunLike.ext
    intro y
    exact (D.symm_apply_apply y).symm
  let determinant (y : Shell n) : ℝ := |(fderiv ℝ g y).det|
  have hdx : determinant x = 1 := by
    change |(fderiv ℝ g x).det| = 1
    rw [hgd.hasFDerivAt.fderiv]
    change |LinearMap.det (LinearMap.id (R := ℝ) (M := Shell n))| = 1
    rw [LinearMap.det_id, abs_one]
  have hdet : ContinuousAt determinant x :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hg₂.continuousAt_fderiv (by decide))).abs
  have hRange : ∀ᶠ y in 𝓝 x, determinant y ∈ Ioo (1 / 2 : ℝ) 2 :=
    hdet (IsOpen.mem_nhds isOpen_Ioo (by rw [hdx]; norm_num))
  have hDiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg₂.eventually (by decide)).mono fun y hy => hy.differentiableAt (by decide)
  have hSource : ∀ᶠ y in 𝓝 x, y ∈ E.source := E.open_source.mem_nhds hxE
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.mp
    ((hSource.and hRange).and hDiff :
      ∀ᶠ y in 𝓝 x, (y ∈ E.source ∧ determinant y ∈ Ioo (1 / 2 : ℝ) 2) ∧ DifferentiableAt ℝ g y)
  let ν := (volume : Measure (Fin (n + 1) → ℝ)).prod (Measure.addHaar (G := K))
  let μ : Measure ((Fin (n + 1) → ℝ) × K) := Measure.map D volume
  let _ : IsAddHaarMeasure μ := D.isAddHaarMeasure_map volume
  let _ : IsAddHaarMeasure (volume : Measure (Fin (n + 1) → ℝ)) :=
    isAddHaarMeasure_volume_pi _
  let _ : IsAddHaarMeasure ν := by
    dsimp only [ν]
    infer_instance
  let C₀ : ℝ≥0 := addHaarScalarFactor μ ν
  let C : ℝ≥0∞ := C₀
  have hC : 0 < C := ENNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν)
  have hCtop : C < ⊤ := ENNReal.coe_lt_top
  have hμ : μ = C • ν := isAddLeftInvariant_eq_smul _ _
  have hInv : 0 < C⁻¹ := ENNReal.inv_pos.mpr hCtop.ne
  have hInvTop : C⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr hC
  refine ⟨K, E, U, C⁻¹ * (1 / 2), C⁻¹ * 2, hU, hxU, fun y hy => (hUs hy).1.1,
    fun y => congrArg Prod.fst (hE y), ENNReal.mul_pos hInv.ne' (by norm_num),
    ENNReal.mul_lt_top hInvTop (by norm_num), ENNReal.mul_pos hInv.ne' (by norm_num),
    ENNReal.mul_lt_top hInvTop (by norm_num), ?_⟩
  intro S hS hSm
  have hD (y : Shell n) (hy : y ∈ S) : HasFDerivWithinAt g (fderiv ℝ g y) S y :=
    (hUs (hS hy)).2.hasFDerivAt.hasFDerivWithinAt
  have hInj : InjOn g S := fun y hy z hz he =>
    E.injOn (hUs (hS hy)).1.1 (hUs (hS hz)).1.1 (D.symm.injective he)
  have hEq : D '' (g '' S) = E '' S := by
    rw [image_image]
    congr 1
    funext y
    exact D.apply_symm_apply _
  have hgMeas : MeasurableSet (g '' S) := measurable_image_of_fderivWithin hSm hD hInj
  have hEmeas : MeasurableSet (E '' S) := hEq ▸ D.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hgMeas
  have hVolume : volume (g '' S) = C * ν (E '' S) := by
    have hEqPre : D ⁻¹' (E '' S) = g '' S := by simpa only [← hEq] using D.injective.preimage_image (g '' S)
    rw [← hEqPre, ← Measure.map_apply D.continuous.measurable hEmeas]
    change μ (E '' S) = _
    rw [hμ, Measure.smul_apply, smul_eq_mul]
  have hChange := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Shell n))) hSm hD hInj (fun _ => 1)
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at hChange
  have hLower : (1 / 2 : ℝ≥0∞) * volume S ≤ volume (g '' S) := by
    rw [hChange, ← Measure.restrict_apply_univ S, ← lintegral_const]
    apply lintegral_mono_ae
    exact ae_restrict_of_forall_mem hSm fun y hy => by
      change (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal (determinant y)
      have h := ENNReal.ofReal_le_ofReal (hUs (hS hy)).1.2.1.le
      simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat] using h
  have hUpper : volume (g '' S) ≤ (2 : ℝ≥0∞) * volume S := by
    rw [hChange, ← Measure.restrict_apply_univ S, ← lintegral_const]
    apply lintegral_mono_ae
    exact ae_restrict_of_forall_mem hSm fun y hy => by
      change ENNReal.ofReal (determinant y) ≤ 2
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (hUs (hS hy)).1.2.2.le
  rw [hVolume] at hLower hUpper
  constructor
  · have h := mul_le_mul_right hLower C⁻¹
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hC.ne' hCtop.ne, one_mul] using h
  · have h := mul_le_mul_right hUpper C⁻¹
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hC.ne' hCtop.ne, one_mul] using h

end QG.Scalar.Binding.PressureHardCartesianChart
