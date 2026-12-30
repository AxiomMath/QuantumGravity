import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarPreparation
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarExtension

/-! First through third derivatives of the preparation in its energy metric. -/

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet NativeAperture
open ScalarModel.BH (Schedule units)
open private compactScale_pos from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private fixedAnnulusRate_nonneg from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin
open private coefficientTaper annularCorrection coefficientShift prepared_coordinate_eq
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearCoordinatePrice

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- A local two-input bound on a norm ball prices the linear and symmetric
bilinear coefficients of a quadratic map in the same input norm. -/
private theorem nativeCollar_quadratic_coefficients
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : E →L[ℝ] V) (W : E →L[ℝ] E →L[ℝ] V) (c : V) {M K : ℝ}
    (hM : 2 ≤ M) (hK : 0 ≤ K)
    (hLip : ∀ p q : E, ‖p‖ ≤ M → ‖q‖ ≤ M →
      ‖(T p + W p p + c) - (T q + W q q + c)‖ ≤ K * ‖p - q‖) :
    ‖T‖ ≤ K ∧ ‖W + W.flip‖ ≤ K := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hK
    intro p hp
    have hUnit : ‖p‖ ≤ M := hp.le.trans (by linarith)
    have hNeg : ‖-p‖ ≤ M := by simpa only [norm_neg] using hUnit
    have h := hLip p (-p) hUnit hNeg
    have e₁ : (T p + W p p + c) - (T (-p) + W (-p) (-p) + c) = (2 : ℝ) • T p := by
      simp only [map_neg, neg_apply, neg_neg]
      rw [two_smul]
      abel
    rw [e₁, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sub_neg_eq_add,
      ← two_smul ℝ p, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp] at h
    linarith only [h]
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hK
    intro p hp
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hK
    intro q hq
    let f (p : E) := T p + W p p + c
    have h₁ : ‖p + q‖ ≤ M := (norm_add_le _ _).trans (by linarith only [hp, hq, hM])
    have h₂ : ‖p - q‖ ≤ M := (norm_sub_le _ _).trans (by linarith only [hp, hq, hM])
    have h₃ : ‖-p + q‖ ≤ M := (norm_add_le _ _).trans (by linarith only [norm_neg p, hp, hq, hM])
    have h₄ : ‖-p - q‖ ≤ M := (norm_sub_le _ _).trans (by linarith only [norm_neg p, hp, hq, hM])
    have hA := hLip (p + q) (p - q) h₁ h₂
    have hB := hLip (-p + q) (-p - q) h₃ h₄
    have hDist (p : E) : ‖(p + q) - (p - q)‖ = 2 := by
      rw [show (p + q) - (p - q) = (2 : ℝ) • q by rw [two_smul]; abel, norm_smul, hq]
      norm_num
    rw [hDist] at hA hB
    have hEq :
        (f (p + q) - f (p - q)) - (f (-p + q) - f (-p - q)) =
          (4 : ℝ) • (W + W.flip) p q := by
      simp only [f, map_add, map_sub, map_neg, add_apply, sub_apply, neg_apply,
        ContinuousLinearMap.flip_apply]
      module
    have h := (norm_sub_le (f (p + q) - f (p - q)) (f (-p + q) - f (-p - q))).trans
      (add_le_add hA hB)
    rw [hEq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
    linarith only [h]

private theorem nativeCollar_affine_fderiv {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : E →L[ℝ] Y) (c : Y) :
    fderiv ℝ (fun p => c + T p) = fun _ => T := by
  funext p
  exact (T.hasFDerivAt.const_add c).fderiv

private theorem nativeCollar_third_jet_zero {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} (T : E →L[ℝ] E →L[ℝ] Y)
    (h : fderiv ℝ (fderiv ℝ f) = fun _ => T) (p : E) :
    ‖iteratedFDeriv ℝ 3 f p‖ = 0 := by
  have hConst : HasFDerivAt (fun _ : E => T) (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] Y) p :=
    hasFDerivAt_const T p
  rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
    h, norm_iteratedFDeriv_one, hConst.fderiv, norm_zero]

/-- On a fixed energy ball the preparation is an affine quadratic map in
phase coordinates. Its derivative envelope is uniform in the translation. -/
theorem nativeCollar_prepared_jets {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi H L M : ℝ} (D : RegularEnergyAnnularCubic units lo hi) (hlo : 0 < lo) (hH : 1 ≤ H)
    (hL : L⁻¹ ∈ Icc H⁻¹ H) (hM : 2 ≤ M) (x : Space3) (c : Phase) :
    let B := nativeCollarPreparationPrice D s j H M
    let η (q : NativeCollarEnergySpace S) :=
      coordinates 6 (nativeCollarPrepared S D L x (nativeCollarDecode S q)) - c
    ContDiff ℝ ∞ η ∧
      (∀ p, ‖p‖ ≤ M → ‖fderiv ℝ η p‖ ≤ B * (1 + M)) ∧
      (∀ p, ‖iteratedFDeriv ℝ 2 η p‖ ≤ B) ∧
      ∀ p, ‖iteratedFDeriv ℝ 3 η p‖ = 0 := by
  intro B η
  let T := (coefficientTaper S hH hL (-(L⁻¹ • x)) 6).comp (nativeCollarDecode S)
  let V := (coefficientShift S).comp (nativeCollarDecode S)
  let W := -((annularCorrection S D hH hL (-(L⁻¹ • x)) 6).bilinearComp V V)
  have hη : η = fun p => T p + W p p + -c := by
    funext p
    change coordinates 6 (nativeCollarPrepared S D L x (nativeCollarDecode S p)) - c = _
    rw [nativeCollarPrepared, prepared_coordinate_eq S D hH hL (-(L⁻¹ • x)) 6]
    simp only [T, W, V, ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply,
      neg_apply, sub_eq_add_neg]
  have hEn (p : NativeCollarEnergySpace S) : nativeCollarEnergyCoordinates S (nativeCollarDecode S p) = p :=
    (nativeCollarEnergyCoordinates S).apply_symm_apply p
  have hDiff (p q : NativeCollarEnergySpace S) (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) :
      ‖η p - η q‖ ≤ B * ‖p - q‖ := by
    obtain ⟨hX, hNorm⟩ := nativeCollar_preparation_difference S D hlo hH hL x
      (nativeCollarDecode S p) (nativeCollarDecode S q)
      (by simpa only [hEn] using hp) (by simpa only [hEn] using hq)
    have hL₀ := compactScale_pos hH hL
    obtain ⟨hY, _⟩ := regularEnergyAnnularInverse_coeff_coordinates_of_pos S D hL₀ (-(L⁻¹ • x))
    have hY' (q : NativeCollarEnergySpace S) :
        X 6 (nativeCollarPrepared S D L x (nativeCollarDecode S q)) := hY _ 6
    have hEq : η p - η q = coordinates 6
        (nativeCollarPrepared S D L x (nativeCollarDecode S p) -
          nativeCollarPrepared S D L x (nativeCollarDecode S q)) := by
      simp only [η, coordinates_sub (hY' p) (hY' q)]
      abel
    rw [hEq]
    exact (coordinates_norm_le_xNorm hX).trans (by simpa only [hEn] using hNorm)
  have hB : 0 ≤ B := by
    have hRate := fixedAnnulusRate_nonneg D 6
    unfold B nativeCollarPreparationPrice nativeCollarEnergyWeight
    positivity [hRate, zero_le_one.trans hH, show 0 ≤ M by linarith]
  obtain ⟨hT, hW⟩ := nativeCollar_quadratic_coefficients T W (-c) hM hB
    (by simpa only [hη] using hDiff)
  have hF : fderiv ℝ η = fun p => T + (W + W.flip) p := by
    funext p
    rw [hη]
    have h := (T.hasFDerivAt.add (W.hasFDerivAt.clm_apply (hasFDerivAt_id p))).add_const (-c)
    simpa only [ContinuousLinearMap.comp_id, add_apply, Pi.add_apply, id_eq] using h.fderiv
  have hFF : fderiv ℝ (fderiv ℝ η) = fun _ => (W + W.flip) := by
    rw [hF]
    exact nativeCollar_affine_fderiv (W + W.flip) T
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hη]
    exact (T.contDiff.add (W.contDiff.clm_apply contDiff_id)).add contDiff_const
  · intro p hp
    rw [hF]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add hT (((W + W.flip).le_opNorm p).trans
      (mul_le_mul hW hp (norm_nonneg _) hB))).trans_eq (by ring)
  · intro p
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hFF]
    exact hW
  · exact nativeCollar_third_jet_zero (W + W.flip) hFF

end QG.Scalar.Fields
