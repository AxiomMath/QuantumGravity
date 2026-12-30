import QG.Scalar.Geometry.Dirichlet.FieldInput
import QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open private rateEntry_contDiffAt_coords from QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff

theorem flight_frame_point_rates (c : Constants) (z u v : FieldInput) (x : Space3)
    (h : 0 < (fieldValues c z x).metric.det) (i j : RateIndex) :
    let B := fun p => rateEntry c (fieldValues c p x) i j
    let D := fun p => rateEntry c (DensityValues.ofCoords p) i j
    let H := fun p => (fieldValues c p x).coords
    let W := fun p => H p - H 0
    fderiv ℝ B z v = fderiv ℝ D (H z) (W v) ∧
      fderiv ℝ (fderiv ℝ B) z u v = fderiv ℝ (fderiv ℝ D) (H z) (W u) (W v) := by
  intro B D H W
  let L : FieldInput →L[ℝ] ValueCoordinates :=
    (ContinuousLinearMap.pi fun k : Axis => ContinuousLinearMap.pi fun l : Axis =>
      scalarValue x ∘L metricInput c k l).prod
      ((scalarValue x ∘L lapseInput).prod
        (ContinuousLinearMap.pi fun k : Axis => scalarValue x ∘L shiftInput k))
  have hAffine (p : FieldInput) : H p = H 0 + L p := by
    refine Prod.ext (funext fun k => funext fun l => ?_) (Prod.ext ?_ (funext fun k => ?_))
    · change kr k l + scalarValue x (metricInput c k l p) =
        (kr k l + scalarValue x (metricInput c k l 0)) + scalarValue x (metricInput c k l p)
      simp
    · change scalarValue x (lapseInput p) = scalarValue x (lapseInput 0) + scalarValue x (lapseInput p)
      simp
    · change scalarValue x (shiftInput k p) =
        scalarValue x (shiftInput k 0) + scalarValue x (shiftInput k p)
      simp
  have hW (p : FieldInput) : W p = L p := by
    change H p - H 0 = L p
    rw [hAffine p, add_sub_cancel_left]
  have hH (p : FieldInput) : HasFDerivAt H L p :=
    (L.hasFDerivAt.const_add (H 0)).congr_of_eventuallyEq (.of_forall hAffine)
  have hCoords (q : DensityValues) : DensityValues.ofCoords q.coords = q := by
    cases q
    rfl
  have hB : B = D ∘ H := by
    funext p
    exact congrArg (fun q => rateEntry c q i j) (hCoords (fieldValues c p x)).symm
  have hFirst (p : FieldInput) (hp : DifferentiableAt ℝ D (H p)) :
      fderiv ℝ B p = (fderiv ℝ D (H p)).comp L := by
    rw [hB]
    exact (hp.hasFDerivAt.comp p (hH p)).fderiv
  have hSmooth : ContDiffAt ℝ 2 D (H z) :=
    rateEntry_contDiffAt_coords c i j (by simpa only [H, hCoords] using h) 2
  have hNear : ∀ᶠ p in 𝓝 z, DifferentiableAt ℝ D (H p) :=
    (hH z).continuousAt.tendsto.eventually
      ((hSmooth.eventually (by norm_num)).mono fun _ hp => hp.differentiableAt (by norm_num))
  have hBA : ContDiffAt ℝ 2 B z := by
    rw [hB]
    have hHA : ContDiffAt ℝ 2 H z := by
      rw [show H = fun p => H 0 + L p from funext hAffine]
      exact contDiffAt_const.add L.contDiff.contDiffAt
    exact hSmooth.comp z hHA
  have hDAt := (ContinuousLinearMap.apply ℝ ℝ (L v)).hasFDerivAt.comp z
    ((hSmooth.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt.comp z (hH z))
  have hBAt := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
    (hBA.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hNearEq : (fun p => fderiv ℝ B p v) =ᶠ[𝓝 z] fun p => fderiv ℝ D (H p) (L v) :=
    hNear.mono fun p hp => congrArg (fun K : FieldInput →L[ℝ] ℝ => K v) (hFirst p hp)
  have hSecond := hBAt.unique (hDAt.congr_of_eventuallyEq hNearEq)
  rw [hW u, hW v]
  exact ⟨congrArg (fun K : FieldInput →L[ℝ] ℝ => K v)
    (hFirst z (hSmooth.differentiableAt (by norm_num))),
    congrArg (fun K : FieldInput →L[ℝ] ℝ => K u) hSecond⟩

end QG.Scalar.Fields
