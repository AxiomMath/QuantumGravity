import QG.Scalar.Geometry.Dirichlet.FieldResidual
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


open Matrix QG.Geometry.Hamiltonian

open private rateEntry_contDiffAt_coords from QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff
open private values_shift_zero from QG.Scalar.Geometry.MassVariation.RateExpansionFirst

theorem flight_frame_value_derivatives (c : Constants) (i j : RateIndex) (u v : ValueCoordinates) :
    let f := fun w => rateEntry c (DensityValues.ofCoords w) i j
    ∀ F ∈ ({f, (fun z => fderiv ℝ f z v), (fun z => fderiv ℝ (fderiv ℝ f) z u v)} :
      Set (ValueCoordinates → ℝ)),
      ContinuousAt F flatValues.coords ∧
      Coefficient (fun z x => F (fieldValues c z x).coords) := by
  intro f F hF
  let U := DensityValues.ofCoords u
  let V := DensityValues.ofCoords v
  have hOf (H : DensityValues) : DensityValues.ofCoords H.coords = H := by cases H; rfl
  have hEval (H : DensityValues) : rateEntry c H i j = f H.coords :=
    congrArg (fun K => rateEntry c K i j) (hOf H).symm
  have hShift (H : DensityValues) (w : ValueCoordinates) (t : ℝ) :
      (H.shiftBy (DensityValues.ofCoords w) t).coords = H.coords + t • w := rfl
  have hSmooth (w : ValueCoordinates) (hw : 0 < (DensityValues.ofCoords w).metric.det) :
      ContDiffAt ℝ 2 f w := rateEntry_contDiffAt_coords c i j hw 2
  have hPath (w q : ValueCoordinates) : HasDerivAt (fun t : ℝ => w + t • q) q 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add w
  have hFirst (w : ValueCoordinates) (hw : 0 < (DensityValues.ofCoords w).metric.det) :
      deriv (fun t : ℝ => f (w + t • v)) 0 = fderiv ℝ f w v :=
    (((hSmooth w hw).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (hPath w v) (by simp)).deriv
  have hSecond (w : ValueCoordinates) (hw : 0 < (DensityValues.ofCoords w).metric.det) :
      deriv (fun s : ℝ => deriv (fun t : ℝ => f (w + s • u + t • v)) 0) 0 =
        fderiv ℝ (fderiv ℝ f) w u v := by
    have hPathTendsto : Tendsto (fun s : ℝ => w + s • u) (𝓝 0) (𝓝 w) := by
      simpa only [zero_smul, add_zero] using (hPath w u).continuousAt.tendsto
    have hNear : ∀ᶠ s : ℝ in 𝓝 0, 0 < (DensityValues.ofCoords (w + s • u)).metric.det :=
      hPathTendsto.eventually ((isOpen_lt continuous_const valueCoord_det_continuous).mem_nhds hw)
    have hEq : (fun s : ℝ => deriv (fun t : ℝ => f (w + s • u + t • v)) 0) =ᶠ[𝓝 0]
        fun s => fderiv ℝ f (w + s • u) v :=
      hNear.mono fun s hs => hFirst (w + s • u) hs
    rw [hEq.deriv_eq]
    have hEvalDeriv := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp w
      ((hSmooth w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
    exact (hEvalDeriv.comp_hasDerivAt_of_eq 0 (hPath w u) (by simp)).deriv
  have hPos : ∀ᶠ p in 𝓝 (0 : FieldInput), ∀ x, 0 < (fieldValues c p x).metric.det := by
    obtain ⟨r, hr, hrPos⟩ := fieldValues_det_pos_small c
    exact Metric.eventually_nhds_iff.mpr
      ⟨r, hr, fun p hp => hrPos p (by simpa only [dist_zero_right] using hp)⟩
  have hFlat (x : Space3) : fieldValues c 0 x = fieldValues c 0 0 :=
    (fieldValues_zero c x).trans (fieldValues_zero c 0).symm
  have hDet : 0 < (DensityValues.ofCoords flatValues.coords).metric.det := by
    rw [hOf]
    change 0 < (1 : Mat3).det
    simp
  have hF2 := hSmooth flatValues.coords hDet
  have hF1 := hF2.fderiv_right (m := 1) (by norm_num)
  have hDetV : 0 < ((fieldValues c 0 0).shiftBy V 0).metric.det := by
    rw [values_shift_zero]
    exact fieldValues_origin_det c
  have hFirstCoeff : Coefficient (fun p x => fderiv ℝ f (fieldValues c p x).coords v) := by
    have h := ((fieldValueFamily c).shiftBy V).pair hDetV c (rateBasis i) (rateBasis j)
    refine (h.derivative ?_).congr ?_
    · intro t x
      change rateEntry c ((fieldValues c 0 x).shiftBy V t) i j =
        rateEntry c ((fieldValues c 0 0).shiftBy V t) i j
      rw [hFlat x]
    · filter_upwards [hPos] with p hp x
      change deriv (fun t => rateEntry c ((fieldValues c p x).shiftBy V t) i j) 0 = _
      simp only [hEval, V, hShift]
      exact hFirst _ (by simpa only [hOf] using hp x)
  have hDetUV : 0 < (((fieldValues c 0 0).shiftBy U 0).shiftBy V 0).metric.det := by
    simpa only [values_shift_zero] using fieldValues_origin_det c
  have hSecondCoeff :
      Coefficient (fun p x => fderiv ℝ (fderiv ℝ f) (fieldValues c p x).coords u v) := by
    have h := (((fieldValueFamily c).shiftBy U).shiftBy V).pair hDetUV c (rateBasis i) (rateBasis j)
    have hInner := h.derivative (by
      intro t x
      change rateEntry c (((fieldValues c 0 x).shiftBy U 0).shiftBy V t) i j =
        rateEntry c (((fieldValues c 0 0).shiftBy U 0).shiftBy V t) i j
      rw [hFlat x])
    refine (hInner.derivative ?_).congr ?_
    · intro s x
      apply congrArg (fun g : ℝ → ℝ => deriv g 0)
      funext t
      change rateEntry c (((fieldValues c 0 x).shiftBy U s).shiftBy V t) i j =
        rateEntry c (((fieldValues c 0 0).shiftBy U s).shiftBy V t) i j
      rw [hFlat x]
    · filter_upwards [hPos] with p hp x
      change deriv (fun s => deriv (fun t =>
        rateEntry c (((fieldValues c p x).shiftBy U s).shiftBy V t) i j) 0) 0 = _
      simp only [hEval, U, V, hShift]
      exact hSecond _ (by simpa only [hOf] using hp x)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
  rcases hF with rfl | rfl | rfl
  · refine ⟨hF2.continuousAt, ?_⟩
    exact (fieldRateCoefficient c i j).congr (.of_forall fun p x => hEval (fieldValues c p x))
  · exact ⟨hF1.continuousAt.clm_apply continuousAt_const, hFirstCoeff⟩
  · exact ⟨((hF1.continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const).clm_apply continuousAt_const, hSecondCoeff⟩

end QG.Scalar.Fields
