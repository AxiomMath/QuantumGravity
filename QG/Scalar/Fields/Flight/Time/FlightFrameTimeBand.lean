import QG.Scalar.Fields.Flight.Time.FlightFrameRestore

/-! The fixed band in a restored physical velocity acts by a
contraction. It commutes with strong differentiation of its input. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open private annulus_indicator_valid annulus_indicator_contracts
  from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private amplitude_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem flight_frame_time_band (c : Constants) (l : ℝ) :
    ∃ A : amplitudeSpace →L[ℝ] RealFrameAmbient, ‖A‖ ≤ 1 ∧
      ∀ u, let f := toAmp c (flightFrameRestore c l u)
        Amplitude f ∧ A u = ampLp f := by
  let S := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  let f := fun u : amplitudeSpace => S.indicator (frameRep u.val)
  have hf (u) : Amplitude (f u) :=
    annulus_indicator_valid hS (flight_frame_rep u).choose
  let A : amplitudeSpace →ₗ[ℂ] RealFrameAmbient :=
    { toFun := fun u => ampLp (f u)
      map_add' := by
        intro u v
        rw [← ampLp_add (hf u) (hf v)]
        refine ampLp_congr (hf _) (amplitude_add (hf u) (hf v)) ?_
        filter_upwards [frameRep_add u.val v.val] with k hk
        change S.indicator (frameRep (u.val+v.val)) k = f u k + f v k
        by_cases h : k ∈ S <;> simp [f,h,hk]
      map_smul' := by
        intro a u
        rw [RingHom.id_apply,← ampLp_smul _ (hf u)]
        refine ampLp_congr (hf _) (amplitude_smul _ (hf u)) ?_
        filter_upwards [frameRep_smul a u.val] with k hk
        change S.indicator (frameRep (a • u.val)) k = a • f u k
        by_cases h : k ∈ S <;> simp [f,h,hk] }
  have hA (u) : ‖A u‖ ≤ 1 * ‖u‖ := by
    obtain ⟨hu,he⟩ := flight_frame_rep u
    have hNorm : normAmp (frameRep u.val) = ‖u‖ :=
      (ampLp_norm hu).symm.trans (congrArg norm (congrArg Subtype.val he))
    change ‖ampLp (f u)‖ ≤ _
    rw [ampLp_norm (hf u),one_mul,← hNorm]
    exact annulus_indicator_contracts hS hu
  let P := (A.restrictScalars ℝ).mkContinuous 1 hA
  refine ⟨P,ContinuousLinearMap.opNorm_le_bound _ zero_le_one hA,?_⟩
  intro u g
  have he : g =ᵐ[volume] f u := toAmp_toEnergy c _
  have hg := amplitude_ae (hf u) he.symm
  exact ⟨hg,ampLp_congr (hf u) hg he.symm⟩

end QG.Scalar.Fields
