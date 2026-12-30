import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalTangent

/-! The free tangent is implemented by the identity. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)

set_option autoImplicit false

/-- The identity on the amplitude screen and on the physical Hilbert space
satisfies the fitted tangent conditions on any filter. -/
theorem fittedTangentAt_refl {H : Hilbert} (S : Sectors H) (l : Filter ℕ) :
    FittedTangentAt S (fun _ => LinearIsometryEquiv.refl ℂ H.E) l := by
  refine ⟨fun _ => ContinuousLinearEquiv.refl ℝ amplitudeSpace,
    LinearIsometryEquiv.refl ℂ amplitudeSpace, 1, fun _ _ _ => rfl,
    fun _ => tendsto_const_nhds, Eventually.of_forall (fun _ => ?_), ?_⟩
  · exact ContinuousLinearMap.norm_id_le
  · apply Eventually.of_forall
    intro n f g hf hg h v
    have hLp : ampLp f = ampLp g := congrArg Subtype.val h
    have hae : f =ᵐ[volume] g := by
      apply (frameRep_ampLp hf).symm.trans
      rw [hLp]
      exact frameRep_ampLp hg
    exact congrArg (fun D : Unitary H H => D v) (S.displacement_congr hf hg hae).symm

end QG.Scalar.Dynamics.Radiation
