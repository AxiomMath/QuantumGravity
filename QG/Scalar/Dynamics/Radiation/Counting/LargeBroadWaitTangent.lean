import QG.Scalar.BlackHoles.Records.Release.OldRegisterMovingFree
import QG.Scalar.Fields.Operators.FreeFlightDerivative
import QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalTangent

/-! The tangent of a free wait on the entire screened amplitude space. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Spectral QG.Scalar.Fields
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open QG.Scalar.Records.OldRegister (rep movingFreeFlight movingFreeFlight_apply movingFreeFlight_isometry)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false

local instance (V : Submodule ℂ amplitudeSpace) : NormedAddCommGroup V :=
  V.normedAddCommGroup

local instance (V : Submodule ℂ amplitudeSpace) : NormedSpace ℂ V := V.normedSpace

private theorem flightPoint_eq_iff {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    amplitudePoint hf = amplitudePoint hg ↔ f =ᵐ[volume] g := by
  constructor
  · intro h
    have hLp : ampLp f = ampLp g := congrArg Subtype.val h
    apply (frameRep_ampLp hf).symm.trans
    rw [hLp]
    exact frameRep_ampLp hg
  · intro h
    exact Subtype.ext (frameRep_ext ((frameRep_ampLp hf).trans (h.trans (frameRep_ampLp hg).symm)))

private def broadFlightMap (T : ℝ) : amplitudeSpace →ₗᵢ[ℂ] amplitudeSpace := by
  let A : (⊤ : Submodule ℂ amplitudeSpace) →ₗᵢ[ℂ] amplitudeSpace :=
    { toLinearMap := (movingFreeFlight ⊤ T).toLinearMap
      norm_map' := (AddMonoidHomClass.isometry_iff_norm (movingFreeFlight ⊤ T)).mp
        (movingFreeFlight_isometry ⊤ T) }
  let B : amplitudeSpace →ₗᵢ[ℂ] (⊤ : Submodule ℂ amplitudeSpace) :=
    { toLinearMap := (Submodule.topEquiv (R := ℂ) (M := amplitudeSpace)).symm.toLinearMap
      norm_map' := fun _ => rfl }
  exact A.comp B

private theorem broadFlightMap_point (T : ℝ) {f : Amp} (hf : Amplitude f) :
    broadFlightMap T (amplitudePoint hf) = amplitudePoint (freeFlight_valid T hf) := by
  change movingFreeFlight ⊤ T ⟨amplitudePoint hf,trivial⟩ = _
  rw [movingFreeFlight_apply]
  apply (flightPoint_eq_iff _ _).mpr
  have hRep : rep (amplitudePoint hf) =ᵐ[volume] f := frameRep_ampLp hf
  filter_upwards [hRep] with k hk
  funext i
  simp only [freeFlight,congrFun hk i]

private def broadFlightEquiv (T : ℝ) : amplitudeSpace ≃ₗᵢ[ℂ] amplitudeSpace :=
  LinearIsometryEquiv.ofSurjective (broadFlightMap T) fun u => by
    obtain ⟨f,hf,hfPoint⟩ := point_repr u
    refine ⟨amplitudePoint (freeFlight_valid (-T) hf),?_⟩
    rw [broadFlightMap_point,← hfPoint]
    apply (flightPoint_eq_iff _ _).mpr
    have h : freeFlight T (freeFlight (-T) f) = f := by
      rw [← freeFlight_add_time,neg_add_cancel,freeFlight_zero]
    exact ae_of_all _ (congrFun h)

/-- Physical free flight implements the constant unitary tangent on amplitudes. -/
theorem fittedTangentAt_free {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (T : ℝ) (l : Filter ℕ) :
    FittedTangentAt S (fun _ => translations x.F.charge c.hbar (-T,0)) l := by
  let P := broadFlightEquiv T
  let Q := P.toContinuousLinearEquiv.restrictScalars ℝ
  refine ⟨fun _ => Q,P,1,?_,fun _ => tendsto_const_nhds,Eventually.of_forall (fun _ => ?_),?_⟩
  · intro n u v
    change (⟪P u,P v⟫_ℂ).im = _
    rw [P.inner_map_map]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖P.symm u‖ ≤ 1*‖u‖
    rw [P.symm.norm_map,one_mul]
  · apply Eventually.of_forall
    intro n f g hf hg h v
    change broadFlightMap T (amplitudePoint hf) = amplitudePoint hg at h
    rw [broadFlightMap_point] at h
    have hD := S.displacement_congr (freeFlight_valid T hf) hg ((flightPoint_eq_iff _ _).mp h)
    rw [translations_time,translations_time,hF,← hD]
    exact (S.free_displacement c.quantum T hf v).symm

end QG.Scalar.Dynamics.Radiation
