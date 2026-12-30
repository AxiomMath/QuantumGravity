import QG.Scalar.Fields.Flight.Screen.FlightFrameSlab
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysicalMap
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysicalEq

/-! The screened logarithm is a fixed bounded real-linear function
of the logarithm of the actual conformal multiplier in supremum norm. -/

noncomputable section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ComplexConjugate Convolution

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_multiplier :
    ∃ L : (Space3 →ᵇ ℝ) →L[ℝ] (FrameOp),
    ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
      {B : SeedBox e hχ b τ center} {θ : Param} {t D : ℝ} {A : FrameOp},
    FlightFrameLogAt B θ t D A →
    ∀ g : Space3 →ᵇ ℝ, (∀ z, z ≠ 0 → g z = Real.log ((B.A θ).ψ (t,‖z‖)^4)) → L g = A := by
  obtain ⟨C,hC⟩ := flight_frame_physical_map
  obtain ⟨U,V,hU,hV,_⟩ := flight_frame_slots
  let X (a : Component) : amplitudeSpace →L[ℝ] FourierLp :=
    (ContinuousLinearMap.proj a).comp (U.restrictScalars ℝ)
  let M (g : Space3 →ᵇ ℝ) (a : Component) := C (flightFrameScale a • g)
  let Y : (Space3 →ᵇ ℝ) →ₗ[ℝ] (amplitudeSpace →L[ℝ] Component → FourierLp) :=
    { toFun := fun g => ContinuousLinearMap.pi fun a => (M g a).comp (X a)
      map_add' := fun f g => by
        apply ContinuousLinearMap.ext
        intro u
        funext a
        change M (f+g) a (X a u) = M f a (X a u) + M g a (X a u)
        rw [show M (f+g) a = M f a + M g a by simp only [M,smul_add,map_add]]
        rfl
      map_smul' := fun r g => by
        apply ContinuousLinearMap.ext
        intro u
        funext a
        change M (r • g) a (X a u) = r • M g a (X a u)
        rw [show M (r • g) a = r • M g a by simp only [M,smul_comm (flightFrameScale a) r,map_smul]]
        rfl }
  have hY (g : Space3 →ᵇ ℝ) : ‖Y g‖ ≤ ‖C‖ * ‖U‖ * ‖g‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖C‖ * ‖U‖ * ‖g‖ * ‖u‖)).2
    intro a
    have hA : ‖flightFrameScale a‖ ≤ 1 := by
      rcases a with a|a <;> norm_num [flightFrameScale]
    have hM : ‖M g a‖ ≤ ‖C‖ * ‖g‖ := by
      refine (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hA
    change ‖M g a (U u a)‖ ≤ _
    exact ((M g a).le_opNorm _).trans ((mul_le_mul hM
      ((norm_le_pi_norm (U u) a).trans (U.le_opNorm u)) (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
  let W : (Space3 →ᵇ ℝ) →L[ℝ] amplitudeSpace →L[ℝ] Component → FourierLp :=
    LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := Space3 →ᵇ ℝ)
      (F := amplitudeSpace →L[ℝ] Component → FourierLp) Y (‖C‖ * ‖U‖) hY
  let L := (ContinuousLinearMap.compL ℝ amplitudeSpace (Component → FourierLp) amplitudeSpace
    (V.restrictScalars ℝ)).comp W
  refine ⟨L,?_⟩
  intro c x e χ hχ b τ center B θ t D A hA g hg
  obtain ⟨_,d,hd,he,_,hk,_⟩ := hA
  have hPhysical (a) (v : FourierLp) : ⇑(M g a v) =ᵐ[volume]
      radialAngularProductSpectrum (d a) (fun k => conj (v (-k))) := by
    apply flight_frame_physical_eq (p := flightFrameScale a • g) (hd a).1 (hd a).2 _ (hC _)
    intro z hz
    rw [he a z hz,BoundedContinuousFunction.smul_apply,smul_eq_mul,hg _ hz]
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply frameRep_ext
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  have hEntries (a) : ⇑(Y g u a) =ᵐ[volume]
      radialAngularProductSpectrum (d a) (fun p => conj (frameRep u.val (-p) a)) := by
    refine (hPhysical a (U u a)).trans ?_
    have hu : (fun p => conj (U u a (-p))) =ᵐ[volume] fun p => conj (frameRep u.val (-p) a) :=
      (hNeg.ae (hU u a)).mono fun _ h => congrArg conj h
    unfold radialAngularProductSpectrum
    rw [convolution_congr _ EventuallyEq.rfl hu]
  change frameRep (V (Y g u)).val =ᵐ[volume] frameRep (A u).val
  filter_upwards [hV (Y g u),hk u,ae_all_iff.2 hEntries] with k hv hA' hCols
  exact hv.trans ((congrArg (radialMeshFibreProjection k) (funext hCols)).trans hA'.symm)

end QG.Scalar.Fields
