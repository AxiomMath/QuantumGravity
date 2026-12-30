import QG.Scalar.Dynamics.Einstein.Rotations.RotationProduct
import QG.Scalar.Dynamics.Einstein.MarkedWords.ScreenTangent
import QG.Scalar.Dynamics.Einstein.Rotations.ScreenFlow

/-! The screened inverse limit and covariance give the two-sided
amplitude tangent of the leading quantum propagator. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry (amplitudePoint tangentInv TangentBound)

set_option autoImplicit false
set_option maxHeartbeats 900000

theorem ScreenFlow.rotation {H : Hilbert} {S : Sectors H} {V : ℕ → Unitary H H}
    (h : ScreenFlow S V) :
    ∃ R, RotationLimit R ∧ ∀ᶠ n in atTop, ImplementsCut S (V n) (R n) := by
  obtain ⟨T,hT,hInv,hBound,hCov⟩ := h
  let R (n : ℕ) := screenTangent (T n) (hT n)
  have hB : ∀ᶠ n in atTop, TangentBound 2 (R n) :=
    hBound.mono fun n hn => screenTangent_bound (T n) (hT n) (by norm_num) hn
  have hInverse : RotationLimit (fun n => tangentInv (R n)) := by
    refine ⟨⟨2,hB.mono fun _ hn => ⟨hn.1,fun u hu => (hn.2 u hu).symm⟩⟩,?_⟩
    intro u hu
    have limit := (hInv (amplitudePoint hu)).sub_const (amplitudePoint hu) |>.norm
    rw [sub_self,norm_zero] at limit
    refine limit.congr fun n => ?_
    rw [← screenTangent_inverse_point (T n) (hT n) hu]
    have hv : Amplitude ((R n).inverse u) := screenTangent_inverse_amplitude _ _ _
    change ‖ampLp ((R n).inverse u) - ampLp u‖ = normAmp ((R n).inverse u - u)
    rw [← ampLp_sub hv hu,ampLp_norm (amplitude_sub hv hu)]
  refine ⟨R,hInverse.symm,?_⟩
  filter_upwards [hCov] with n hn
  exact screenTangent_implements (T n) (hT n) S (V n) hn

theorem RotationLimit.congr {R R' : ℕ → Tangent} (h : RotationLimit R)
    (he : R =ᶠ[atTop] R') : RotationLimit R' := by
  obtain ⟨⟨K,hK⟩,hL⟩ := h
  refine ⟨⟨K,?_⟩,fun u hu => (hL u hu).congr' ?_⟩
  · filter_upwards [hK,he] with n hn hn'
    rwa [← hn']
  · exact he.mono fun _ hn => congrArg (fun T : Tangent => normAmp (T.direct u - u)) hn

end QG.Scalar.Dynamics.Einstein
