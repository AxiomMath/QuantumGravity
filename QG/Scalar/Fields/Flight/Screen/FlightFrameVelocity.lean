import QG.Scalar.Fields.Flight.Time.FlightFrameRestore
import QG.Scalar.Fields.Flight.Screen.FlightFramePairing
import QG.Scalar.Fields.Flight.Screen.TTMomentumCoordinates

/-! Transfer the projected complex defect to the forced real Hamilton equation.
The derivative of the same inverse occurs in the two phases. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

/-- The projected left symbol acts before the inverse. The real phase
rotation by -i is also performed before this generally real-linear map. -/
def flightFrameVelocity (c : Constants) (l : ℝ) (P B : FrameOp) (a : ℂ)
    (m G : amplitudeSpace) : Amp :=
  flightFrameRestore c l (B (a • m) + P (a • (-Complex.I • G)))

theorem flight_frame_velocity {c : Constants} (F : EinsteinFlow c)
    {l R : ℝ} (hl : 1 ≤ l) {z : ℝ → Amp}
    {t : ℝ} (hBall : inBall F.gradient.radius (z t)) (hz : SmoothEnergy (z t))
    {T : ℝ → Tangent} {P : ℝ → FrameOp} {B : FrameOp} {a : ℂ} (ha : ‖a‖ = 1)
    {m : ℝ → amplitudeSpace} {w : amplitudeSpace}
    (hP : HasDerivAt P B t) (hB : ‖P t‖ ≤ R) (hm : HasDerivAt m w t)
    (hInv : ∀ᶠ s in 𝓝 t, ∃ h : Amplitude ((T s).inverse (a • frameRep (m s).val)),
      amplitudePoint h = P s (a • m s)) :
    let v := fun s => flightFrameSeed c (T s) l (a • frameRep (m s).val)
    let H := vectorField (F.gradient.linearization (z t) (v t))
    let W := fun G => flightFrameVelocity c l (P t) B a (m t) G
    let force := W (Complex.I • w) - H
    SmoothEnergy (v t) ∧ SmoothEnergy force ∧
    (∀ j, HasDerivAt (coordinates j ∘ v) (coordinates j H + coordinates j force) t) ∧
    ∀ G, normAmp force ≤ Real.sqrt c.hbar * l^2 * (R * ‖Complex.I • w - G‖) +
      normAmp (W G - H) := by
  intro v H W force
  obtain ⟨hSmooth,hScale,hRestore⟩ := flight_frame_restore c hl
  obtain ⟨hv,hdv⟩ := hRestore a hP hm hInv
  have hH : SmoothEnergy H := tangent_vectorField_smooth
    (F.gradient.linearization_smoothEnergy hBall hz hv)
  have hW (G) : SmoothEnergy (W G) := hSmooth _
  refine ⟨hv,fun j => x_sub (hW _ j) (hH j),?_,?_⟩
  · intro j
    have he : -Complex.I • (Complex.I • w) = w := by
      rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
    dsimp only [force]
    rw [coordinates_sub (hW _ j) (hH j),add_sub_cancel]
    dsimp only [W,flightFrameVelocity]
    rw [he]
    exact hdv j
  intro G
  refine (flight_frame_triangle (X_zero_iff.mp (hW _ 0)) (X_zero_iff.mp (hW G 0))
    (X_zero_iff.mp (hH 0))).trans (add_le_add ?_ le_rfl)
  dsimp only [W,flightFrameVelocity]
  refine (hScale _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he : a • (-Complex.I • (Complex.I • w)) - a • (-Complex.I • G) =
      a • (-Complex.I • (Complex.I • w - G)) := by rw [smul_sub (-Complex.I),smul_sub a]
  rw [add_sub_add_left_eq_sub,← map_sub,he]
  refine ((P t).le_opNorm _).trans ?_
  rw [norm_smul,norm_smul,ha,norm_neg,Complex.norm_I,one_mul,one_mul]
  exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)

end QG.Scalar.Fields
