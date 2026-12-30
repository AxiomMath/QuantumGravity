import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFieldLabel
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationControl

/-! The Hamiltonian vector in the real screen and its tested
bounds on the order-two cap. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open QG.Scalar.Geometry (xNorm_nonneg)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

theorem orbit_point_screen (x : E) : orbitPoint (screen_valid x) = x :=
  Subtype.ext (screen_rep x)

theorem orbit_control_point {W : Space3 → ℝ} (hW : Measurable W)
    {x : Amp} (hx : Amplitude x) {R : ℝ} (hR : 0 ≤ R) :
    OrbitControl W (orbitPoint hx) R ↔
      Amplitude (weightAmp W x) ∧ normAmp (weightAmp W x) ≤ R := by
  have he : weightAmp W (frameRep (orbitPoint hx)) =ᵐ[volume] weightAmp W x :=
    (orbit_point_rep hx).mono fun p hp => congrArg (fun z => (W p : ℂ) • z) hp
  rw [orbit_control_iff hW _ hR,amplitude_congr he,normAmp_congr he]

theorem orbit_control_order (k : ℕ) {x : Amp} (hx : Amplitude x) {R : ℝ} (hR : 0 ≤ R) :
    OrbitControl (orbitOrder k) (orbitPoint hx) R ↔ X k x ∧ xNorm k x ≤ R := by
  rw [orbit_control_point (orbit_order_measurable k) hx hR,orbit_order_apply]
  rfl

namespace OrbitBank

def speed (S : OrbitBank) (c : Constants) (x : E) : E :=
  ⟨ampLp (S.field c x), by
    by_cases h : Amplitude (S.field c x)
    · exact (orbitPoint h).property
    · rw [ampLp,dite_eq_right h]
      exact screenSpace.zero_mem⟩

theorem speed_point (S : OrbitBank) (c : Constants) (x : E) (h : Amplitude (S.field c x)) :
    S.speed c x = orbitPoint h := rfl

theorem field_valid (S : OrbitBank) (c : Constants) {x : Amp}
    (hx : Amplitude x) (hx₂ : X 2 x) : Amplitude (S.field c (orbitPoint hx)) :=
  ((field_size c).choose_spec.2 S hx hx₂).1

theorem speed_lipschitz (S : OrbitBank) (c : Constants) {r : ℝ} (hr : 0 ≤ r)
    (u v : E) (hu : OrbitControl (orbitOrder 2) u r) (hv : OrbitControl (orbitOrder 2) v r) :
    ‖S.speed c u - S.speed c v‖ ≤ (field_lipschitz c).choose * r * ‖u-v‖ := by
  have hx := screen_valid u
  have hy := screen_valid v
  rw [← orbit_point_screen u] at hu ⊢
  rw [← orbit_point_screen v] at hv ⊢
  obtain ⟨hx₂,hxr⟩ := (orbit_control_order 2 hx hr).mp hu
  obtain ⟨hy₂,hyr⟩ := (orbit_control_order 2 hy hr).mp hv
  have hF := S.field_valid c hx hx₂
  have hG := S.field_valid c hy hy₂
  rw [S.speed_point c _ hF,S.speed_point c _ hG,← orbit_point_sub hF hG,orbit_point_norm,
    ← orbit_point_sub hx hy,orbit_point_norm]
  exact (field_lipschitz c).choose_spec.2 S hx hy hx₂ hy₂ hxr hyr

end OrbitBank

end QG.Scalar.Dynamics.Einstein
