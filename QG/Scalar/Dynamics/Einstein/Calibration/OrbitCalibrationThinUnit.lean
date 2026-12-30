import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationUnit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinPlaneSlot
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinPairs
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationClipBound

/-! The seven polynomial legs in the first variation. When both
taper readings are stationary only these legs contribute. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

open ContinuousMultilinearMap

set_option backward.defeqAttrib.useBackward true in
theorem orbit_unit_first (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (x v : E) :
    fderiv ℝ (orbitUnit c j hℓ) x v =
      fderiv ℝ (orbitClip j) x v * orbitAnchorForm c j hℓ (fun _ => x) (fun _ => x) +
      orbitClip j x *
        ((∑ i, orbitAnchorForm c j hℓ (orbitSlot x i v) (fun _ => x)) +
         ∑ i, orbitAnchorForm c j hℓ (fun _ => x) (orbitSlot x i v)) := by
  rw [orbitUnit,orbit_diagonal_first (orbit_normalized_smooth c j hℓ),orbitNormalized,
    orbit_smul_first (orbit_clip_smooth j) (orbit_bare_smooth c j hℓ),orbit_bare_first]
  rw [show (orbitClip j • orbitBare c j hℓ) x = orbitClip j x • orbitBare c j hℓ x from rfl]
  simp only [add_apply,smul_apply,sum_apply,smul_eq_mul,
    orbitBare,orbitPower,orbitDiagonal,Finset.mul_sum,mul_add]
  ring

theorem orbit_unit_thin (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) :
    ∃ C ≥ (0:ℝ), ∀ (x : E) {v : Amp} (hv : Amplitude v) {A : Set Space3},
      MeasurableSet A → volume A < ⊤ → (∀ k ∉ A, v k = 0) →
      fderiv ℝ (orbitClip j) x (orbitPoint hv) = 0 →
      |fderiv ℝ (orbitUnit c j hℓ) x (orbitPoint hv)| ≤
        C * (Real.sqrt (volume.real A) * normAmp v * ‖x‖^6) := by
  obtain ⟨K,hK,hR⟩ := orbit_clip_bound j
  obtain ⟨C,hC,hPair⟩ := orbit_anchor_thin_pair c j hℓ
  obtain ⟨D,hD,hPlane⟩ := orbit_anchor_thin_plane c j hℓ
  refine ⟨K * (4*C + 3*D),by positivity,?_⟩
  intro x v hv A hA hV hs hZero
  rw [orbit_unit_first,hZero,zero_mul,zero_add,abs_mul]
  refine (mul_le_mul (hR _) ((abs_add_le _ _).trans
    (add_le_add (orbit_slot_sum_bound fun i => hPair x i hv hA hV hs)
      (orbit_slot_sum_bound fun i => hPlane x i hv hA hV hs))) (abs_nonneg _) hK).trans_eq ?_
  push_cast
  ring

def orbitThinPrice (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) : ℝ := (orbit_unit_thin c j hℓ).choose

theorem orbit_thin_price_nonneg (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) :
    0 ≤ orbitThinPrice c j hℓ := (orbit_unit_thin c j hℓ).choose_spec.1

end QG.Scalar.Dynamics.Einstein
