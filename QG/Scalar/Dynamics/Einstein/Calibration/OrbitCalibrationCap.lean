import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGrowth

/-! The common small cap and all the simultaneous growth
inequalities are consequences of the physical field estimates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open QG.Scalar.Geometry (xNorm_nonneg)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

namespace OrbitBank

variable {r : ℝ}

private theorem control_screen (k : ℕ) {u : E} (hr : 0 ≤ r)
    (hu : OrbitControl (orbitOrder k) u r) : X k (frameRep u) ∧ xNorm k (frameRep u) ≤ r := by
  apply (orbit_control_order k (screen_valid u) hr).mp
  rwa [orbit_point_screen]

theorem speed_cap (S : OrbitBank) (hr : Small c r)
    (u : E) (hu : OrbitControl (orbitOrder 2) u r) :
    OrbitControl (orbitOrder 2) (S.speed c u) (r/4) := by
  obtain ⟨hx₂,hxr⟩ := control_screen 2 hr.pos.le hu
  have hx := screen_valid u
  have h := (field_order c 2).choose_spec.2 S hx hx₂ hx₂
  rw [← orbit_point_screen u, S.speed_point c _ (S.field_valid c hx hx₂)]
  refine (orbit_control_order 2 _ (div_nonneg hr.pos.le (by norm_num))).mpr ⟨h.1,h.2.trans ?_⟩
  have hg := (mul_le_mul_of_nonneg_left hxr (growth_nonneg c 2)).trans hr.cap
  exact (mul_le_mul hg hxr (xNorm_nonneg _ _) (by norm_num)).trans_eq (by ring)

theorem speed_growth (S : OrbitBank) (hr : Small c r)
    (x : Amp) (u : E) (hu : OrbitControl (orbitOrder 2) u r)
    (k : ℕ) (R : ℝ) (hR : allowance r x k ≤ R) (hk : OrbitControl (testWeight k) u R) :
    OrbitControl (testWeight k) (S.speed c u) (rate c r k * R) := by
  obtain ⟨hx₂,hxr⟩ := control_screen 2 hr.pos.le hu
  have hx := screen_valid u
  have hR₀ := (allowance_nonneg hr.pos.le x k).trans hR
  have hp := mul_nonneg (rate_nonneg c hr.pos.le k) hR₀
  rw [← orbit_point_screen u, S.speed_point c _ (S.field_valid c hx hx₂)]
  cases k with
  | zero =>
    obtain ⟨hi,hN⟩ := (orbit_control_iff orbit_infra_measurable u hR₀).mp hk
    have h := (field_infrared c).choose_spec.2 S hx hx₂ hi
    refine (orbit_control_point orbit_infra_measurable _ hp).mpr ⟨h.1,h.2.trans ?_⟩
    have h₁ : r ≤ R := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hR
    have h₂ := add_le_add (hxr.trans h₁) hN
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hxr (inverseGrowth_nonneg c)) h₂
      (add_nonneg (xNorm_nonneg _ _) (Real.sqrt_nonneg _)) (mul_nonneg
        (inverseGrowth_nonneg c) hr.pos.le)).trans_eq (by rw [rate]; ring)
  | succ k =>
    obtain ⟨hxk,hkR⟩ := control_screen k hR₀ hk
    have h := (field_order c k).choose_spec.2 S hx hx₂ hxk
    exact (orbit_control_order k _ hp).mpr ⟨h.1,h.2.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hxr (growth_nonneg c k)) hkR
        (xNorm_nonneg _ _) (mul_nonneg (growth_nonneg c k) hr.pos.le))⟩

end OrbitBank

end QG.Scalar.Dynamics.Einstein
