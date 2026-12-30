import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledEdge
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge

/-! `sp:II:dy:fit`. For a uniform pointwise density price use the actual tapered wave at
both occurrences of the physical center. Its whole intensity is bounded before the choice
of width or degree. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Fields QG.Scalar.Laboratory Canonical.CellRegion
open Geometry.Dirichlet
open private edgeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- For any prescribed strong radius at the localizers, choose a
single upper bound on the trial parameter before choosing the stage. -/
theorem opening_mass_cap (c : Constants) {r : ℝ} (hr : 0 < r) :
    ∃ a₀ > (0:ℝ), ∀ {a : ℝ}, 0 < a → a ≤ a₀ →
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
      let T := newtonEdgeOperators c F j hj hq ℓ hℓ
      ∀ x : ↥freeSpace, ‖x‖ ≤ 3 * Real.sqrt (c.mass*a) →
        (∀ b, ‖T.localize b x‖ ≤ r) ∧
        ∀ {ε : ℝ}, 0 < ε → ∀ (N : ℕ) (β : ℝ),
          (∀ b, |trialEinsteinDensity c N β (T.localize b x)| ≤ ε) →
            |trialEinsteinCenterMass T c N β x| ≤ ε := by
  obtain ⟨s,_,hs,_,_,edge⟩ := newton_scaled_edge c hr
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  refine ⟨(s/3)^2 / c.mass,by positivity,?_⟩
  intro a ha ha₀ F j hj q hq ℓ hℓ hℓ₁ T x hx
  have hS : ‖x‖ ≤ s := by
    have h : Real.sqrt (c.mass*a) ≤ s/3 :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, (mul_comm c.mass a).trans_le ((le_div_iff₀ hm).mp ha₀)⟩)
    linarith only [h,hx]
  obtain ⟨y,hy,he⟩ := freeSpace_realize x.property
  have hPoint : newtonPoint y = x := (newton_point_eq hy).trans (Subtype.ext he)
  have hZ := edge F j hj hq ℓ hℓ hℓ₁ hy (hPoint.symm ▸ hS)
  rw [hPoint] at hZ
  refine ⟨fun b => (hZ.2.1 b).2,?_⟩
  intro ε hε N β hD
  have hw := trialEinsteinTaperedPosition_pair T (edgeTaper_measurable c F j)
    (taper_abs (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)))
    (edgeTaper_zero c F j hj hq) x x
  have hOne : (∫ b, ‖T.wave b x‖ * ‖T.wave b x‖) ≤ 1 :=
    hw.2.trans ((mul_le_of_le_one_right (norm_nonneg _) hZ.1).trans hZ.1)
  unfold trialEinsteinCenterMass
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ b, ‖T.wave b x‖ * ‖T.wave b x‖ * ε := by
      refine norm_integral_le_of_norm_le (hw.1.mul_const ε) (ae_of_all _ fun b => ?_)
      rw [Real.norm_eq_abs]
      change |‖T.wave b x‖ ^ 2 * trialEinsteinDensity c N β (T.localize b x)| ≤ _
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_mul_of_nonneg_left (hD b) (by positivity)
    _ ≤ ε := by
      rw [integral_mul_const]
      exact mul_le_of_le_one_left hε.le hOne

end QG.Scalar.Dynamics.Einstein
