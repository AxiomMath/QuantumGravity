import QG.Scalar.Measurements.Area.Exterior.AreaExteriorRadialOscillation

/-! The outgoing endpoint of the corrected area ray at finite angular order. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private compact_mul_smooth from QG.Scalar.Measurements.Area.Exterior.AreaExteriorMomentCorrection

/-- The literal radial coefficient at angular endpoint order k. -/
def exteriorAngularWeight (f : ℝ → ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  deriv f r * (r⁻¹)^k

theorem exteriorAngularWeight_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Ioi 0) (k : ℕ) :
    ContDiff ℝ ∞ (exteriorAngularWeight f k) := by
  apply compact_mul_smooth (ContDiff.deriv' (n := ∞) (by simpa using hf))
  intro r hr
  have hr₀ : 0 < r := hs (tsupport_deriv_subset hr)
  exact (contDiffAt_inv ℝ hr₀.ne').pow k

theorem exteriorAngularWeight_compact {f : ℝ → ℝ} (hc : HasCompactSupport f)
    (k : ℕ) : HasCompactSupport (exteriorAngularWeight f k) :=
  hc.deriv.mul_right

/-- The angular endpoint at u = 1, integrated along the original radial line.
The factor with the derivative of the angular profile is kept exact. -/
def exteriorAngularOutgoing (f : ℝ → ℝ) (P : ℝ → ℂ) (p : ℝ) (k : ℕ) : ℂ :=
  ((-1 : ℂ)^k / (Complex.I * (p : ℂ))^(k+1) * iteratedDeriv k P 1) *
    ∫ r : ℝ, Complex.exp (Complex.I * ((2*p)*r : ℝ)) *
      (exteriorAngularWeight f k r : ℂ)

/-- Every fixed additional radial derivative gives another power of decay
for the outgoing endpoint. The angular cost is exactly its kth endpoint
derivative. The estimate uses the original radial Lebesgue measure. -/
theorem exteriorAngularOutgoing_norm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0)
    (P : ℝ → ℂ) {p : ℝ} (hp : p ≠ 0) (k s : ℕ) :
    |p|^(k+1+s) * ‖exteriorAngularOutgoing f P p k‖ ≤
      ‖iteratedDeriv k P 1‖ *
        ∫ r, ‖iteratedDeriv s (fun r => (exteriorAngularWeight f k r : ℂ)) r‖ := by
  let F : ℝ → ℂ := fun r => (exteriorAngularWeight f k r : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp
    (exteriorAngularWeight_smooth hf hs k)
  have hFK : HasCompactSupport F :=
    (exteriorAngularWeight_compact hc k).comp_left Complex.ofReal_zero
  let J : ℂ := ∫ r : ℝ, Complex.exp (Complex.I * ((2*p)*r : ℝ)) * F r
  have hOsc : |p|^s * ‖J‖ ≤ ∫ r, ‖iteratedDeriv s F r‖ := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg p) ?_ s)
      (norm_nonneg J)).trans (exteriorRadialOscillation_norm hF hFK (2*p) s)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_nonneg p]
  change _ ≤ ‖iteratedDeriv k P 1‖ * _
  unfold exteriorAngularOutgoing
  change |p|^(k+1+s) * ‖((-1 : ℂ)^k / (Complex.I * (p : ℂ))^(k+1) *
    iteratedDeriv k P 1) * J‖ ≤ _
  have hPhase : ‖Complex.I * (p : ℂ)‖ = |p| := by simp [Real.norm_eq_abs]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, hPhase]
  rw [pow_add]
  have hpw : |p|^(k+1) ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr hp)
  calc
    |p|^(k+1) * |p|^s * (1 / |p|^(k+1) * ‖iteratedDeriv k P 1‖ * ‖J‖) =
        ‖iteratedDeriv k P 1‖ * (|p|^s * ‖J‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hOsc (norm_nonneg _)

end QG.Scalar.Laboratory
