import QG.Scalar.Measurements.Stations.SeedInteriorFits

/-! The scalar seed label determines the mark on the positive prior box. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {b : ℝ} {H : Harmonics}

open private prior_positive_strength from QG.Scalar.Measurements.Stations.SeedInteriorFits

/-- At zero the seed gives its strength. At a nonzero point where the
completion equals one, its radial term gives the other prior coordinate. -/
theorem stationPriorLabel (P : Prior e χ b H) (hχ : Completion χ) :
    Function.Injective (fun β : P.box => P.z β.val) := by
  intro β γ hz
  have hValues (y : Space3) := congrArg (fun z : Label => z.2.2 y) hz
  have hSeed (y : Space3) := (P.seed β.val β.property).2.2 y
  have hSeed' (y : Space3) := (P.seed γ.val γ.property).2.2 y
  have hZero : χ 0 = 1 := hχ.2.self_of_nhds
  have hAmplitude := hValues 0
  rw [hSeed, hSeed'] at hAmplitude
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero,
    hZero, mul_one] at hAmplitude
  have hDen := mul_pos Real.pi_pos c.gravity
  have hβ := div_pos (prior_positive_strength β.property) hDen
  have hγ := div_pos (prior_positive_strength γ.property) hDen
  have hStrength : β.val.1 = γ.val.1 := by
    have hSquare := congrArg (fun a : ℝ => a ^ 2) hAmplitude
    rw [Real.sq_sqrt hβ.le, Real.sq_sqrt hγ.le] at hSquare
    exact (div_left_inj' hDen.ne').mp hSquare
  obtain ⟨ε, hε, hNear⟩ := Metric.eventually_nhds_iff.mp hχ.2
  let y : Space3 := (ε / 2) • axis 0
  have hAxis : ‖axis 0‖ = 1 := by simp [axis, PiLp.norm_single]
  have hNorm : ‖y‖ = ε / 2 := by
    change ‖(ε / 2) • axis 0‖ = ε / 2
    rw [norm_smul, hAxis, mul_one, Real.norm_of_nonneg (half_pos hε).le]
  have hy : χ y = 1 := hNear (by rw [dist_zero_right, hNorm]; exact half_lt_self hε)
  have hRadial := hValues y
  rw [hSeed, hSeed', hy, mul_one, mul_one, ← hAmplitude] at hRadial
  have hQuadratic := mul_left_cancel₀ (Real.sqrt_pos.2 hβ).ne' hRadial
  have hRate : β.val.2 = γ.val.2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (hNorm.trans_ne (half_pos hε).ne'))
    exact sub_right_inj.mp hQuadratic
  exact Subtype.ext (Prod.ext hStrength hRate)

end QG.Scalar.Measurements.Stations
