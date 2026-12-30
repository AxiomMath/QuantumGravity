import QG.Scalar.Dynamics.Radiation.SoftModes.PowerPlacementCap

/-! Rapid placement at the logarithmic radial stage. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open private movingFix_joint_tail from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingFix
open private PulseJointFix.square_support from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingGuards
open private movingPowerCentre_weight from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCentre
open private pulse_square_cut from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare
open private powerPlacement_energy from QG.Scalar.Dynamics.Radiation.SoftModes.PowerPlacementCap
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {W : Canonical.RadialDelay.Windows}

/-- The centre can be tested at the radial stage itself. One threshold gives
rapid placement at every fixed order on the incident energy cut. -/
theorem PowerPlacementFix.rapid_stage (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {U : Unitary x.H x.H} (h : PowerPlacementFix x W U) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ) (j : ℕ),
      ∀ᶠ L : ℝ in atTop, ∀ {y}, SmoothEnergy y → (∀ i, xNorm i y ≤ M i) →
        Amplitude (toAmp c y) → xNorm 1 y ^ 2 * (1 + (W.stage (L^5) : ℝ)) ≤ ε →
        ∀ {v : x.H.E}, boundedEnergy x (L^(91/100 : ℝ)) v →
          let D := (S.displacement (L • toAmp c y)).trans (S.scaling L)
          ‖U (D v) - D v‖ ≤ L^(-(j : ℝ)) * ‖v‖ := by
  obtain ⟨r, hr, hFix⟩ := h
  have hm : 0 < c.mass := reached_prefix_mass_pos
  have hbar := c.quantum
  let t := c.mass^2 * r / c.hbar^2
  have ht : 0 < t := by dsimp [t]; positivity
  let ε := min 1 (t * c.hbar / 2)
  refine ⟨ε, lt_min zero_lt_one (by positivity), ?_⟩
  intro M j
  let A (i : ℕ) (_ : ℝ) := 2^i * M i
  filter_upwards [eventually_ge_atTop (4 : ℝ), hFix, powerPlacement_energy S hF M (j + 1),
    softGuard_stage_lower W ht,
    softSquare_rapidTail_variable (c := c) S A (fun _ => radialSubpower_const _) (j + 1)]
      with L hL hFix hEnergy hFloor hTail
  intro y hSmooth hMoments hAmp hStage v hv D
  let s := 1 + (W.stage (L^5) : ℝ)
  let q := c.mass^2 * (r / s)
  have hs₁ : 1 ≤ s := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hs : 0 < s := zero_lt_one.trans_le hs₁
  have hSmall : xNorm 1 y ^ 2 * s ≤ ε := hStage
  have hSq : xNorm 1 y ^ 2 ≤ 1 :=
    (le_mul_of_one_le_right (sq_nonneg _) hs₁).trans (hSmall.trans (min_le_left _ _))
  have hy : MovingPowerCentre c L M 0 y := by
    refine ⟨hSmooth, hAmp, hMoments, ?_⟩
    simpa only [neg_zero, Real.rpow_zero, Real.sqrt_one] using Real.le_sqrt_of_sq_le hSq
  have he : q / c.hbar^2 = t / s := by unfold q t; ring
  have hCenter : responseCoherentSquareCenter (toAmp c y) ≤ (t / s) / 2 := by
    refine (softLabel_squareCenter c (hSmooth 1)).trans ?_
    rw [div_le_iff₀ hbar, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    change xNorm 1 y ^ 2 * (s * 2) ≤ t * c.hbar
    have hMargin := hSmall.trans (min_le_right 1 (t * c.hbar / 2))
    linarith
  have hSquare : ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici q) (D v)‖ ≤
      L^(-((j + 1 : ℕ) : ℝ)) * ‖v‖ := by
    rw [pulse_square_cut, he]
    exact hTail hFloor hAmp hCenter (movingPowerCentre_weight hy)
      (by simpa only [boundedEnergy, hF] using hv)
  have hJoint (u : x.H.E) (hu : (S.fock c.hbar).energy.P (Iic (c.mass * L^3)) u = u)
      (hq : ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio q) u = u) :
      U u = u := by
    apply hFix u (by simpa only [boundedEnergy, hF] using hu)
    intro n
    filter_upwards [PulseJointFix.square_support hq n] with k hk σ hσ
    have hn : S.wave n u k ≠ 0 := fun hz => hσ (by rw [hF]; exact congrFun hz σ)
    change _ < Real.sqrt (r / s)^2
    rw [Real.sq_sqrt (by positivity)]
    exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hm)).mp (hk hn)
  have hl : 0 < L := by linarith
  refine (movingFix_joint_tail S c U _ _ (D v) hJoint).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (hEnergy hy hv) hSquare) (by norm_num)).trans ?_)
  calc
    _ = 4 * (L^(-((j + 1 : ℕ) : ℝ)) * ‖v‖) := by ring
    _ ≤ L * (L^(-((j + 1 : ℕ) : ℝ)) * ‖v‖) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      rw [← mul_assoc, Nat.cast_add, Nat.cast_one]
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hl, show (1 : ℝ) + -((j : ℝ) + 1) = -(j : ℝ) by ring]

end QG.Scalar.Dynamics.Radiation
