import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockLoss

noncomputable section
open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Scattering
open QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

/-- The actual wait in the moving particle frame preserves the unit
price on every fixed order of the normalized energy graph. -/
theorem response_reached_clock_column (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ n : ℕ, AppliedLowerGain R₀ S (1/2) 0 n)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n) :
    ∃ ε > (0 : ℝ), ∀ (s : ResponseScale) (M : ℕ → ℝ), (∀ m, 0 ≤ M m) →
      ∀ (y : ℕ → Amp), ResponseSoftPoint c R₀.d.windows.stage ε M s y →
      ∀ (T : ℝ) (u : ℕ → x.H.E), ScaleColumn x.F.energy s 1 u →
        ScaleColumn x.F.energy s 1 (fun n => responseParticleStep f S (s.L n) T (y n) (u n)) := by
  obtain ⟨ε, hε, hWait⟩ :=
    softReached_moving_clock R₀ S hF hLower hUpper hd₀ hRadial hRadialInv hOrders
  refine ⟨ε, hε, ?_⟩
  intro s M hM y hCentre T u hu
  refine ⟨.of_forall fun _ => zero_le_one, fun m ξ hξ => ?_⟩
  have hAt (j : ℕ) : ∀ᶠ n in atTop,
      x.F.energy.graphBound j (responseParticleStep f S (s.L n) T (y n) (u n))
        ((s.R n)^j * (s.L n)^ξ) := by
    obtain ⟨k, _, hRun⟩ := hWait j (half_pos hξ)
    filter_upwards [s.large.eventually (hRun M hM |T|), s.band,
      s.large.eventually_ge_atTop 1, hCentre, hu.unit_bound k (half_pos hξ)]
      with n hRun hBand hL hCentre hInput
    have hL₀ := zero_lt_one.trans_le hL
    obtain ⟨hSmooth, hY, hAmp, hStage⟩ := hCentre
    have hOut := hRun hSmooth hY hAmp hStage hBand.1
      (hBand.2.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (2/3 : ℝ) ≤ 9/10)))
      hInput.1 hInput.2 (T := T) le_rfl
    rw [responseParticleStep_eq_softMovingClock]
    simpa only [← Real.rpow_add hL₀, show ξ/2 + ξ/2 = ξ by ring, mul_comm ((s.L n)^ξ)]
      using hOut
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [(eventually_all_finset (Finset.range (m + 1))).mpr (fun j _ => hAt j)]
    with n hn j hj
  simpa only [Pi.one_apply, one_mul, mul_one] using hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

end QG.Scalar.Fields
