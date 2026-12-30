import QG.Scalar.Dynamics.Einstein.Transport.OrbitSoftScale

/-! Selection between a common soft strength and a fixed weighted lower bound. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Radiation

set_option autoImplicit false

/-- Either the entry admits a common soft strength or one fixed stage-weighted
norm has a positive lower bound on a strictly increasing subsequence. -/
theorem orbit_soft_split {c : Constants} (W : Canonical.RadialDelay.Windows)
    {L : ℕ → ℝ} {x : ℕ → Amp} (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) :
    (∃ b : ℕ → ℝ, SmallSignal L b ∧
      Tendsto (fun n => b n ^ 2 * (1 + (W.stage (L n ^ 5) : ℝ))) atTop (𝓝 0) ∧
      BroadEntry c L b x) ∨
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ ε > (0 : ℝ), ∀ n,
      ε ≤ normAmp (weightAmp (labelWeight m) (x (φ n))) ^ 2 *
        (1 + (W.stage (L (φ n) ^ 5) : ℝ)) := by
  classical
  let a (m n : ℕ) : ℝ :=
    normAmp (weightAmp (labelWeight m) (x n)) ^ 2 * (1 + (W.stage (L n ^ 5) : ℝ))
  by_cases h : ∀ m, Tendsto (a m) atTop (𝓝 0)
  · exact Or.inl (orbit_soft_scale W hL hx.input.valid hx.input.weighted h hx.intervals)
  · obtain ⟨m, hm⟩ := not_forall.mp h
    rw [Metric.tendsto_nhds] at hm
    obtain ⟨ε, hFail⟩ := not_forall.mp hm
    obtain ⟨hε, hBad⟩ := not_imp.mp hFail
    obtain ⟨φ, hφ, hExtract⟩ := extraction_of_frequently_atTop (not_eventually.mp hBad)
    refine Or.inr ⟨φ, hφ, m, ε, hε, fun n => ?_⟩
    have hNonneg : 0 ≤ a m (φ n) := by dsimp only [a]; positivity
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg] using le_of_not_gt (hExtract n)

/-- A shrinking strength gives the same entry data at unit strength. -/
theorem orbit_entry_unit {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x) :
    BroadEntry c L (fun _ => 1) x := by
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hb.abs
  refine ⟨⟨hx.input.valid, hx.input.weighted, ?_⟩, hx.intervals⟩
  intro m
  obtain ⟨D, hD, hBound⟩ := hx.input.size m
  refine ⟨D, hD, ?_⟩
  filter_upwards [hBound, hAbs.eventually_le_const zero_lt_one] with n hPrice hn
  simpa only [abs_one, mul_one] using hPrice.trans (mul_le_mul_of_nonneg_left hn hD)

end QG.Scalar.Dynamics.Einstein
