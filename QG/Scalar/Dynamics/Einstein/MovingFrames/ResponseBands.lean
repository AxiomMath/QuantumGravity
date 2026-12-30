import QG.Scalar.Dynamics.Einstein.MovingFrames.HighPairs
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleBand
import QG.Scalar.Fields.Probes.Moments.ResponseBandLimit

/-! Application of the three incident estimates to the canonical form,
including every split of the weight and every idle amplification. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The estimate for the comoving comparisons, up to the actual change of coordinates at
the 9/10 cutoff. -/
def ResponseLowPrice (w : Field x) (e : Canonical.Background x) (s : TestsAtMarks) : Prop :=
  ∀ D : ℝ → x.H.E → x.H.E, (∀ L, 1 ≤ L → SlopeAt w s L (D L)) →
    ∀ L b, SmallSignal L b → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 ≤ δ n ∧ ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n)^(9/10 : ℝ)) →
        Graph (x.F.energy.power (46/15)) v z →
        ‖Canonical.residual w e s D (L n) (b n) v‖ ≤ δ n * ‖z‖

/-- For the assigned field only the two ends of the incident spectrum
need additional bounds. At the high end, take two generators only at
zero strength on the finite-band core. -/
theorem response_of_core_pairs (w : Field x) (e : Canonical.Background x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f) (hFactors : Canonical.FactorBounds f)
    (hHigh : ∀ s, FixedList s → ResponseCorePairs w s)
    (hLow : ∀ s, FixedList s → ResponseLowPrice w e s) :
    Canonical.Response w e := by
  apply response_of_right_forms w e
  intro s hs
  let D (L : ℝ) (v : x.H.E) := deriv (fun b => quantumResponse w s L b v) 0
  obtain ⟨hSlope, H, hH, hHi⟩ := response_slope_high_of_pairs w e S hF s (hHigh s hs)
  obtain ⟨M, hM, hMid⟩ := response_middle_residual w a S B hx hF h hFactors s hs e
  refine ⟨classicalResponse_contDiffAt e s, D, hSlope, fun L b hSmall p hp => ?_⟩
  obtain ⟨δ, hδ, hLo⟩ := hLow s hs D hSlope L b hSmall
  have hLarge := hSmall.1.eventually_ge_atTop (1 : ℝ)
  have hNonzero : ∀ᶠ n in atTop, b n ≠ 0 := hSmall.2.eventually self_mem_nhdsWithin
  have hRate : Tendsto (fun n => δ n + M * (L n)^(-(21/100) : ℝ)) atTop (𝓝 0) := by
    have hm := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 21/100)).comp hSmall.1).const_mul M
    simpa only [Function.comp_def, mul_zero, add_zero] using hδ.add hm
  apply response_right_of_incident_tail w e s D hSmall.1 hp hRate hH
    (hLarge.mono fun n hn => hSlope (L n) hn)
  filter_upwards [hLo, hLarge, hNonzero] with n hn hL hb
  have hR : (L n)^(9/10 : ℝ) ≤ L n := Real.rpow_le_self_of_one_le hL (by norm_num)
  have hB := mul_nonneg hM (Real.rpow_nonneg (zero_le_one.trans hL) (-(21/100) : ℝ))
  refine ⟨add_nonneg hn.1 hB, fun _ _ hz => ?_⟩
  exact response_threeBand_bound w e s D (zero_le_one.trans hL) hR hp (hSlope _ hL)
    hn.1 hB hH hn.2 (fun _ _ hBand => hMid D hL hb (hSlope _ hL) hBand)
    (fun _ _ hBand => hHi hL hb (hBand.mono fun _ hr => le_of_lt hr)) hz

end QG.Scalar.Fields
