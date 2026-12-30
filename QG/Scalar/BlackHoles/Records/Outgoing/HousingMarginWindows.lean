import QG.Scalar.BlackHoles.Records.Outgoing.HousingGridBands
import QG.Scalar.BlackHoles.Records.Outgoing.HousingCalibratedBands

/-! The calibrated unshifted seeds retain enough slack for the entire soft cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Scalar.Binding.CalibratedRowSeeds
open QG.Canonical.BindingRanges (scale)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

set_option maxHeartbeats 650000 in
/-- Strict slack at the antipodal seed gives an open interval of prices
whose unshifted packets absorb all modes and occupations of the soft cut. -/
theorem exists_housingMarginWindow (R ζ : ℝ) {m : ℕ} (ha : 0 < scale m)
    (hs : Reads p c m true)
    (hr : 3 * bandwidth R ≤ (scale m) ^ (-3 / 4 : ℝ))
    (hm : 3 * bandwidth R ≤ (scale m) ^ (-1 / 2 : ℝ) - (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹)
    (hfill : 3 * bandwidth R < (scale m) ^ (-2 / 5 : ℝ))
    (hhard : 3 * bandwidth R ≤ scale m / 25)
    (hmark : 3 * bandwidth R < (29 / 30 : ℝ) * (scale m) ^ (-3 / 5 : ℝ))
    (hcount : ((seedSize m true + 2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) + 3 ≤ (scale m) ^ 5)
    (hbudget : softEnergyBound R ζ < (scale m) ^ (1 / 16 : ℝ))
    (hlow : softEnergyBound R ζ ≤ scale m / 3) :
    ∃ η > 0, HousingMarginWindow (x := x) (p := p) R ζ m (Metric.ball (scale m) η) := by
  let a := scale m
  let K := seedMomenta p c m true
  let P (z : Space3 × Shell (seedSize m true)) :=
    (∀ i, a ^ (-3 / 4 : ℝ) < frequency c (z.2 i)) ∧
    ‖z.1 + c.length • ∑ i, z.2 i‖ + softEnergyBound R ζ < a ^ (1 / 16 : ℝ)
  have hP : ∀ᶠ z in 𝓝 (0, K), P z := by
    apply Filter.Eventually.and
    · apply Filter.eventually_all.mpr
      intro i
      have hc : Continuous (fun z : Space3 × Shell (seedSize m true) => frequency c (z.2 i)) :=
        continuous_const.mul ((continuous_apply i).comp continuous_snd).norm
      exact hc.continuousAt (isOpen_Ioi.mem_nhds (hs.aboveLow i))
    · have hc : Continuous (fun z : Space3 × Shell (seedSize m true) =>
          ‖z.1 + c.length • ∑ i, z.2 i‖ + softEnergyBound R ζ) := by fun_prop
      have hcenter : ‖(0 : Space3) + c.length • ∑ i, K i‖ + softEnergyBound R ζ <
          a ^ (1 / 16 : ℝ) := by
        rw [show ∑ i, K i = 0 from hs.momentum, smul_zero, add_zero, norm_zero, zero_add]
        exact hbudget
      change ∀ᶠ z in 𝓝 (0, K), ‖z.1 + c.length • ∑ i, z.2 i‖ + softEnergyBound R ζ ∈
        Iio (a ^ (1 / 16 : ℝ))
      exact (hc.continuousAt (x := (0, K))) (isOpen_Iio.mem_nhds hcenter)
  obtain ⟨η, hη, hwindow⟩ := exists_housingHighPacket_priceWindow_with (x := x) R ha hs hr hm P hP
  refine ⟨η, hη, ⟨?_⟩⟩
  intro V hV hne hsub
  obtain ⟨s, hsV⟩ := hne
  obtain ⟨v, g, hv, hg, hz, hw⟩ := hwindow s (hsub hsV) V hV hsV
  refine ⟨v, g, hv, ⟨?_, hcount, ?_, ?_⟩, hz, hw⟩
  · intro h hh
    refine ⟨⟨hh.1, hh.2.trans hr⟩, ?_, ?_, ?_⟩
    · intro hf
      exact (hh.2.trans_lt hfill).not_ge hf.1
    · intro hb
      exact (hh.2.trans hhard).not_gt hb.1
    · intro hm'
      have he := (abs_le.mp hm').1
      linarith only [hh.2, hmark, he]
  · intro q k σ hn
    exact (hg q k σ hn).2.le
  · intro q k σ hn
    have habove := (hg q k σ hn).1
    have hk : Body.bandSum c k (Body.low a) = 0 := by
      have hoff i : frequency c (k i) ∉ Body.low a := fun h => (habove i).not_ge h.2
      simp only [Body.bandSum, ite_eq_right (hoff _), Finset.sum_const_zero]
    change Body.bandSum c k (Body.low a) + softEnergyBound R ζ ≤ a / 3
    rw [hk, zero_add]
    exact hlow

end QG.Scalar.Records
