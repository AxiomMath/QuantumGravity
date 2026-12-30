import QG.Scalar.Measurements.Stations.Writing.PulseEnvelope

/-! Drift of an enabled pulse through an arbitrary stopped prefix. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical Interval

namespace QG.Scalar.Fields

open QG.ScalarModel QG.ScalarModel.Shares
open QG.Scalar.Measurements.Stations

set_option autoImplicit false

def flightPulseDrift {Y : Hilbert} {ι : Type} [Fintype ι] (h : ℝ → ℝ)
    (t : ι → ℝ) (enabled : ι → Prop) (a b : ℝ) (D : ι → ℝ → Y.E) : Y.E :=
  ∑ i, if enabled i then
    (∫ s in a..b, deriv h (s-t i) • D i s) - h (b-t i) • D i b else 0

theorem flight_pulse_drift {Y : Hilbert} {ι : Type} [Fintype ι]
    {h : ℝ → ℝ} {σ B ε a b : ℝ}
    (hp : pulse h σ) (hb : StationPulseBounds h σ B) (hab : a ≤ b) (hε : 0 ≤ ε)
    (t : ι → ℝ) (enabled : ι → Prop) (D G : ι → ℝ → Y.E)
    (hd : ∀ i, enabled i → IntervalIntegrable (fun s => deriv h (s-t i) • D i s) volume a b)
    (hg : ∀ i, enabled i → IntervalIntegrable (fun s => deriv h (s-t i) • G i s) volume a b)
    (hDiff : ∀ i, enabled i → ∀ s ∈ Icc a b, s-t i ∈ tsupport h →
      ‖D i s - G i s‖ ≤ ε) :
    ‖flightPulseDrift (Y := Y) h t enabled a b D - flightPulseDrift (Y := Y) h t enabled a b G‖ ≤
      (Fintype.card ι : ℝ) * (2 * (B/σ) * ε) := by
  let row (F : ι → ℝ → Y.E) (i : ι) :=
    if enabled i then (∫ s in a..b, deriv h (s-t i) • F i s) - h (b-t i) • F i b else 0
  change ‖(∑ i, row D i) - ∑ i, row G i‖ ≤ _
  have hB : 0 ≤ B / σ := (abs_nonneg (h 0)).trans (hb.1 0)
  have hAbs := stationPulse_deriv_integrable hp
  have hVariation (i : ι) : (∫ s in a..b, |deriv h (s-t i)|) ≤ B / σ := by
    rw [intervalIntegral.integral_comp_sub_right (f := fun s => |deriv h s|) (t i),
      intervalIntegral.integral_of_le (sub_le_sub_right hab _)]
    exact (setIntegral_le_integral hAbs (Eventually.of_forall fun s => abs_nonneg (deriv h s))).trans hb.2
  have hIntegral (i : ι) (hi : enabled i) :
      ‖∫ s in a..b, deriv h (s-t i) • (D i s - G i s)‖ ≤ (B / σ) * ε := by
    have hWeight : Integrable (fun s => |deriv h (s-t i)|) := hAbs.comp_sub_right (t i)
    have hPoint (s : ℝ) (hs : s ∈ Ioc a b) :
        ‖deriv h (s-t i) • (D i s - G i s)‖ ≤ |deriv h (s-t i)| * ε := by
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hActive : s-t i ∈ tsupport h
      · exact mul_le_mul_of_nonneg_left (hDiff i hi s (Ioc_subset_Icc_self hs) hActive) (abs_nonneg _)
      · have hZero : deriv h (s-t i) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun ht => hActive (tsupport_deriv_subset ht))
        simp only [hZero, abs_zero, zero_mul, le_rfl]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hPoint)
      (hWeight.mul_const ε).intervalIntegrable).trans ?_
    rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hVariation i) hε
  have hEndpoint (i : ι) (hi : enabled i) :
      ‖h (b-t i) • (D i b - G i b)‖ ≤ (B / σ) * ε := by
    by_cases hActive : b-t i ∈ tsupport h
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hb.1 _) (hDiff i hi b ⟨hab, le_rfl⟩ hActive) (norm_nonneg _) hB
    · rw [image_eq_zero_of_notMem_tsupport hActive, zero_smul, norm_zero]
      exact mul_nonneg hB hε
  have hRow (i : ι) : ‖row D i - row G i‖ ≤ 2 * (B/σ) * ε := by
    by_cases hi : enabled i
    · simp only [row, ite_eq_left hi]
      rw [sub_sub_sub_comm, ← intervalIntegral.integral_sub (hd i hi) (hg i hi)]
      simp_rw [← smul_sub]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hIntegral i hi) (hEndpoint i hi)).trans_eq (by ring))
    · simpa only [row, ite_eq_right hi, sub_zero, norm_zero] using
        mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB) hε
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖row D i - row G i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, 2 * (B/σ) * ε := Finset.sum_le_sum fun i _ => hRow i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QG.Scalar.Fields
