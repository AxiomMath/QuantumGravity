import QG.Scalar.Laboratory.Communication.Probes.SignedPackets
import QG.Scalar.Laboratory.Communication.Controllers.Demodulation
import QG.Scalar.Measurements.Laboratory.Calendar
import QG.Scalar.Laboratory.Communication.Controllers.CostPrice
import QG.Scalar.Scattering.Radial.FockSectorStrong

/-! Transfer of the incident signed shell support to the installed
physical state, with simultaneous demodulation on the actual stages. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Canonical.InstalledSupply
open private priceFactor priceDensity priceDensity_measurable
  from QG.Scalar.Laboratory.Communication.Controllers.CostPrice

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j q : ℕ}

private def stockMass (x : Realized c) (j : ℕ) (v : x.H.E) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ k, ∑ a : Spins n, if shellStock c j k a then
    ENNReal.ofReal (‖x.F.wave n v k a‖^2) else 0

private theorem stockMass_transfer {b : x.H.E}
    (hb : ∀ n, ∀ᵐ k ∂volume, ∀ a, ¬shellStock c j k a → x.F.wave n b k a = 0)
    (v : x.H.E) :
    ENNReal.ofReal (‖v‖^2) ≤ stockMass x j v + ENNReal.ofReal (‖v - b‖^2) := by
  rw [← QG.Scalar.Laboratory.labPriceSq_zero x, ← QG.Scalar.Laboratory.labPriceSq_zero x, add_comm]
  unfold stockMass priceSq
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  change (∫⁻ k : Shell n, priceDensity x 0 v k) ≤
    (∫⁻ k : Shell n, priceDensity x 0 (v-b) k) + _
  rw [← lintegral_add_left' (priceDensity_measurable 0 n (v - b))]
  apply lintegral_mono_ae
  filter_upwards [hb n, Scattering.fock_wave_sub x.F n v b] with k hk hm
  simp only [priceDensity, priceFactor, Nat.mul_zero, pow_zero, one_mul,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : shellStock c j k a
  · rw [ite_eq_left ha]
    exact le_add_self
  · simp only [ite_eq_right ha, add_zero, hm, Pi.sub_apply, hk a ha, sub_zero, le_rfl]

theorem installedStock_of_incident {D : Labels x j} {E : Envelopes}
    (hj : 2 ≤ j) (hSign : ∀ i, ∀ k ∈ tsupport (packetAmp c E j i), 0 < side i * k 2)
    {ρ τ : State x.H} {b : ℕ → x.H.E}
    (hb : ∀ i, highColumn D (fun X => packet E j X • τ.vec i) (b i))
    {ε : ℝ} (hε : 0 ≤ ε)
    (he : (∑' i, ENNReal.ofReal (‖x.J.symm (ρ.vec i) - b i‖^2)) ≤ ENNReal.ofReal ε) :
    installedStock x j ρ ε := by
  have ha := ENNReal.tsum_le_tsum fun i =>
    stockMass_transfer (incident_stock_support hj hSign (hb i)) (x.J.symm (ρ.vec i))
  simp only [LinearIsometryEquiv.norm_map, state_square_sum, ENNReal.tsum_add] at ha
  unfold installedStock
  rw [ENNReal.ofReal_sub _ hε, ENNReal.ofReal_one]
  exact tsub_le_iff_right.mpr (ha.trans (add_le_add le_rfl he))

variable {w : Field x} {ι : Type} {A : OscFrame w ι} {ε t : ℝ}

theorem installedStock_of_before (U : Canonical.Timing.StockBand A j ε) {ρ τ : State x.H}
    (hj : 2 ≤ j) (hSign : ∀ i, ∀ k ∈ tsupport (packetAmp c U.E j i), 0 < side i * k 2)
    (ht : -physicalS j ≤ t) (h : Canonical.Timing.before U q t ρ τ)
    (hε : initialLoss j q ≤ ε) : installedStock x j ρ ε := by
  obtain ⟨b, hb, he⟩ := incident_columns U ht h
  have hpos : 0 ≤ initialLoss j q := by unfold initialLoss physicalS; positivity
  exact installedStock_of_incident hj hSign hb (hpos.trans hε)
    (he.trans (ENNReal.ofReal_le_ofReal hε))

theorem initialLoss_zero (hq : 0 < q) :
    Tendsto (fun j => initialLoss j q) atTop (𝓝 0) := by
  have hS : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hJ : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := (tendsto_zpow_atTop_zero (by omega : -2 * (q : ℤ) < 0)).comp hJ
  have h₂ := (tendsto_zpow_atTop_zero (by norm_num : (-4 : ℤ) < 0)).comp hS
  simpa only [Function.comp_apply, add_zero, mul_zero, initialLoss] using (h₁.add h₂).const_mul 2

/-- At each fixed stage both initial tests follow uniformly from the
same signed comparison, for any installed apparatus and either timetable. -/
theorem uniform_incident_tests (k : ℕ) :
    ∀ᶠ j in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x} {ι : Type} {A : OscFrame w ι}
      (U : Canonical.Timing.StockBand A j (tolerance k)),
      (∀ i, ∀ p ∈ tsupport (packetAmp c U.E j i), 0 < side i * p 2) →
      ∀ {t : ℝ} {ρ τ : State x.H}, -physicalS j ≤ t →
        Canonical.Timing.before U (graphOrder k) t ρ τ →
        installedStock x j ρ (tolerance k) ∧ demodulated U.labels U.E ρ τ (tolerance k) := by
  have hδ : 0 < tolerance k := by unfold tolerance linkCount; positivity
  have h := initialLoss_zero (show 0 < graphOrder k by unfold graphOrder; omega)
  have h' := h.sqrt.const_mul 2
  rw [Real.sqrt_zero, mul_zero] at h'
  filter_upwards [eventually_ge_atTop 2, h.eventually_le_const hδ,
    h'.eventually_le_const (pow_pos hδ 2)] with j hj hε hη c x w ι A U hSign t ρ τ ht hb
  exact ⟨installedStock_of_before U hj hSign ht hb hε, demodulated_of_before U hj ht hb hη⟩

theorem eventually_incident_tests (k : ℕ) :
    ∀ᶠ j in atTop, ∀ {ι : Type} {A : OscFrame w ι}
      (U : Canonical.Timing.StockBand A j (tolerance k)),
      (∀ i, ∀ p ∈ tsupport (packetAmp c U.E j i), 0 < side i * p 2) →
      ∀ {t : ℝ} {ρ τ : State x.H}, -physicalS j ≤ t →
        Canonical.Timing.before U (graphOrder k) t ρ τ →
        installedStock x j ρ (tolerance k) ∧ demodulated U.labels U.E ρ τ (tolerance k) := by
  filter_upwards [uniform_incident_tests k] with j hj
  exact hj (w := w)

end QG.Scalar.Measurements.Laboratory
