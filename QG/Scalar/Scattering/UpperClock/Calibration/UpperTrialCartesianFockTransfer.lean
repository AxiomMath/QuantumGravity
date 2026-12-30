import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegTransfer
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockWindow
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardFockFree

/-! Energy transfer of the full Cartesian Wick sum and its count windows. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition

namespace QG.Scalar.Scattering
open ScalarModel
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound trialUnchangedEnergy_measurable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private guardEntries_measurable guardEntries_bound guardEntries_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)

/-- The count cutoff commutes with every upper free-energy cut. -/
theorem trialAnnularCountWindow_energy (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1) (r b : ℝ) :
    Commute (trialAnnularCountWindow x.F hV f r) (x.F.energy.P (Iic b)) := by
  rw [x.F.totalEnergy _ measurableSet_Iic]
  ext v : 1
  apply wave_extensionality x.F
  intro j
  let W := trialAnnularCountWindow x.F hV f r
  let Q := x.F.charge.P (Prod.fst ⁻¹' Iic b)
  have hB : MeasurableSet (Prod.fst ⁻¹' Iic b : Set Four) := measurable_fst measurableSet_Iic
  filter_upwards [trialAnnularCountWindow_wave x.F hV f r hf j (Q v),
    trialAnnularCountWindow_wave x.F hV f r hf j v,
    x.F.particles _ hB j v, x.F.particles _ hB j (W v)] with z ha hb hc hd
  change x.F.wave j (W (Q v)) z = x.F.wave j (Q (W v)) z
  rw [ha, hd, hb, hc]
  split <;> simp

section Cartesian

variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R)
variable (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
variable (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)

/-- Summing the exact occupation slices preserves the transfer width. -/
theorem trialCartesianFockSeries_transfer (t : ℝ) :
    TrialTransferUp x.F.energy (trialCartesianFockSeries x.F hV c hR hmK hC hK hr hL t)
      (c.hbar * ((m+2 : ℕ) : ℝ) * R) := by
  intro b
  let Q₀ := x.F.energy.P (Iic b)
  let Q₁ := x.F.energy.P (Iic (b+(c.hbar * ((m+2 : ℕ) : ℝ) * R)))
  let T := trialCartesianAnnularRow hV c hR hmK hC hK t
  let hT := trialCartesianAnnularRow_bound hV c hR hmK hC hK t
  let hC₀ := trialCartesianSpinPrice_nonneg m n R C
  ext v : 1
  change Q₁ (trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q₀ v)) =
    trialAnnularSeries x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q₀ v)
  let hSum := trialAnnularSeries_hasSum x.F hV (m+2) (n+2) hr hL hC₀ T hT (Q₀ v)
  refine HasSum.unique (hSum.mapL Q₁) (hSum.congr_fun fun z => ?_)
  by_cases hz : (z.1 : ℝ) ≤ L*r^2
  · simp only [trialAnnularCutSlice, ite_eq_left hz]
    simpa only [Q₀, Q₁, T, trialCartesianAnnularRow, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (trialAnnularCartesianSlice_transfer x hV hR hmK hC hK
        z.1 z.2 r (trialUnchangedEnergy_measurable z.1 z.2) t b) v
  · simp only [trialAnnularCutSlice, ite_eq_right hz, zero_apply, map_zero]

variable (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1)
include hf in
/-- Each of the two exact count windows preserves the same transfer width. -/
theorem trialWindowedCartesianFockSeries_transfer (t : ℝ) :
    TrialTransferUp x.F.energy (trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hL f t)
      (c.hbar * ((m+2 : ℕ) : ℝ) * R) := by
  let W := trialAnnularCountWindow x.F hV f r
  let K₀ := trialCartesianFockSeries x.F hV c hR hmK hC hK hr hL t
  have hw : TrialTransferUp x.F.energy W 0 := by
    intro b
    have h := (trialAnnularCountWindow_energy x hV f hf r b).eq
    rw [add_zero, ← h, mul_assoc, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  change TrialTransferUp x.F.energy (W * K₀ * W) _
  simpa only [zero_add, add_zero] using ((hw.mul
    (trialCartesianFockSeries_transfer x hV hR hmK hC hK hr hL t)).mul hw)

end Cartesian

section Guard

variable {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L)
variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
variable {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
variable {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

/-- The guard changes three legs and has the corresponding physical
energy transfer at every occupation. -/
theorem trialGuardFockSeries_transfer (β t : ℝ) :
    TrialTransferUp x.F.energy (trialGuardFockSeries x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hL t)
      (c.hbar * 3 * R) := by
  have h := trialCartesianFockSeries_transfer x hV (m := 1) (n := 1) hR
    (guardEntries_measurable c β hg hθm hθ'm)
    (guardEntries_bound c β hD hSupp hθ hθ' hR hIn)
    (guardEntries_support c β hIn) hr hL t
  have hWidth : ((1+2 : ℕ) : ℝ) = 3 := by norm_num
  rw [hWidth] at h
  exact h

end Guard

end QG.Scalar.Scattering
