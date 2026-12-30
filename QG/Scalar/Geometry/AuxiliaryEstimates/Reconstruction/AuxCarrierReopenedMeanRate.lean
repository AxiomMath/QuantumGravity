import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedNonzeroRate
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedPricedUncutEvolution

/-! The phase mean on the same reopened graph and the spatial rate budget
from the exact spatial-rate identity. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem mean_derivative (Q : ℝ) (i : Axis) (f : ModeDensity) :
    carrierMeanMode (phaseModeDerivative Q i f) = phaseModeDerivative 0 i (carrierMeanMode f) := by
  funext l k
  by_cases h : l = 0
  · subst l
    simp [carrierMeanMode, phaseModeDerivative, auxModeMultiplier]
  · simp [carrierMeanMode, phaseModeDerivative, h]

private theorem mean_congr_ae {f g : ModeDensity} (h : ∀ l, f l =ᵐ[volume] g l) (l : ℤ) :
    carrierMeanMode f l =ᵐ[volume] carrierMeanMode g l := by
  by_cases hl : l = 0
  · simpa only [carrierMeanMode, hl, ite_true] using h l
  · simp [carrierMeanMode, hl]

/-- With the literal rate readout, coefficient extraction is the physical
phase average on the reinitialized cut, at every spatial point. -/
theorem CarrierReopenedFourierEntrance.mean_rate_readout {c : Constants} {Q t τ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W) (hW : W < ∞)
    (j : ReducedRate) (x : Space3) :
    (carrierMeanReadout (E.rate j) x).re =
      carrierPhaseMean (2 * Real.pi) (fun θ => d4 (carrierField (E.extension θ) j.2) j.1 (τ,x)) := by
  have hf := ((modeSourceNorm_order_mono (by decide : 0 ≤ 20) 1 _).trans
    (E.rate_bound j 1 (Or.inl rfl))).trans_lt hW
  rw [← carrierPhaseMean_evalMode Q _ x (fun l => (E.rate_measurable j l).aestronglyMeasurable) hf]
  simp only [E.rate_read, Complex.ofReal_re]

/-- The mean of each spatial rate has the cost of one ordinary derivative
of the same mean configuration. There is no carrier-frequency factor. -/
theorem CarrierReopenedFourierEntrance.spatial_mean_rate {c : Constants} {Q t τ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W L : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W) (hB : B < ∞) (hW : W < ∞)
    (i : Axis) (j : ReducedComponent) (p : ℝ≥0∞)
    (hConfig : modeSourceNorm 20 p (carrierMeanMode (E.config j)) ≤ L) :
    modeSourceNorm 19 p (carrierMeanMode (E.rate (i.succ,j))) ≤ L := by
  rw [modeSourceNorm_congr_ae (mean_congr_ae (E.spatial_rate hB hW i j)), mean_derivative]
  have he : carrierMeanMode (phaseModeDerivative 0 i (carrierMeanMode (E.config j))) =
      phaseModeDerivative 0 i (carrierMeanMode (E.config j)) := by
    rw [mean_derivative]
    congr 1
    funext l k
    by_cases hl : l = 0 <;> simp [carrierMeanMode, hl]
  rw [← he]
  exact (modeSourceNorm_mean_derivative_le 0 i 19 p
    (carrierMeanMode_measurable (E.config_measurable j))).trans hConfig

/-- The existing order-20 configuration price supplies the L¹ spatial
mean rate on the exact reopened graph. -/
theorem CarrierReopenedFourierEntrance.spatial_mean_rate_one {c : Constants}
    {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W) (hB : B < ∞) (hW : W < ∞)
    (i : Axis) (j : ReducedComponent) :
    modeSourceNorm 19 1 (carrierMeanMode (E.rate (i.succ,j))) ≤ B :=
  E.spatial_mean_rate hB hW i j 1
    ((modeSourceNorm_mean_le 20 1 (E.config_measurable j)).trans (E.config_bound j))

/-- The first-flight mean estimate applies to the physical old rate
whenever its literal field readout is identified on the selected flight. -/
theorem CarrierUncutPhysicalPrices.physical_first_flight_mean {c : Constants} {P : ReducedTaylorData c}
    {M : ReducedMassTaylor} {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1}
    {v₀ : ReducedRate → CylinderL2} {S Gmax CM CZ η : ℝ}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} (hP : CarrierUncutPhysicalPrices S Gmax CM CZ η U)
    {r : ℝ} (hr : r ∈ Set.Icc (-ρ) ρ) (k : ReducedRate) (x : Space3) {F : ℝ → ℝ}
    (hF : ∀ θ, F θ = (evalMode Q (fun l ξ => U.state r (.inr k) (l,ξ)) θ x).re) :
    |carrierPhaseMean (2 * Real.pi) F| ≤ CM * (S^η * weakScale S^2) := by
  rw [funext hF]
  exact hP.mean_at_carrier hr Q k x

/-- Division on the zero harmonic has no inverse-carrier gain. -/
theorem carrierDividedMode_mean_independent (Q : ℝ) (f : ModeDensity) :
    carrierDividedMode Q (carrierMeanMode f) = carrierDividedMode 0 (carrierMeanMode f) := by
  funext l k
  by_cases hl : l = 0
  · subst l
    simp [carrierDividedMode, carrierMeanMode, shiftedFrequency]
  · simp [carrierDividedMode, carrierMeanMode, hl]

/-- If the actual changed rate is identified with the developed rate plus
its restart and chart update, the two weighted mean prices add. This
also records which update price is needed for the divided-rate receiver. -/
theorem CarrierReopenedFourierEntrance.mean_rate_of_update {c : Constants}
    {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
    {B W L D : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    (j : ReducedRate) {p : ℝ≥0∞} (hp : 1 ≤ p) (old change : ModeDensity)
    (hRead : ∀ l, E.rate j l =ᵐ[volume] (old + change) l)
    (hOld : modeSourceNorm 19 p (carrierMeanMode old) ≤ L)
    (hChange : modeSourceNorm 19 p (carrierMeanMode change) ≤ D) :
    modeSourceNorm 19 p (carrierMeanMode (E.rate j)) ≤ L + D := by
  have he : carrierMeanMode (old + change) = carrierMeanMode old + carrierMeanMode change := by
    funext l k
    by_cases hl : l = 0 <;> simp [carrierMeanMode, hl]
  rw [modeSourceNorm_congr_ae (mean_congr_ae hRead), he]
  exact (modeSourceNorm_add_le 19 hp _ _).trans (add_le_add hOld hChange)

end QG.Scalar.Geometry.AuxiliaryPrice
