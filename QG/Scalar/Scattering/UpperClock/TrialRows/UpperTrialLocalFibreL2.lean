import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibreQuadratic

/-! The conserving Gram on all square-integrable physical sections.
The compact support of the actual coefficient supplies the L¹ input
for its integral pairing. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

private abbrev Legs := Space3 × Space3
local notation "μ" => trialLocalFibreMeasure

/-- Raw incoming three-leg energy density. The spin sum contains all the
physical input components. -/
def trialTripleEnergyDensity (c : Constants) (k : Shell 3) (v : Spins 3 → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, c.hbar * ‖k i‖) * ∑ d, ‖v d‖ₑ ^ (2 : ℕ)

/-- Square-integrable sections can be paired against the literal
six-leg coefficient on their original conserving plane. -/
theorem trialLocalTripleFibre_quadratic_L2 (c : Constants)
    {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hG : ∀ x, |g x| ≤ 1)
    (hθm : Measurable θ) (hθ'm : Measurable θ') (hwm : Measurable w)
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g)
    {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R W : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hw : ∀ p, w p ∈ Icc 0 W)
    (hK : ∀ (k l : Shell 3) (d e : Spins 3),
      trialLocalizedWeightedGuardCoeff c g θ θ' w k l d e ≠ 0 →
        (∀ i, ‖k i‖ ≤ R) ∧ ∀ i, ‖l i‖ ≤ R)
    (P : Space3) {u : Legs → Spins 3 → ℂ} (hum : ∀ d, Measurable (fun z => u z d))
    (hu₂ : ∀ d, MemLp (fun z => u z d) 2 μ)
    (hfin : (∫⁻ z, trialTripleEnergyDensity c (trialLocalTripleChart P z) (u z) ∂μ) < ⊤) :
    let J := ∑ d : Spins 3, ∑ e : Spins 3, ∫ z, conj (u z.1 d) *
      trialLocalizedWeightedGuardCoeff c g θ θ' w
        (trialLocalTripleChart P z.1) (trialLocalTripleChart P z.2) d e *
      u z.2 e ∂(Measure.prod μ μ)
    J.im = 0 ∧ 0 ≤ J.re ∧ ENNReal.ofReal J.re ≤ ENNReal.ofReal W *
      ∫⁻ z, trialTripleEnergyDensity c (trialLocalTripleChart P z) (u z) ∂μ := by
  intro J
  let B : Set Legs := Metric.closedBall (0 : Space3) R ×ˢ Metric.closedBall 0 R
  have hB : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let v (z : Legs) (d : Spins 3) := B.indicator (fun t => u t d) z
  have hv (d : Spins 3) : Integrable (fun z => v z d) μ := by
    let : IsFiniteMeasure (Measure.restrict μ B) := ⟨by
      rw [Measure.restrict_apply_univ]
      unfold trialLocalFibreMeasure
      exact hB.measure_lt_top⟩
    exact (integrable_indicator_iff hB.measurableSet).mpr
      (((hu₂ d).restrict B).integrable (by norm_num))
  have hmono : (∫⁻ z, trialTripleEnergyDensity c (trialLocalTripleChart P z) (v z) ∂μ) ≤
      ∫⁻ z, trialTripleEnergyDensity c (trialLocalTripleChart P z) (u z) ∂μ := by
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ B
    · simp only [trialTripleEnergyDensity, v, indicator_of_mem hz, le_refl]
    · simp only [trialTripleEnergyDensity, v, indicator_of_notMem hz, enorm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, zero_le]
  have h := trialLocalTripleFibre_quadratic_integrable c hg hG hθm hθ'm hwm hθ hθ' hgi
    hD hSupp hR hIn hw P ((fun d => (hum d).indicator hB.measurableSet) :
      ∀ d, Measurable (fun z => v z d)) hv (hmono.trans_lt hfin)
  have he : J = ∑ d : Spins 3, ∑ e : Spins 3, ∫ z, conj (v z.1 d) *
      trialLocalizedWeightedGuardCoeff c g θ θ' w
        (trialLocalTripleChart P z.1) (trialLocalTripleChart P z.2) d e *
      v z.2 e ∂(Measure.prod μ μ) := by
    unfold J
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    let K := trialLocalizedWeightedGuardCoeff c g θ θ' w
      (trialLocalTripleChart P z.1) (trialLocalTripleChart P z.2) d e
    change conj (u z.1 d) * K * u z.2 e = conj (v z.1 d) * K * v z.2 e
    by_cases hn : K = 0
    · simp only [hn, mul_zero, zero_mul]
    · have hs := hK _ _ d e hn
      have h₁ : z.1 ∈ B := by
        simp only [B, mem_prod, Metric.mem_closedBall, dist_zero_right]
        exact ⟨hs.1 1, hs.1 2⟩
      have h₂ : z.2 ∈ B := by
        simp only [B, mem_prod, Metric.mem_closedBall, dist_zero_right]
        exact ⟨hs.2 1, hs.2 2⟩
      simp only [v, indicator_of_mem h₁, indicator_of_mem h₂]
  rw [he]
  exact ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul' le_rfl hmono)⟩

end QG.Scalar.Scattering
