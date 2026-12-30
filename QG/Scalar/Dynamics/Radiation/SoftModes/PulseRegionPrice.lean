import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionIndices

/-! Laboratory coefficients for a fixed number of Taylor steps. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private idealColourLocalRegion_measurable
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact

variable {c : Constants} {N : ℕ} {H : Hilbert} {L : ℝ} {q : ℕ}

/-- The bound is on the support only. This also works at weights
singular at the origin outside the support. -/
theorem pulse_weight_indicator {f : Amp} (hf : Amplitude f) {I : Set Space3}
    (hI : MeasurableSet I) {W : Space3 → ℝ} (hW : Measurable W)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ k ∈ I, |W k| ≤ C) :
    Amplitude (weightAmp W (I.indicator f)) ∧
      normAmp (weightAmp W (I.indicator f)) ≤ C * normAmp f := by
  have hOne (u : Amp) : weightAmp (fun _ => 1) u = u := by
    funext k
    simp [weightAmp]
  have hm : Measurable (I.indicator W) := hW.indicator hI
  have he : weightAmp W (I.indicator f) = weightAmp (I.indicator W) f := by
    funext k
    by_cases hk : k ∈ I <;> simp [weightAmp,hk]
  have hB := weightAmp_budget hf hm
    (show Amplitude (weightAmp (fun _ => 1) f) by rwa [hOne]) hC (fun k => by
      rw [abs_one,mul_one]
      by_cases hk : k ∈ I
      · rw [indicator_of_mem hk]
        exact h k hk
      · simpa only [indicator_of_notMem hk,abs_zero] using hC)
  rwa [← he,hOne] at hB

theorem pulseLocal_norm (w : SplittingWindows N c) (n : ℕ) {X : Amp}
    (hX : Amplitude X) : normAmp (idealColourLocalCenter w n X) ≤ normAmp X := by
  have h := (pulse_weight_indicator hX (idealColourLocalRegion_measurable w n)
    (measurable_const (a := (1:ℝ))) zero_le_one (fun _ _ => abs_one.le)).2
  have he : weightAmp (fun _ => 1) (idealColourLocalCenter w n X) = idealColourLocalCenter w n X := by
    funext k
    simp [weightAmp]
  unfold idealColourLocalCenter at he
  rw [he, one_mul] at h
  exact h

def pulsePrefixPrice (L : ℝ) (q : ℕ) : ℝ :=
  pulseWidth L * (pulseWidth L ^ 122 * pulseWidth L ^ (q+1))

theorem pulsePrefixPrice_subpower (q : ℕ) :
    subpower atTop id (fun L => pulsePrefixPrice L q) 0 :=
  radialSubpower_mul pulseWidth_subpower (radialSubpower_mul (pulseWidth_pow 122) (pulseWidth_pow _))

theorem pulsePrefixPrice_one (hL : 1 ≤ L) (q : ℕ) : 1 ≤ pulsePrefixPrice L q :=
  one_le_mul_of_one_le_of_one_le (pulseWidth_one hL)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (pulseWidth_one hL)) (one_le_pow₀ (pulseWidth_one hL)))

theorem pulseIndices_rate (w : SplittingWindows N c) (hL : 1 ≤ L)
    (hSize : 6 * pulseWidth L^q ≤ L) (i : Fin 2) :
    (∑ n ∈ pulseIndices w L q i, wickVertexDyadicStageLength (w.J n)^122 *
      (idealColourCutRadius w n)⁻¹) ≤ pulsePrefixPrice L q / L := by
  have hl := zero_lt_one.trans_le hL
  have hb := pulseWidth_one hL
  rw [le_div_iff₀ hl, Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (pulseWidth L^122 * pulseWidth L^(q+1)) ?_).trans ?_
  · intro n hn
    obtain ⟨_,hℓ,_,hr,_⟩ := pulseRegion_shell w hL hSize (Finset.mem_filter.mp hn).2.2
    rw [mul_assoc,inv_mul_eq_div]
    exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (idealColourCut_stage w n).1) hℓ _)
      hr (div_nonneg hl.le (zero_le_one.trans (idealColourCut_radius_one w n))) (by positivity)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (pulseIndices_card w hL q i) (by positivity)

theorem pulseIndices_norm (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) :
    ∃ K ≥ (1:ℝ), ∀ {B : ℕ → Op H}, PulseContacts P R ρ w S B →
      ∀ {L : ℝ} {q : ℕ}, 1 ≤ L → 6 * pulseWidth L^q ≤ L → ∀ i,
      (3/c.hbar)*‖pulseContactBlock S B (pulseIndices w L q i)‖ ≤ K * pulsePrefixPrice L q / L := by
  obtain ⟨K,hK,h⟩ := idealColourContact_physical_norm P R hρ hρ₀ hρ₁ w S
  refine ⟨max 1 (3/c.hbar*K),le_max_left _ _,?_⟩
  intro B hB L q hL hSize i
  have hl := zero_lt_one.trans_le hL
  have hq := pulsePrefixPrice_one hL q
  let J := pulseIndices w L q i
  have hNorm : ‖pulseContactBlock S B J‖ ≤ K * (pulsePrefixPrice L q / L) := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (pulseIndices_rate w hL hSize i) hK))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => (h n (B n) (hB n)).trans_eq (by rw [div_eq_mul_inv,mul_assoc])
  refine (mul_le_mul_of_nonneg_left hNorm (by positivity [c.quantum])).trans ?_
  rw [← mul_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hl.le

theorem pulseIndices_cost (w : SplittingWindows N c) (hL : 1 ≤ L)
    (hSize : 6 * pulseWidth L^q ≤ L) (i : Fin 2) {X : Amp} (hX : Amplitude X) :
    pulseQuadraticCost w L X (pulseIndices w L q i) ≤
      pulsePrefixPrice L q / L * normAmp X * (pulseShellWidth w + pulseWidth L ^ (q+1)) := by
  have hd := pulseShellWidth_one w
  have hb := pulseWidth_one hL
  have hx : 0 ≤ normAmp X := Real.sqrt_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pulseIndices_rate w hL hSize i) hx) (by positivity))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨_,_,hr,_,_⟩ := pulseRegion_shell w hL hSize (Finset.mem_filter.mp hn).2.2
  have hw := idealColourCut_radius_one w n
  have hℓ := (idealColourCut_stage w n).1
  unfold pulseShellCost
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pulseLocal_norm w n hX) (by positivity))
    (add_le_add le_rfl hr) (by positivity) (by positivity)

end QG.Scalar.Dynamics.Radiation
