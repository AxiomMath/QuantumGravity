import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickProductSampling
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickWeightedReconstruction
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickReadoutPrice

/-! The exact low- and high-momentum readout weights admit a common Schwartz envelope. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped SchwartzMap Topology
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

open private wickRadialEnvelope wick_leg_envelope wickRadialEnvelope_integrable
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickWeightedReconstruction

private def productDecay (n : ℕ) (q : Space3) : ℝ := ((max 1 ‖q‖) ^ (n+6))⁻¹

private theorem productDecay_nonneg (n : ℕ) (q : Space3) : 0 ≤ productDecay n q := by
  unfold productDecay
  positivity

private theorem shiftedSchwartz_le (f : 𝓢(Space3, ℂ)) (n : ℕ) :
    ∃ C ≥ 0, ∀ (p q : Space3), ‖p‖ ≤ 2 → ‖f (q-p)‖ ≤ C * productDecay n q := by
  obtain ⟨A, hA, hA'⟩ := f.decay 0 0
  obtain ⟨D, hD, hD'⟩ := f.decay (n+6) 0
  refine ⟨3 ^ (n+6) * max A D, by positivity, fun p q hp => ?_⟩
  have h1 : max 1 ‖q‖ ≤ 3 * max 1 ‖q-p‖ := by
    have h := norm_add_le (q-p) p
    rw [sub_add_cancel] at h
    have h₁ : 1 ≤ max 1 ‖q-p‖ := le_max_left _ _
    have h₂ : ‖q-p‖ ≤ max 1 ‖q-p‖ := le_max_right _ _
    exact max_le (by linarith) (by linarith)
  have h2 (x : Space3) : (max 1 ‖x‖) ^ (n+6) * ‖f x‖ ≤ max A D := by
    by_cases hx : ‖x‖ ≤ 1
    · exact (by simpa [max_eq_left hx, iteratedFDeriv_zero_eq_comp] using hA' x : _ ≤ A).trans
        (le_max_left _ _)
    · exact (by simpa [max_eq_right (le_of_not_ge hx), iteratedFDeriv_zero_eq_comp] using hD' x : _ ≤ D).trans
        (le_max_right _ _)
  rw [productDecay, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖f (q-p)‖ * (3 * max 1 ‖q-p‖) ^ (n+6) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) (norm_nonneg _)
    _ = 3 ^ (n+6) * ((max 1 ‖q-p‖) ^ (n+6) * ‖f (q-p)‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2 _) (by positivity)

private theorem readoutDecay_integrable (n : ℕ) :
    Integrable (fun q => whiteWickReadoutWeight n q * productDecay n q ^ 2) := by
  refine wickRadialEnvelope_integrable.mono' ?_ (ae_of_all _ fun q => ?_)
  · exact ((whiteWickReadoutWeight_measurable n).mul
      (((measurable_const.max measurable_norm).pow_const (n+6)).inv.pow_const 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (whiteWickReadoutWeight_nonneg _ _) (sq_nonneg _))]
    exact wick_leg_envelope (n+4) (whiteWickReadoutWeight_low n)
      (fun q hq => (whiteWickReadoutWeight_high n q hq).le) q

/-- Sample precisely the original two-mask transform in the product of the
low- and high-momentum weights used by the exact Cotton and white readout. -/
theorem whiteWickPlaneMomentum_mask_product_readoutWeights (χ₁ χ₂ : Test)
    {M : Plane → ℂ} (hM : Integrable M whiteWickPlaneVolume)
    (hMS : ∀ᵐ p ∂whiteWickPlaneVolume, p ∉ Metric.closedBall (0 : Plane) 2 → M p = 0)
    (d e : ℕ) :
    ∃ (s : ℕ → Finset Plane) (z : ℕ → Plane → ℂ),
      (∀ n, (s n : Set Plane) ⊆ Metric.closedBall (0 : Plane) 2) ∧
      let A (n : ℕ) (q : Plane) := ∑ p ∈ s n, z n p *
        (transformSchwartz χ₁ (q.1 - p.1) * transformSchwartz χ₂ (q.2 - p.2))
      let T := whiteWickPlaneMomentum (fun x =>
        (χ₁ x.1 : ℂ) * (χ₂ x.2 : ℂ) * whiteWickPlanePosition M x)
      let E (n : ℕ) (q : Plane) :=
        whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2 * ‖A n q - T q‖ ^ 2
      (∀ q, Tendsto (fun n => A n q) atTop (𝓝 (T q))) ∧
        (∀ n, Integrable (E n) whiteWickPlaneVolume) ∧
        Tendsto (fun n => ∫ q, E n q ∂whiteWickPlaneVolume) atTop (𝓝 0) ∧
        Measurable T ∧ Integrable (fun q =>
          whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2 * ‖T q‖ ^ 2)
          whiteWickPlaneVolume := by
  obtain ⟨C, hC, hC'⟩ := shiftedSchwartz_le (transformSchwartz χ₁) d
  obtain ⟨D, hD, hD'⟩ := shiftedSchwartz_le (transformSchwartz χ₂) e
  let w (q : Plane) := whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2
  let B (q : Plane) := (C * productDecay d q.1) * (D * productDecay e q.2)
  refine whiteWickPlaneMomentum_mask_product_sampling χ₁ χ₂ hM
    (Metric.mem_closedBall_self (by norm_num)) hMS w B ?_ ?_ ?_ ?_
  · exact ((whiteWickReadoutWeight_measurable d).comp measurable_fst).mul
      ((whiteWickReadoutWeight_measurable e).comp measurable_snd)
  · exact fun _ => mul_nonneg (whiteWickReadoutWeight_nonneg _ _) (whiteWickReadoutWeight_nonneg _ _)
  · refine (((readoutDecay_integrable d).mul_prod (readoutDecay_integrable e)).const_mul
      ((C*D)^2)).congr (ae_of_all _ fun q => ?_)
    dsimp [w, B]
    ring
  · intro p hp q
    have hb : ‖p‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    rw [norm_mul]
    exact mul_le_mul (hC' p.1 q.1 (norm_fst_le p |>.trans hb))
      (hD' p.2 q.2 (norm_snd_le p |>.trans hb)) (norm_nonneg _)
      (mul_nonneg hC (productDecay_nonneg _ _))

end QG.Scalar.Laboratory
