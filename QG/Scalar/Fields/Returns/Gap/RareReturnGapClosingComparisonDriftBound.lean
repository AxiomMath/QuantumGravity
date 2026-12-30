import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonDrift

/-! Uniform size of the bare closing drift when both contracted legs are annular. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private drift_support norm_drift_le from QG.Scalar.Fields.Returns.Closing.RareReturnWickDrift
open private configuration_support normAmp_configuration from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private normAmp_flight normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

private def driftMajorant (R : ℝ) (k : Space3) : ℝ :=
  if ‖k‖ ≤ R then (Real.sqrt ‖k‖)⁻¹ else 0

private theorem driftMajorant_measurable (R : ℝ) : Measurable (driftMajorant R) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (measurable_norm.sqrt.inv) measurable_const

private theorem driftMajorant_nonneg (R : ℝ) (k : Space3) : 0 ≤ driftMajorant R k := by
  unfold driftMajorant
  split_ifs <;> positivity

private theorem driftMajorant_integrable (R : ℝ) : Integrable (fun k => driftMajorant R k ^ 2) volume := by
  let g (k : Space3) := driftMajorant R k ^ 2
  have hball : IntegrableOn g (Metric.ball 0 (max 0 R + 1)) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by norm_num) (by norm_num) _
      ((driftMajorant_measurable R).pow_const 2).aestronglyMeasurable
    refine .of_forall fun k => ?_
    rw [show ‖g k‖ = g k from Real.norm_of_nonneg (sq_nonneg (driftMajorant R k)), one_mul,
      Real.rpow_neg_one]
    dsimp only [g, driftMajorant]
    split_ifs
    · rw [inv_pow, Real.sq_sqrt (norm_nonneg k)]
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using inv_nonneg.mpr (norm_nonneg k)
  have hIndicator : (Metric.ball (0 : Space3) (max 0 R + 1)).indicator g = g := by
    funext k
    by_cases hk : k ∈ Metric.ball (0 : Space3) (max 0 R + 1)
    · exact indicator_of_mem hk g
    · have hR : ¬ ‖k‖ ≤ R := fun h => hk <| mem_ball_zero_iff.mpr
        (h.trans_lt (lt_add_one (max 0 R) |>.trans_le' (le_max_right 0 R)))
      simp only [indicator_of_notMem hk, g, driftMajorant, ite_eq_right hR, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  change Integrable g volume
  rw [← hIndicator]
  exact hball.integrable_indicator measurableSet_ball

private theorem driftRatio_bound {C δ R L : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hL : 0 < L)
    (k : Shell 3) (h₀ : δ/L ≤ ‖k 0‖ ∧ ‖k 0‖ ≤ R/L) (h₁ : ‖k 1‖ ≤ 2*R/L)
    (h₂ : δ/L ≤ ‖k 2‖ ∧ ‖k 2‖ ≤ R/L) :
    C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) ≤
      (4*C*R/δ * Real.sqrt L) * driftMajorant (2*R) (L • k 1) := by
  have h₁' : ‖L • k 1‖ ≤ 2*R := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, mul_comm L]
    exact (le_div_iff₀ hL).mp h₁
  rw [driftMajorant, ite_eq_left h₁', norm_smul, Real.norm_of_nonneg hL.le, Real.sqrt_mul hL.le]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three]
  by_cases hz : ‖k 1‖ = 0
  · simp [hz]
  have hLδ : 0 < δ/L := div_pos hδ hL
  have hS₁ : 0 < Real.sqrt ‖k 1‖ := Real.sqrt_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  have hProd : (δ/L)^2 * ‖k 1‖ ≤ ‖k 0‖ * ‖k 1‖ * ‖k 2‖ := by
    rw [pow_two, mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h₀.1 (norm_nonneg (k 1))) h₂.1 (by positivity)
      (by positivity)
  have hSqrt := Real.sqrt_le_sqrt hProd
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLδ.le] at hSqrt
  have hSum : ‖k 0‖ + ‖k 1‖ + ‖k 2‖ ≤ 4*R/L := by
    calc
      _ ≤ R/L + 2*R/L + R/L := add_le_add (add_le_add h₀.2 h₁) h₂.2
      _ = _ := by ring
  calc
    _ ≤ (C * (4*R/L)) / (δ/L * Real.sqrt ‖k 1‖) :=
      div_le_div₀ (mul_nonneg hC (hSum.trans' (by positivity)))
        (mul_le_mul_of_nonneg_left hSum hC) (mul_pos hLδ hS₁) hSqrt
    _ = _ := by field_simp [hδ.ne', hL.ne', hS₁.ne', (Real.sqrt_pos_of_pos hL).ne']

/-- The sharp kernel is used only on the two contracted annular legs.
Momentum conservation bounds the remaining leg above, and its inverse
square-root singularity is square integrable in three dimensions. -/
theorem rareReturn_closing_two_annular_drift_bound {c : Constants} (A : Shear c)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ (d : realFrameSpace) (τ : ℝ),
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep d k = 0) →
      ‖(A.form d).drift τ‖ ≤ (C/L) * |τ| * ‖d‖^2 ∧
        (∀ᵐ k ∂volume, ¬((0 : ℝ) ≤ ‖k‖ ∧ ‖k‖ ≤ 2*R/L) → frameRep ((A.form d).drift τ) k = 0) := by
  obtain ⟨C, K, hC, hK, _, hRatio, _, _, hEval⟩ := rareReturn_supported_shear A
  let m := driftMajorant (2*R)
  let B := 4*C*R/δ
  let N : ℝ := Fintype.card (Spins 3)
  let J := 3*N*B*Real.sqrt (∫ k, m k ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hJ : 0 ≤ J := by dsimp only [J, N]; positivity
  refine ⟨1+J, by linarith, ?_⟩
  intro L hL d τ hd
  let W (k : Space3) := (B * Real.sqrt L) * m (L • k)
  let e (k : Space3) := δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L
  let X : Set (Shell 3) := {k | e (k 0) ∧ ‖k 1‖ ≤ 2*R/L ∧ e (k 2)}
  let H (k : Shell 3) (i : Spins 3) := if k ∈ X then K k i else 0
  have hX : MeasurableSet X := by
    change MeasurableSet ({k : Shell 3 | e (k 0)} ∩ ({k | ‖k 1‖ ≤ 2*R/L} ∩ {k | e (k 2)}))
    have he (i : Fin 3) : MeasurableSet {k : Shell 3 | e (k i)} :=
      (measurableSet_le measurable_const (measurable_pi_apply i).norm).inter
        (measurableSet_le (measurable_pi_apply i).norm measurable_const)
    exact (he 0).inter ((measurableSet_le (measurable_pi_apply 1).norm measurable_const).inter (he 2))
  have hH (i : Spins 3) : Measurable fun k => H k i := Measurable.ite hX (hK i) measurable_const
  have hM : Integrable (fun k => m k ^ 2) volume := driftMajorant_integrable _
  have hW : MemLp W 2 volume := by
    have hMeas : Measurable W := measurable_const.mul ((driftMajorant_measurable _).comp (by fun_prop))
    apply (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr
    have h := (hM.comp_smul hL.ne').const_mul ((B * Real.sqrt L)^2)
    change Integrable (fun k : Space3 => (B * Real.sqrt L)^2 * m (L • k)^2) volume at h
    simpa only [W, mul_pow] using h
  have hWsq : (∫ k, W k ^ 2) = (B/L)^2 * (∫ k, m k ^ 2) := by
    simp_rw [W, mul_pow, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume (fun k => m k ^ 2) L (hR := hL.le),
      finrank_euclideanSpace_fin, smul_eq_mul, Real.sq_sqrt hL.le]
    field_simp [hL.ne']
  have hWSqrt : Real.sqrt (∫ k, W k ^ 2) = (B/L) * Real.sqrt (∫ k, m k ^ 2) := by
    rw [hWsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hB hL.le)]
  have hHW (i : Spins 3) (k : Shell 3) : ‖H k i‖ ≤ W (k 1) := by
    by_cases hk : k ∈ X
    · rw [show H k i = K k i from ite_eq_left hk]
      exact (hRatio k i).trans (driftRatio_bound hC.le hδ hL k hk.1 hk.2.1 hk.2.2)
    · rw [show H k i = 0 from ite_eq_right hk, norm_zero]
      exact mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) (driftMajorant_nonneg _ _)
  have hKernel (u : realFrameSpace) (i : Spins 3) :
      (∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => K k i) (frameRep d) (frameRep u) (frameRep d) p) =
      ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => H k i) (frameRep d) (frameRep u) (frameRep d) p := by
    apply integral_congr_ae
    filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hd,
      (plane_leg_quasiMeasurePreserving 2).ae hd] with p hp₀ hp₂
    let k := planeTriple p
    change K k i * frameRep d (k 0) (i 0) * frameRep u (k 1) (i 1) * frameRep d (k 2) (i 2) =
      H k i * frameRep d (k 0) (i 0) * frameRep u (k 1) (i 1) * frameRep d (k 2) (i 2)
    by_cases h₀ : e (k 0)
    · by_cases h₂ : e (k 2)
      · have hk₁ : k 1 = -(k 0 + k 2) := by
          change p.2 = -(p.1 + (-p.1 - p.2))
          abel
        have h₁ : ‖k 1‖ ≤ 2*R/L := by
          rw [hk₁, norm_neg]
          exact ((norm_add_le (k 0) (k 2)).trans (add_le_add h₀.2 h₂.2)).trans_eq (by ring)
        rw [show H k i = K k i from ite_eq_left (show k ∈ X from ⟨h₀, h₁, h₂⟩)]
      · rw [hp₂ h₂, Pi.zero_apply, mul_zero, mul_zero]
    · rw [hp₀ h₀, Pi.zero_apply, mul_zero, zero_mul, zero_mul, mul_zero, zero_mul, zero_mul]
  have hLinear : ‖(A.form d).L‖ ≤ (J/L) * ‖d‖^2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    rw [A.form_L, A.swap₂ d d u, hEval d u d]
    simp_rw [hKernel u]
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    let I (i : Spins 3) := ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => H k i)
      (frameRep d) (frameRep u) (frameRep d) p
    have hNorm (i : Spins 3) : ‖I i‖ ≤ Real.sqrt (∫ k, W k^2) * ‖d‖ * ‖u‖ * ‖d‖ := by
      simpa only [I, frame_normAmp] using spinTriple_bound (i 0) (i 1) (i 2) (hH i) hW (hHW i)
        (frameRep_real d).1 (frameRep_real u).1 (frameRep_real d).1
    have hSum : ‖(∑ i, I i).re‖ ≤ ∑ _ : Spins 3, Real.sqrt (∫ k, W k^2) * ‖d‖ * ‖u‖ * ‖d‖ :=
      (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hNorm i))
    exact (mul_le_mul_of_nonneg_left hSum (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hWSqrt, J, N]
      ring)
  refine ⟨?_, drift_support (A.form d) τ ?_⟩
  · calc
      _ ≤ |τ| * ‖(A.form d).L‖ := norm_drift_le _ _
      _ ≤ |τ| * ((J/L) * ‖d‖^2) := mul_le_mul_of_nonneg_left hLinear (abs_nonneg _)
      _ = (J/L) * |τ| * ‖d‖^2 := by ring
      _ ≤ _ := by gcongr; linarith
  · intro u hu
    rw [A.form_L, A.swap₂ d d u, hEval d u d]
    simp_rw [hKernel u]
    have h (i : Spins 3) : (∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => H k i)
        (frameRep d) (frameRep u) (frameRep d) p) = 0 := by
      refine (integral_congr_ae (g := fun _ : Space3 × Space3 => (0 : ℂ)) ?_).trans (integral_zero _ _)
      filter_upwards [(plane_leg_quasiMeasurePreserving 1).ae hu] with p hp
      let k := planeTriple p
      change H k i * frameRep d (k 0) (i 0) * frameRep u (k 1) (i 1) * frameRep d (k 2) (i 2) = 0
      by_cases hk : k ∈ X
      · rw [hp ⟨norm_nonneg _, hk.2.1⟩, Pi.zero_apply, mul_zero, zero_mul]
      · rw [show H k i = 0 from ite_eq_right hk, zero_mul, zero_mul, zero_mul]
    simp [h]

/-- At the closing count scale `L*b²` the two restored drift contributions
have a normalized amplitude bound uniform in `L`. This estimate uses both
contracted copies of each incident label. -/
theorem rareReturn_closing_normalized_drift_uniform {c : Constants} (A : Shear c)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ (g q : Amp) (t τ : ℝ),
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep (shift g) k = 0) →
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep (shift q) k = 0) →
      let X := configuration ((A.form (shift q)).drift (-τ)) +
        freeFlight t (configuration ((A.form (shift g)).drift τ))
      let f := L⁻¹ • dilate L⁻¹ X
      normAmp f ≤ C * |τ| * ((‖shift q‖/L)^2 + (‖shift g‖/L)^2) ∧
        (∀ᵐ k ∂volume, 2*R < ‖k‖ → f k = 0) := by
  obtain ⟨C, hC, hBound⟩ := rareReturn_closing_two_annular_drift_bound A hδ hR
  refine ⟨C, hC, ?_⟩
  intro L hL g q t τ hg hq X f
  let a := configuration ((A.form (shift q)).drift (-τ))
  let d := configuration ((A.form (shift g)).drift τ)
  have ha : Amplitude a := config_valid _
  have hd : Amplitude (freeFlight t d) := freeFlight_valid t (config_valid _)
  have hX : Amplitude X := amplitude_add ha hd
  have hSum : normAmp X ≤ normAmp a + normAmp (freeFlight t d) := by
    change normAmp (a + freeFlight t d) ≤ _
    rw [← ampLp_norm hX, ampLp_add ha hd, ← ampLp_norm ha, ← ampLp_norm hd]
    exact norm_add_le _ _
  have hNorm : normAmp (L⁻¹ • dilate L⁻¹ X) = L⁻¹ * normAmp X := by
    simpa only [mul_one, abs_of_nonneg (inv_nonneg.mpr hL.le)] using
      normAmp_strength (inv_pos.mpr hL) hX 1
  obtain ⟨hBNq, hBSq⟩ := hBound hL (shift q) (-τ) hq
  obtain ⟨hBNg, hBSg⟩ := hBound hL (shift g) τ hg
  refine ⟨?_, ?_⟩
  · change normAmp (L⁻¹ • dilate L⁻¹ X) ≤ _
    rw [hNorm]
    calc
      _ ≤ L⁻¹ * (normAmp a + normAmp (freeFlight t d)) := mul_le_mul_of_nonneg_left hSum (by positivity)
      _ ≤ L⁻¹ * ((C/L) * |τ| * ‖shift q‖^2 + (C/L) * |τ| * ‖shift g‖^2) := by
        rw [normAmp_flight, show normAmp a = ‖(A.form (shift q)).drift (-τ)‖ from normAmp_configuration _,
          show normAmp d = ‖(A.form (shift g)).drift τ‖ from normAmp_configuration _]
        exact mul_le_mul_of_nonneg_left (add_le_add (by simpa only [abs_neg] using hBNq) hBNg) (by positivity)
      _ = _ := by ring
  · have hSupport : ∀ᵐ k ∂volume, 2*R/L < ‖k‖ → X k = 0 := by
      filter_upwards [configuration_support hBSq, configuration_support hBSg] with k hA hD hk
      have hn : ¬((0 : ℝ) ≤ ‖k‖ ∧ ‖k‖ ≤ 2*R/L) := fun h => (not_le_of_gt hk) h.2
      have ha₀ : a k = 0 := hA hn
      have hd₀ : d k = 0 := hD hn
      funext i
      change (a + freeFlight t d) k i = 0
      simp [freeFlight, ha₀, hd₀]
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) (inv_ne_zero hL.ne')).ae
      hSupport] with k hk hRk
    have hN : ‖L⁻¹ • k‖ = ‖k‖ / L := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), div_eq_mul_inv, mul_comm]
    have hXk : X (L⁻¹ • k) = 0 := hk (hN.symm ▸ ((div_lt_div_iff_of_pos_right hL).mpr hRk))
    funext i
    simp [f, dilate, hXk]

end QG.Scalar.Fields
