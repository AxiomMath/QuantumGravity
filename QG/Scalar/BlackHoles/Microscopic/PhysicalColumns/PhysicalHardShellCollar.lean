import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellMean
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellSections
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCenteredCollar
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarFourier

/-! Rapid collars for the original two disjoint, exactly centered windows. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.Canonical
open QG.ScalarModel.BH hiding raw
open scoped Classical ContDiff Topology InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalHardShellCollar

open PhysicalHardShellCutoffs PhysicalHardShellMean PhysicalHardShellSections
open PhysicalHardShellNormalization QG.Scalar.Records.SmoothOutgoingHard
open private raw raw_pointwise length_pos raw_smooth from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs
open private scale_small from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCenteredCollar
open private phase_coefficient_smooth from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarFourier

private def integrand (c : Constants) (b : Radius) (g : Shell 8 → ℝ)
    (i : Fin 8) (x : Space3) (q : Shell 7) (k : Space3) : ℂ :=
  cis (c.length * ⟪k,x⟫_ℝ) * ReferenceShell.coefficient c b g (splice i (k,q))

private theorem integrand_integrable (c : Constants) (b : Radius) {e δ : ℝ}
    (he : 0 < e) (hδ : 0 < δ) (i : Fin 8) (x : Space3) (q : Shell 7) :
    Integrable (integrand c b (raw c he hδ) i x q) := by
  have hc := length_pos c
  have hcont : Continuous (integrand c b (raw c he hδ) i x q) := by
    have hs := (splice_continuous i).comp
      ((continuous_id : Continuous (id : Space3 → Space3)).prodMk
        (continuous_const (y := q)))
    have hraw := (raw_smooth c he hδ).continuous.comp hs
    unfold integrand ReferenceShell.coefficient Body.energy frequency cis
    fun_prop
  apply hcont.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) ((e/8+δ/16)/c.length))
    (fun k hk => ?_)
  have hz : raw c he hδ (splice i (k,q)) = 0 := by
    by_contra hn
    apply hk
    have h := (raw_pointwise c hn).1 i
    rw [splice_same] at h
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm, ← frequency]
    linarith only [(abs_le.mp h).2]
  simp [integrand, ReferenceShell.coefficient, hz]

private theorem partial_mixture (c : Constants) (b : Radius) {δ e₁ e₂ : ℝ}
    (hδ : 0 < δ) (he₁ : 0 < e₁) (he₂ : 0 < e₂) (a₁ a₂ : ℝ)
    (i : Fin 8) (x : Space3) (q : Shell 7) :
    partialWave c i (ReferenceShell.coefficient c b (fun k =>
      a₁ * raw c he₁ hδ k + a₂ * raw c he₂ hδ k)) x q =
      (a₁ : ℂ) * partialWave c i (ReferenceShell.coefficient c b (raw c he₁ hδ)) x q +
        (a₂ : ℂ) * partialWave c i (ReferenceShell.coefficient c b (raw c he₂ hδ)) x q := by
  change (∫ k, integrand c b _ i x q k) =
    (a₁ : ℂ) * (∫ k, integrand c b _ i x q k) + (a₂ : ℂ) * (∫ k, integrand c b _ i x q k)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrand_integrable c b he₁ hδ i x q).const_mul _)
    ((integrand_integrable c b he₂ hδ i x q).const_mul _)]
  apply integral_congr_ae
  filter_upwards with k
  simp only [integrand, ReferenceShell.coefficient, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private theorem width_eventually {C τ : ℝ} (hC : 0 < C) (hτ : τ < 1) :
    ∀ᶠ m : ℝ in atTop, min (m/16) (C * m^(-1+τ)/4) = (C/4) * m^(-1+τ) := by
  filter_upwards [scale_small hτ (show 0 < 1/(4*C) by positivity),
    eventually_gt_atTop (0 : ℝ)] with m hm hm₀
  have h := (le_div_iff₀ (show 0 < 4*C by positivity)).mp hm
  have h' := mul_le_mul_of_nonneg_right h hm₀.le
  rw [show m ^ (-1 + τ) / m * (4*C) * m = (4*C)*m ^ (-1+τ) by field_simp] at h'
  rw [min_eq_right (by nlinarith only [h'])]
  ring

private theorem decay_form {m D τ : ℝ} (hm : 1 ≤ m) (hD : 0 < D)
    (hτ : 0 < τ) (n : ℕ) (x : Space3) :
    1 / ((D * m ^ (-1+τ)) ^ 9 * (D * m ^ (-1+τ) * (m + ‖x‖)) ^ n) ≤
      D⁻¹ ^ (9+n) * m ^ (9-τ*n) * (1+‖m⁻¹ • x‖) ^ (-(n : ℝ)) := by
  have hm₀ : 0 < m := by positivity
  let W := 1 + ‖m⁻¹ • x‖
  have hW : 0 < W := by dsimp [W]; positivity
  have hX : m + ‖x‖ = m * W := by
    simp only [W, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm₀.le)]
    field_simp
  have hL : D * m ^ (-1+τ) * (m + ‖x‖) = D * m ^ τ * W := by
    rw [hX, ← mul_assoc, mul_assoc D]
    congr 2
    nth_rw 2 [← Real.rpow_one m]
    rw [← Real.rpow_add hm₀]
    congr 1
    ring
  have hw : D * m⁻¹ ≤ D * m ^ (-1+τ) := by
    rw [← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by linarith)) hD.le
  rw [hL]
  refine (one_div_le_one_div_of_le (by positivity :
    0 < (D*m⁻¹)^9 * (D*m^τ*W)^n)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw _) (by positivity))).trans_eq ?_
  rw [pow_add, mul_pow, mul_pow, mul_pow, inv_pow, ← Real.rpow_mul_natCast hm₀.le,
    Real.rpow_sub hm₀, Real.rpow_neg hW.le, Real.rpow_ofNat, Real.rpow_natCast]
  field_simp
  rw [← mul_pow, mul_one_div, div_self hD.ne', one_pow]

/-- Exact centering and the full two-sided rapid collar hold for the
same family of original hard-shell amplitudes at every positive mass. -/
theorem localized_centered_original (c : Constants) (b : Radius) {τ C : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1) (hC : 0 < C) :
    ∃ g : ℝ → Shell 8 → ℝ, (∀ m > 0, Centered c m τ C (g m)) ∧
      ReferenceShell.Localized c b g := by
  let δ (m : ℝ) := min (m/16) (C * m^(-1+τ)/4)
  have hd (m : ℝ) (hm : 0 < m) : 0 < δ m := lt_min (by positivity) (by positivity)
  have hdm (m : ℝ) : δ m ≤ m/16 := min_le_left ..
  have he₁ (m : ℝ) (hm : 0 < m) : 0 < m-δ m := by linarith [hdm m]
  have he₂ (m : ℝ) (hm : 0 < m) : 0 < m+δ m := add_pos hm (hd m hm)
  have hweights (m : ℝ) (hm : 0 < m) := exists_centered_explicit c (τ := τ) hm hC
  choose a₁ a₂ ha₁ ha₂ hsum hG using hweights
  let g (m : ℝ) (k : Shell 8) := if hm : 0 < m then
    Real.sqrt (a₁ m hm) * (profile c (he₁ m hm) (hd m hm)).fn k +
    Real.sqrt (a₂ m hm) * (profile c (he₂ m hm) (hd m hm)).fn k else 0
  have hg (m : ℝ) (hm : 0 < m) : Centered c m τ C (g m) := by
    have heq : g m = fun k =>
      Real.sqrt (a₁ m hm) * (profile c (he₁ m hm) (hd m hm)).fn k +
      Real.sqrt (a₂ m hm) * (profile c (he₂ m hm) (hd m hm)).fn k := by
      funext k
      simp only [g, dite_eq_left hm]
    rw [heq]
    exact hG m hm
  have haway (m : ℝ) (hm : 0 < m) (k : Shell 8) (hk : k ∈ tsupport (g m)) (i : Fin 8) : k i ≠ 0 := by
    have h := ((hg m hm).support k hk).1 i
    change m / 25 < frequency c (k i) ∧ _ at h
    intro hz
    rw [hz, frequency, norm_zero, mul_zero] at h
    linarith only [h.1,hm]
  have hc := length_pos c
  refine ⟨g, hg, localized_of_partial_wave_bounds (K := 9) (B := c.length⁻¹) hτ ?_ ?_ ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    exact (position_integral_eq c b (hg m hm).smooth (hg m hm).compact (haway m hm)).trans (hg m hm).normalized
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    exact ⟨(phase_coefficient_smooth c b (hg m hm).smooth (haway m hm)).continuous,
      ((hg m hm).compact.comp_left Complex.ofReal_zero).mul_left⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm i x q hq
    apply integral_eq_zero_of_ae
    filter_upwards with k
    have hz : g m (splice i (k,q)) = 0 := by
      by_contra h
      apply hq
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
      intro j
      have hband := ((hg m hm).support _ (subset_tsupport _ h)).1 (i.succAbove j)
      rw [splice_succAbove] at hband
      change _ ∧ frequency c (q j) < m/3 at hband
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm, ← frequency]
      linarith only [hband.2, hm]
    simp [ReferenceShell.coefficient, hz]
  · intro η hη n _hn
    obtain ⟨ζ,hζ,M,hM,hosc⟩ := raw_collar_bound c b hη n
    obtain ⟨A,hA,hnorm⟩ := profile_normalizer c
    let D := C/4
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨2 * A * M/c.length^3 * D⁻¹ ^ (9+n), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), width_eventually hC hτ',
      scale_small hτ' (show 0 < ζ/D by positivity)] with m hm hw hs i x q hout
    have hm₀ : 0 < m := by positivity
    have hd₀ := hd m hm₀
    have hw' : δ m = D * m^(-1+τ) := hw
    have hsmall : δ m / m ≤ ζ := by
      rw [hw', mul_div_assoc, mul_comm D]
      exact (le_div_iff₀ hD).mp hs
    have h₁ := he₁ m hm₀
    have h₂ := he₂ m hm₀
    let bf₁ := (Real.sqrt (∫ k, raw c h₁ hd₀ k ^ 2))⁻¹
    let bf₂ := (Real.sqrt (∫ k, raw c h₂ hd₀ k ^ 2))⁻¹
    have hb₁ : bf₁ ≤ A / (δ m)^12 := hnorm h₁ hd₀ (by linarith [hdm m])
    have hb₂ : bf₂ ≤ A / (δ m)^12 := hnorm h₂ hd₀ (by linarith [hdm m, hd₀])
    have hcoef (a f : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : 0 ≤ f)
        (hf' : f ≤ A / (δ m)^12) :
        ‖(↑(Real.sqrt a * f) : ℂ)‖ ≤ A / (δ m)^12 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left hf (Real.sqrt_le_one.mpr ha')).trans hf'
    have hG' : g m = fun k =>
      (Real.sqrt (a₁ m hm₀) * bf₁) * raw c h₁ hd₀ k +
      (Real.sqrt (a₂ m hm₀) * bf₂) * raw c h₂ hd₀ k := by
      funext k
      simp only [g, dite_eq_left hm₀, PhysicalHardShellCutoffs.profile, bf₁, bf₂, mul_assoc]
    rw [hG', partial_mixture c b hd₀ h₁ h₂]
    have hosc₁ := hosc hm₀ h₁ hd₀ hsmall (by
      rw [show m-δ m-m = -(δ m) by ring, abs_neg, abs_of_pos hd₀]) i x q hout
    have hosc₂ := hosc hm₀ h₂ hd₀ hsmall (by
      rw [show m+δ m-m = δ m by ring, abs_of_pos hd₀]) i x q hout
    have ha := hcoef _ bf₁ (ha₁ m hm₀) (by linarith [hsum m hm₀, ha₂ m hm₀]) (by dsimp [bf₁]; positivity) hb₁
    have hb := hcoef _ bf₂ (ha₂ m hm₀) (by linarith [hsum m hm₀, ha₁ m hm₀]) (by dsimp [bf₂]; positivity) hb₂
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add
      (mul_le_mul ha hosc₁ (norm_nonneg _) (by positivity))
      (mul_le_mul hb hosc₂ (norm_nonneg _) (by positivity))).trans ?_
    calc
      _ = (2 * A * M / c.length^3) *
          (1 / ((δ m)^9 * (δ m * (m + ‖x‖))^n)) := by field_simp; ring
      _ ≤ _ := by
        rw [hw']
        exact (mul_le_mul_of_nonneg_left (decay_form hm hD hτ n x) (by positivity)).trans_eq (by ring)

end QG.Scalar.Microscopic.PhysicalHardShellCollar
