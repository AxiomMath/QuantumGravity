import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPartialPlancherel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Integrating one-leg estimates whose spatial decay scales with the
collar radius and whose spectator support has polynomial volume. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Canonical

private theorem scaled_weight_integral (n : ℕ) (hn : 2 ≤ n) {m : ℝ} (hm : 0 < m) :
    (∫⁻ x : Space3, ENNReal.ofReal ((1 + ‖m⁻¹ • x‖) ^ (-(2 * (n : ℝ))))) =
      ENNReal.ofReal (m ^ 3) *
        ∫⁻ x : Space3, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * (n : ℝ)))) := by
  let f (x : Space3) : ℝ := (1 + ‖x‖) ^ (-(2 * (n : ℝ)))
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3, finrank_euclideanSpace]
  have hf : Integrable f := integrable_one_add_norm (by rw [hdim]; exact_mod_cast (show 3 < 2 * n by omega))
  have hfsc := hf.comp_smul (inv_ne_zero hm.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hfsc (ae_of_all _ fun x => Real.rpow_nonneg (by positivity) _),
    ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun x => Real.rpow_nonneg (by positivity) _)]
  rw [Measure.integral_comp_smul_of_nonneg volume f _ (hR := inv_nonneg.mpr hm.le),
    hdim, inv_pow, inv_inv, smul_eq_mul, ENNReal.ofReal_mul (by positivity)]

private theorem shell_ball_volume (B : ℝ) {m : ℝ} (hm : 0 < m) :
    volume (closedBall (0 : Shell 7) (B * m)) =
      ENNReal.ofReal (m ^ 21) * volume (closedBall (0 : Shell 7) B) := by
  have hdim : Module.finrank ℝ (Shell 7) = 21 := by
    simp [Shell, Space3, Module.finrank_pi_fintype, finrank_euclideanSpace]
  have hmap := Measure.map_addHaar_smul (volume : Measure (Shell 7)) (inv_ne_zero hm.ne')
  have heq : (fun x : Shell 7 => m⁻¹ • x) ⁻¹' closedBall (0 : Shell 7) B =
      closedBall (0 : Shell 7) (B * m) := by
    ext x
    simp only [mem_preimage, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hm), ← div_eq_inv_mul, div_le_iff₀ hm]
  rw [← heq, ← Measure.map_apply (by fun_prop) isClosed_closedBall.measurableSet, hmap]
  simp only [hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hm _), Measure.smul_apply, smul_eq_mul]

private theorem eventual_absorb {C p q : ℝ} (hp : p < -q) :
    ∀ᶠ m in atTop, ENNReal.ofReal (C * m^p) ≤ ENNReal.ofReal (m^(-q)) := by
  have h := (tendsto_rpow_atTop (show 0 < -q - p by linarith)).eventually (eventually_ge_atTop C)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with m hm hm₀
  apply ENNReal.ofReal_le_ofReal
  calc
    C * m ^ p ≤ m ^ (-q - p) * m ^ p :=
      mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hm₀.le _)
    _ = m ^ (-q) := by
      rw [← Real.rpow_add hm₀]
      congr 1
      ring

/-- A pointwise measured-leg estimate with any fixed polynomial prefactor
and a positive all-order gain implies the canonical rapid collar tail.
The spectator support is measured in the physical momentum coordinates. -/
theorem localized_of_partial_wave_bounds {c : Constants} {b : Radius}
    {g : ℝ → Shell 8 → ℝ} {τ K B : ℝ} (hτ : 0 < τ)
    (hnorm : ∀ᶠ m in atTop, ∫ y, ‖ReferenceShell.position c b (g m) y‖ ^ 2 = 1)
    (hregular : ∀ᶠ m in atTop, Continuous (ReferenceShell.coefficient c b (g m)) ∧
      HasCompactSupport (ReferenceShell.coefficient c b (g m)))
    (hsupp : ∀ᶠ m in atTop, ∀ i x q, q ∉ closedBall (0 : Shell 7) (B*m) →
      partialWave c i (ReferenceShell.coefficient c b (g m)) x q = 0)
    (hpartial : ∀ η : ℝ, 0 < η → ∀ n : ℕ, 2 ≤ n → ∃ C ≥ 0, ∀ᶠ m in atTop,
      ∀ i x q, η ≤ |‖x‖ / m - b.b| →
      ‖partialWave c i (ReferenceShell.coefficient c b (g m)) x q‖ ≤
        C * m ^ (K - τ * n) * (1 + ‖m⁻¹ • x‖) ^ (-(n : ℝ))) :
    ReferenceShell.Localized c b g := by
  apply localized_of_oneLegTails hnorm
  intro η q hη hq
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * K + 24 + q) / (2 * τ) + 2)
  let N := max n 2
  have hN : 2 ≤ N := le_max_right _ _
  have horder : 2 * (K - τ * (N : ℝ)) + 24 < -q := by
    have hd : 0 < 2 * τ := by positivity
    have hn' : (2 * K + 24 + q) / (2 * τ) < (N : ℝ) :=
      (show (2 * K + 24 + q) / (2 * τ) < (n : ℝ) by linarith).trans_le
        (by exact_mod_cast le_max_left n 2)
    have h := (div_lt_iff₀ hd).mp hn'
    nlinarith only [h]
  obtain ⟨C, hC, hbound⟩ := hpartial η hη N hN
  let r : ℝ := c.length / (2 * Real.pi)
  let J := ∫⁻ x : Space3, ENNReal.ofReal ((1 + ‖x‖) ^ (-(2 * (N : ℝ))))
  have hj : J ≠ ∞ := by
    have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3, finrank_euclideanSpace]
    have h := integrable_one_add_norm (μ := (volume : Measure Space3))
      (r := 2 * (N : ℝ)) (by rw [hdim]; exact_mod_cast (show 3 < 2 * N by omega))
    unfold J
    rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => Real.rpow_nonneg (by positivity) _)]
    exact ENNReal.ofReal_ne_top
  let base : ℝ≥0∞ := ENNReal.ofReal (r^3) * ENNReal.ofReal (C^2) *
    volume (closedBall (0 : Shell 7) B) * J
  have hbase : base ≠ ∞ := by
    dsimp only [base]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        measure_closedBall_lt_top.ne) hj
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)) (by positivity)
  filter_upwards [hregular, hsupp, hbound, eventually_gt_atTop (0 : ℝ),
    eventual_absorb (C := base.toReal) horder] with m hreg hmS hb hm hfin i
  let S : Set Space3 := {x | η ≤ |‖x‖ / m - b.b|}
  let A (x : Space3) := C * m ^ (K - τ * (N : ℝ)) * (1 + ‖m⁻¹ • x‖) ^ (-(N : ℝ))
  let V : Set (Shell 7) := closedBall (0 : Shell 7) (B*m)
  let f := ReferenceShell.coefficient c b (g m)
  have hS : MeasurableSet S := (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hV : MeasurableSet V := isClosed_closedBall.measurableSet
  rw [oneLegTail_eq_partial c b i m η hreg.1 hreg.2]
  change ENNReal.ofReal (r ^ 3) * (∫⁻ x in S, ∫⁻ p, ENNReal.ofReal (‖partialWave c i f x p‖ ^ 2)) ≤ _
  have hbound' (x : Space3) (hx : x ∈ S) :
      (∫⁻ p, ENNReal.ofReal (‖partialWave c i f x p‖ ^ 2)) ≤
        ENNReal.ofReal (A x ^ 2) * volume V := by
    have hl : (∫⁻ p, ENNReal.ofReal (‖partialWave c i f x p‖ ^ 2)) ≤
        ∫⁻ p, V.indicator (fun _ => ENNReal.ofReal (A x ^ 2)) p := by
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ V
      · rw [indicator_of_mem hp]
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (norm_nonneg _) (hb i x p hx) 2
      · change ENNReal.ofReal (‖partialWave c i (ReferenceShell.coefficient c b (g m)) x p‖ ^ 2) ≤ _
        simp [indicator_of_notMem hp, hmS i x p hp]
    simpa only [lintegral_indicator hV, lintegral_const, Measure.restrict_apply_univ] using hl
  have hmono : (∫⁻ x in S, ∫⁻ p, ENNReal.ofReal (‖partialWave c i f x p‖ ^ 2)) ≤
      ∫⁻ x in S, ENNReal.ofReal (A x ^ 2) * volume V :=
    lintegral_mono_ae ((ae_restrict_iff' hS).mpr (ae_of_all _ hbound'))
  refine le_trans (show _ ≤ ENNReal.ofReal (r ^ 3) *
    (∫⁻ x in S, ENNReal.ofReal (A x ^ 2) * volume V) by gcongr) ?_
  rw [lintegral_mul_const' _ _ measure_closedBall_lt_top.ne]
  have hpower (x : Space3) : A x ^ 2 = (C^2 * m ^ (2 * (K - τ * (N : ℝ)))) *
      (1 + ‖m⁻¹ • x‖) ^ (-(2 * (N : ℝ))) := by
    have hp (u : ℝ) (hu : 0 ≤ u) (e : ℝ) : (u ^ e) ^ (2 : ℕ) = u ^ (2 * e) := by
      rw [← Real.rpow_mul_natCast hu]
      push_cast
      rw [mul_comm]
    unfold A
    rw [mul_pow, mul_pow, hp _ hm.le, hp _ (by positivity), mul_neg]
  let a := C ^ 2 * m ^ (2 * (K - τ * (N : ℝ)))
  let W (x : Space3) := ENNReal.ofReal ((1 + ‖m⁻¹ • x‖) ^ (-(2 * (N : ℝ))))
  have hpoint (x : Space3) : ENNReal.ofReal (A x ^ 2) = ENNReal.ofReal a * W x := by
    rw [hpower]
    exact ENNReal.ofReal_mul (by positivity : 0 ≤ a)
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, shell_ball_volume B hm]
  have hwhole : (∫⁻ x in S, W x) ≤ ∫⁻ x, W x := by
    simpa only [Measure.restrict_univ] using
      lintegral_mono_set (μ := volume) (f := W) (subset_univ S)
  refine le_trans (show _ ≤ ENNReal.ofReal (r ^ 3) *
    ((ENNReal.ofReal a * ∫⁻ x, W x) *
      (ENNReal.ofReal (m ^ 21) * volume (closedBall (0 : Shell 7) B))) by gcongr) ?_
  dsimp only [a, W]
  rw [scaled_weight_integral N hN hm, ENNReal.ofReal_mul (sq_nonneg C)]
  have hsc : ENNReal.ofReal (m ^ (2 * (K - τ * (N : ℝ)))) * ENNReal.ofReal (m ^ 3) *
      ENNReal.ofReal (m ^ 21) = ENNReal.ofReal (m ^ (2 * (K - τ * (N : ℝ)) + 24)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hm.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_natCast m 3, ← Real.rpow_natCast m 21,
      ← Real.rpow_add hm, ← Real.rpow_add hm]
    congr 1
    norm_num
    ring
  calc
    _ = base * ENNReal.ofReal (m ^ (2 * (K - τ * (N : ℝ)) + 24)) := by
      rw [← hsc]
      unfold base J
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = ENNReal.ofReal (base.toReal * m ^ (2 * (K - τ * (N : ℝ)) + 24)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hbase]
    _ ≤ _ := hfin

end QG.Scalar.Records.SmoothOutgoingHard
