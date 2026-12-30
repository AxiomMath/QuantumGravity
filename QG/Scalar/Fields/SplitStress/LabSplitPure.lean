import QG.ScalarModel.Observables

/-! The pure-pair L² estimate in the resolved stress calculation (`sp:III:stress`). -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace FourierTransform

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

private def pureLeg (ρ : ℝ) (k : Space3) : ℝ :=
  ‖k‖ / (1 + ρ * ‖k‖) ^ 6

private theorem pureLeg_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (k : Space3) :
    0 ≤ pureLeg ρ k := by
  unfold pureLeg
  positivity

private theorem pureLeg_one_integrable : Integrable (pureLeg 1) := by
  have hi := integrable_one_add_norm (μ := (volume : Measure Space3)) (r := 5)
    (by norm_num [Space3, finrank_euclideanSpace_fin])
  have hm : Continuous (pureLeg 1) := by
    unfold pureLeg
    exact continuous_norm.div (by fun_prop) (fun k => by positivity)
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (pureLeg_nonneg zero_le_one k), pureLeg, one_mul,
    Real.rpow_neg (by positivity), Real.rpow_ofNat, ← one_div]
  have hp : 0 < 1 + ‖k‖ := by positivity
  refine (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)).trans_eq ?_
  rw [show (6 : ℕ) = 5 + 1 by rfl, pow_succ, div_mul_eq_div_div_swap, div_self hp.ne']

/-- The uniform tensor constant is the one-leg integral at unit width. -/
def labSplitPureConstant : ℝ := ∫ k, pureLeg 1 k

theorem labSplitPureConstant_nonneg : 0 ≤ labSplitPureConstant :=
  integral_nonneg (pureLeg_nonneg zero_le_one)

private theorem pureLeg_eq_scale {ρ : ℝ} (hρ : 0 < ρ) (k : Space3) :
    pureLeg ρ k = ρ⁻¹ * pureLeg 1 (ρ • k) := by
  rw [pureLeg, pureLeg, one_mul, norm_smul, Real.norm_of_nonneg hρ.le,
    ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]

private theorem pureLeg_integrable {ρ : ℝ} (hρ : 0 < ρ) : Integrable (pureLeg ρ) := by
  have hi := (pureLeg_one_integrable.comp_smul hρ.ne').const_mul ρ⁻¹
  exact hi.congr (ae_of_all _ fun k => (pureLeg_eq_scale hρ k).symm)

private theorem pureLeg_integral {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ k, pureLeg ρ k) = labSplitPureConstant / ρ ^ 4 := by
  simp_rw [pureLeg_eq_scale hρ]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (pureLeg 1) ρ (hR := hρ.le),
    smul_eq_mul, show Module.finrank ℝ Space3 = 3 from finrank_euclideanSpace_fin,
    ← labSplitPureConstant, div_eq_mul_inv, ← mul_assoc, ← mul_inv, ← pow_succ', mul_comm]

private theorem pure_envelope_sq_le {ρ A : ℝ} (hρ : 0 < ρ) (k l : Space3) :
    (A * Real.sqrt (‖k‖ * ‖l‖) / (1 + ρ * (‖k‖ + ‖l‖)) ^ 6) ^ 2 ≤
      A ^ 2 * (pureLeg ρ k * pureLeg ρ l) := by
  let a := ρ * ‖k‖
  let b := ρ * ‖l‖
  have ha : 0 ≤ a := mul_nonneg hρ.le (norm_nonneg _)
  have hb : 0 ≤ b := mul_nonneg hρ.le (norm_nonneg _)
  have hsum : 1 + ρ * (‖k‖ + ‖l‖) = 1 + a + b := by simp only [a, b, mul_add]; ring
  have hD : (1 + a) ^ 6 * (1 + b) ^ 6 ≤ ((1 + a + b) ^ 6) ^ 2 := by
    rw [← mul_pow, pow_two ((1 + a + b) ^ 6), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) 6
  calc
    _ = (A ^ 2 * (‖k‖ * ‖l‖)) / ((1 + a + b) ^ 6) ^ 2 := by
      rw [hsum, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ (A ^ 2 * (‖k‖ * ‖l‖)) / ((1 + a) ^ 6 * (1 + b) ^ 6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    _ = _ := by rw [pureLeg, pureLeg, div_mul_div_comm, ← mul_div_assoc]

private theorem pure_norm_sq_eq_integral (f : Lp ℂ 2 (volume : Measure (Space3 × Space3))) :
    ‖f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun p => (norm_sq_eq_re_inner (𝕜 := ℂ) (f p)).symm)

/-- A measurable pure-pair kernel under the sixth-power time envelope belongs
to L² of product Lebesgue measure, with a bound uniform in positive width. -/
theorem labSplitPure_estimate {K : Space3 × Space3 → ℂ} {ρ A : ℝ}
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hm : AEMeasurable K volume)
    (hdom : ∀ᵐ p ∂volume, ‖K p‖ ≤
      A * Real.sqrt (‖p.1‖ * ‖p.2‖) / (1 + ρ * (‖p.1‖ + ‖p.2‖)) ^ 6) :
    ∃ hK : MemLp K 2 volume, ‖hK.toLp K‖ ≤ labSplitPureConstant * A / ρ ^ 4 := by
  let D (p : Space3 × Space3) := A ^ 2 * (pureLeg ρ p.1 * pureLeg ρ p.2)
  have hleg := pureLeg_integrable hρ
  have hD : Integrable D := (hleg.mul_prod hleg).const_mul _
  have hsq : ∀ᵐ p ∂volume, ‖K p‖ ^ 2 ≤ D p := by
    filter_upwards [hdom] with p hp
    exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans (pure_envelope_sq_le hρ p.1 p.2)
  have hm' := hm.aestronglyMeasurable
  have hi : Integrable (fun p => ‖K p‖ ^ 2) :=
    hD.mono' (hm'.norm.pow 2) (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsq)
  let hK := (memLp_two_iff_integrable_sq_norm hm').2 hi
  refine ⟨hK, le_of_pow_le_pow_left₀ two_ne_zero
    (div_nonneg (mul_nonneg labSplitPureConstant_nonneg hA) (pow_nonneg hρ.le _)) ?_⟩
  rw [pure_norm_sq_eq_integral]
  calc
    _ = ∫ p, ‖K p‖ ^ 2 := integral_congr_ae (hK.coeFn_toLp.mono fun p hp => by rw [hp])
    _ ≤ ∫ p, D p := integral_mono_ae hi hD hsq
    _ = _ := by
      change (∫ p, A ^ 2 * (pureLeg ρ p.1 * pureLeg ρ p.2)
        ∂(volume : Measure Space3).prod volume) = _
      rw [integral_const_mul, integral_prod_mul, pureLeg_integral hρ]
      ring

/-- Two Schwartz seminorms control the sixth-power decay of the time Fourier factor. -/
def labSplitPureTimeConstant (g : SchwartzMap ℝ ℂ) : ℝ :=
  2 ^ 6 * (SchwartzMap.seminorm ℝ 0 0 (𝓕 g) + SchwartzMap.seminorm ℝ 6 0 (𝓕 g))

theorem labSplitPureTimeConstant_nonneg (g : SchwartzMap ℝ ℂ) :
    0 ≤ labSplitPureTimeConstant g := by
  unfold labSplitPureTimeConstant
  exact mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

/-- The sixth-power time envelope for the Fourier transform of a Schwartz test. -/
theorem labSplitPureTime_fourier_le (g : SchwartzMap ℝ ℂ) (t : ℝ) :
    ‖(𝓕 g) t‖ ≤ labSplitPureTimeConstant g / (1 + ‖t‖) ^ 6 := by
  let f : SchwartzMap ℝ ℂ := 𝓕 g
  let S₀ := SchwartzMap.seminorm ℝ 0 0 f
  let S₆ := SchwartzMap.seminorm ℝ 6 0 f
  have h₀ : ‖f t‖ ≤ S₀ := by
    simpa only [S₀, pow_zero, one_mul, norm_iteratedFDeriv_zero] using f.le_seminorm ℝ 0 0 t
  have h₆ : ‖t‖ ^ 6 * ‖f t‖ ≤ S₆ := by
    simpa only [S₆, norm_iteratedFDeriv_zero] using f.le_seminorm ℝ 6 0 t
  have hS₀ : 0 ≤ S₀ := apply_nonneg _ _
  have hS₆ : 0 ≤ S₆ := apply_nonneg _ _
  apply (le_div_iff₀ (by positivity : 0 < (1 + ‖t‖) ^ 6)).2
  rw [mul_comm]
  change (1 + ‖t‖) ^ 6 * ‖f t‖ ≤ 2 ^ 6 * (S₀ + S₆)
  by_cases ht : ‖t‖ ≤ 1
  · calc
      _ ≤ 2 ^ 6 * ‖f t‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) 6) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₀.trans (le_add_of_nonneg_right hS₆)) (by positivity)
  · have h : 1 + ‖t‖ ≤ 2 * ‖t‖ := by linarith [lt_of_not_ge ht]
    calc
      _ ≤ (2 * ‖t‖) ^ 6 * ‖f t‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) h 6) (norm_nonneg _)
      _ = 2 ^ 6 * (‖t‖ ^ 6 * ‖f t‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₆.trans (le_add_of_nonneg_left hS₀)) (by positivity)

/-- Apply the estimate to a time Fourier factor. The energy hypothesis holds
for either sign of the pure-pair sum of the two momentum norms. -/
theorem labSplitPure_fourier {K : Space3 × Space3 → ℂ} {ρ B : ℝ}
    (g : SchwartzMap ℝ ℂ) {ω : Space3 × Space3 → ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hm : AEMeasurable K volume)
    (hω : ∀ᵐ p ∂volume, ‖p.1‖ + ‖p.2‖ ≤ ‖ω p‖)
    (hdom : ∀ᵐ p ∂volume, ‖K p‖ ≤
      B * Real.sqrt (‖p.1‖ * ‖p.2‖) * ‖(𝓕 g) (ρ * ω p)‖) :
    ∃ hK : MemLp K 2 volume,
      ‖hK.toLp K‖ ≤ labSplitPureConstant * (B * labSplitPureTimeConstant g) / ρ ^ 4 := by
  have hT := labSplitPureTimeConstant_nonneg g
  refine labSplitPure_estimate hρ (mul_nonneg hB hT) hm ?_
  filter_upwards [hω, hdom] with p hEnergy hp
  have hD : 1 + ρ * (‖p.1‖ + ‖p.2‖) ≤ 1 + ‖ρ * ω p‖ := by
    rw [norm_mul, Real.norm_of_nonneg hρ.le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hEnergy hρ.le)
  calc
    ‖K p‖ ≤ _ := hp
    _ ≤ (B * Real.sqrt (‖p.1‖ * ‖p.2‖)) *
        (labSplitPureTimeConstant g / (1 + ‖ρ * ω p‖) ^ 6) :=
      mul_le_mul_of_nonneg_left (labSplitPureTime_fourier_le g (ρ * ω p)) (by positivity)
    _ ≤ (B * Real.sqrt (‖p.1‖ * ‖p.2‖)) *
        (labSplitPureTimeConstant g / (1 + ρ * (‖p.1‖ + ‖p.2‖)) ^ 6) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hT (by positivity) (pow_le_pow_left₀ (by positivity) hD 6))
        (by positivity)
    _ = _ := by rw [← mul_div_assoc]; ac_rfl

end QG.Scalar.Fields
