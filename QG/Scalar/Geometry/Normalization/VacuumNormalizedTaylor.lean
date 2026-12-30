import QG.Scalar.Geometry.Normalization.VacuumRescaling

/-! Quantitative Taylor estimates at normalized positive points.
Only the fourth derivatives need to converge on compact sets. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

/-- A directional coefficient of the Fréchet Taylor polynomial
at the origin, before division by its factorial. -/
def originDirectionalJet (k : ℕ) (h : Function3) (v : Space3) : ℝ :=
  iteratedFDeriv ℝ k h 0 (fun _ => v)

theorem originDirectionalJet_smul (k : ℕ) (h : Function3) (r : ℝ) (v : Space3) :
    originDirectionalJet k h (r • v) = r^k * originDirectionalJet k h v := by
  unfold originDirectionalJet
  rw [show (fun _ : Fin k => r • v) = (fun i => (fun _ : Fin k => r) i • (fun _ : Fin k => v) i)
    from rfl, ContinuousMultilinearMap.map_smul_univ]
  simp [smul_eq_mul]

/-- The odd Taylor coefficients on the two orientations of a segment
are bounded by its even coefficients and the uniformly small
quartic remainder. -/
theorem normalized_originTaylor_odd_le {H : ℕ → Function3}
    (hS : ∀ n, ContDiff ℝ 4 (H n)) (hN : ∀ n x, 0 ≤ H n x) (h0 : ∀ n, H n 0 = 1)
    (h4 : ∀ R δ : ℝ, 0 < R → 0 < δ → ∀ᶠ n in atTop,
      ∀ y ∈ closedBall (0 : Space3) R, ‖iteratedFDeriv ℝ 4 (H n) y‖ ≤ δ)
    (v : Space3) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ‖originDirectionalJet 1 (H n) v + originDirectionalJet 3 (H n) v / 6‖ ≤
      1 + originDirectionalJet 2 (H n) v / 2 + δ := by
  have hplus (w : Space3) : ∀ᶠ n in atTop,
      0 ≤ 1 + originDirectionalJet 1 (H n) w + originDirectionalJet 2 (H n) w / 2 +
        originDirectionalJet 3 (H n) w / 6 + δ := by
    let E := δ / (‖w‖^4 + 1)
    have hE : 0 < E := by dsimp [E]; positivity
    filter_upwards [h4 (‖w‖ + 1) E (by positivity) hE] with n hn
    obtain ⟨t, ht, htaylor⟩ := cubic_taylor_segment_remainder (hS n) 0 w
    have htMem : t • w ∈ closedBall (0 : Space3) (‖w‖ + 1) := by
      rw [mem_closedBall_iff_norm, sub_zero, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans (by linarith)
    let A := iteratedFDeriv ℝ 4 (H n) (t • w)
    have hA : A (fun _ => w) / 24 ≤ δ := by
      have hAbs : ‖A (fun _ => w)‖ ≤ δ := calc
        _ ≤ ‖A‖ * ‖w‖^4 := by simpa using A.le_opNorm (fun _ => w)
        _ ≤ E * ‖w‖^4 := mul_le_mul_of_nonneg_right (hn _ htMem) (by positivity)
        _ ≤ E * (‖w‖^4 + 1) := mul_le_mul_of_nonneg_left (by linarith) hE.le
        _ = δ := div_mul_cancel₀ δ (by positivity)
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).2
        ((le_abs_self _).trans (hAbs.trans (by linarith)))
    have hEq : H n w = 1 + originDirectionalJet 1 (H n) w +
        originDirectionalJet 2 (H n) w / 2 + originDirectionalJet 3 (H n) w / 6 +
          A (fun _ => w) / 24 := by
      simpa only [zero_add, h0, originDirectionalJet, A] using htaylor
    have hnn := hN n w
    linarith only [hnn, hEq, hA]
  filter_upwards [hplus v, hplus (-v)] with n hpos hneg
  have hminus : (-v) = (-1 : ℝ) • v := by simp
  rw [hminus] at hneg
  norm_num only [originDirectionalJet_smul, neg_pow, one_pow, Nat.reduceMod, ite_eq_left,
    ite_eq_right, one_mul, neg_one_mul] at hneg
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hpos, hneg]

/-- With bounded first and second directional coefficients, local
uniform decay of the fourth derivatives forces the third directional
coefficients to tend to zero. -/
theorem normalized_origin_cubic_tendsto_zero {H : ℕ → Function3}
    (hS : ∀ n, ContDiff ℝ 4 (H n)) (hN : ∀ n x, 0 ≤ H n x) (h0 : ∀ n, H n 0 = 1)
    (h4 : ∀ R δ : ℝ, 0 < R → 0 < δ → ∀ᶠ n in atTop,
      ∀ y ∈ closedBall (0 : Space3) R, ‖iteratedFDeriv ℝ 4 (H n) y‖ ≤ δ)
    (v : Space3) {L Q : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ᶠ n in atTop, ‖originDirectionalJet 1 (H n) v‖ ≤ L)
    (hQ : ∀ᶠ n in atTop, ‖originDirectionalJet 2 (H n) v‖ ≤ Q) :
    Tendsto (fun n => originDirectionalJet 3 (H n) v) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨r, hr⟩ := exists_gt (max 1 (6 * (2 + L + Q / 2) / δ))
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr.le
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hrB : 6 * (2 + L + Q / 2) < r * δ :=
    (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hr)
  filter_upwards [normalized_originTaylor_odd_le hS hN h0 h4 (r • v) zero_lt_one,
    hL, hQ] with n hn hnL hnQ
  simp only [originDirectionalJet_smul, pow_one] at hn
  let a := originDirectionalJet 1 (H n) v
  let b := originDirectionalJet 3 (H n) v
  let d := originDirectionalJet 2 (H n) v
  have hQle : d ≤ Q := (le_abs_self _).trans hnQ
  have hB : ‖r^3 * b / 6‖ ≤ 2 + r^2 * Q / 2 + r * L := by
    calc
      ‖r^3 * b / 6‖ = ‖(r * a + r^3 * b / 6) - r * a‖ := by congr 1; ring
      _ ≤ ‖r * a + r^3 * b / 6‖ + ‖r * a‖ := norm_sub_le _ _
      _ ≤ (1 + r^2 * d / 2 + 1) + r * L := by
        rw [norm_mul, Real.norm_of_nonneg hr₀.le]
        exact add_le_add hn (mul_le_mul_of_nonneg_left hnL hr₀.le)
      _ ≤ 2 + r^2 * Q / 2 + r * L := by
        have hh := mul_le_mul_of_nonneg_left hQle (sq_nonneg r)
        linarith only [hh]
  have hR : 2 + r^2 * Q / 2 + r * L ≤ r^2 * (2 + L + Q / 2) := by
    have hrr : r ≤ r^2 := by nlinarith only [mul_le_mul_of_nonneg_right hr₁ hr₀.le]
    have h2 := mul_le_mul_of_nonneg_right (hr₁.trans hrr) (by norm_num : (0 : ℝ) ≤ 2)
    have hLr := mul_le_mul_of_nonneg_right hrr hL₀
    linarith only [h2, hLr]
  have hFinal : r^3 * ‖b‖ ≤ r^2 * (6 * (2 + L + Q / 2)) := by
    rw [norm_div, norm_mul, Real.norm_of_nonneg (pow_nonneg hr₀.le 3),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at hB
    have hh := (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mp (hB.trans hR)
    nlinarith only [hh]
  have hFinal' : r^2 * (r * ‖b‖) < r^2 * (r * δ) := by
    rw [← mul_assoc, ← pow_succ]
    exact hFinal.trans_lt (mul_lt_mul_of_pos_left hrB (pow_pos hr₀ 2))
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hFinal' (pow_nonneg hr₀.le 2)) hr₀.le

end QG.Scalar.Geometry
