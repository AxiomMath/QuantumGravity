import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs

/-! Calibrate the ordinary mean energy using disjoint smooth shell profiles. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Binding
open scoped Classical ContDiff Topology

namespace QG.Scalar.Microscopic.PhysicalHardShellMean

open PhysicalHardShellCutoffs

private theorem compact_sq {f : Shell 8 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun k => f k ^ 2) := hf.comp_left (g := fun t => t ^ 2) (by simp)

private theorem energy_continuous (c : Constants) : Continuous (Body.energy c (n := 8)) := by
  unfold Body.energy frequency
  fun_prop

private theorem sq_integrable {c : Constants} {e δ : ℝ} (T : Profile c e δ) :
    Integrable (fun k => T.fn k ^ 2) :=
  (T.smooth.continuous.pow 2).integrable_of_hasCompactSupport (compact_sq T.compact)

private theorem moment_integrable {c : Constants} {e δ : ℝ} (T : Profile c e δ) :
    Integrable (fun k => Body.energy c k * T.fn k ^ 2) :=
  ((energy_continuous c).mul (T.smooth.continuous.pow 2)).integrable_of_hasCompactSupport
    (compact_sq T.compact).mul_left

private def mean {c : Constants} {e δ : ℝ} (T : Profile c e δ) : ℝ :=
  ∫ k, Body.energy c k * T.fn k ^ 2

private theorem mean_bounds {c : Constants} {e δ : ℝ} (T : Profile c e δ) :
    mean T ∈ Icc (e - δ/2) (e + δ/2) := by
  have h (k : Shell 8) (hk : T.fn k ≠ 0) := abs_le.mp (T.support k (subset_tsupport _ hk)).2.1
  constructor
  · have hi := integral_mono ((sq_integrable T).const_mul (e-δ/2)) (moment_integrable T)
      (fun k => show (e-δ/2) * T.fn k ^ 2 ≤ Body.energy c k * T.fn k ^ 2 from by
        by_cases hk : T.fn k = 0
        · simp [hk]
        · exact mul_le_mul_of_nonneg_right (by linarith [(h k hk).1]) (sq_nonneg _))
    simpa only [integral_const_mul, T.normalized, mul_one, mean] using hi
  · have hi := integral_mono (moment_integrable T) ((sq_integrable T).const_mul (e+δ/2))
      (fun k => show Body.energy c k * T.fn k ^ 2 ≤ (e+δ/2) * T.fn k ^ 2 from by
        by_cases hk : T.fn k = 0
        · simp [hk]
        · exact mul_le_mul_of_nonneg_right (by linarith [(h k hk).2]) (sq_nonneg _))
    simpa only [integral_const_mul, T.normalized, mul_one, mean] using hi

/-- The unphased real coefficient, with exact unit mass and ordinary mean. -/
structure Centered (c : Constants) (m τ C : ℝ) (g : Shell 8 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  perm : ∀ k (p : Equiv.Perm (Fin 8)), g (k ∘ p) = g k
  rotate : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) k, g (vacancyShellIsometry R 8 k) = g k
  support : ∀ k ∈ tsupport g,
    (∀ j, frequency c (k j) ∈ Body.hardBand m) ∧
    |Body.energy c k - m| + ‖Body.momentum c k‖ ≤ C * m^(-1+τ)
  normalized : (∫ k, g k ^ 2) = 1
  energyMean : (∫ k, Body.energy c k * g k ^ 2) = m

/-- Two separated energy windows straddle the target. Their squared weights
are determined by their actual means, giving the target ordinary mean exactly. -/
theorem exists_centered_explicit (c : Constants) {m τ C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    let δ := min (m/16) ((C * m^(-1+τ))/4)
    let hδ : 0 < δ := lt_min (by positivity) (by positivity)
    let heLo : 0 < m - δ := by linarith [min_le_left (m/16) ((C * m^(-1+τ))/4)]
    let heHi : 0 < m + δ := add_pos hm hδ
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      Centered c m τ C (fun k =>
        Real.sqrt a * (profile c heLo hδ).fn k + Real.sqrt b * (profile c heHi hδ).fn k) := by
  let δ := min (m/16) ((C * m^(-1+τ))/4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδm : δ ≤ m/16 := min_le_left _ _
  have hδC : δ ≤ (C * m^(-1+τ))/4 := min_le_right _ _
  let lo := profile c (e := m-δ) (δ := δ) (by linarith) hδ
  let hi := profile c (e := m+δ) (δ := δ) (by linarith) hδ
  have hl : mean lo < m := (mean_bounds lo).2.trans_lt (by linarith)
  have hh : m < mean hi := (show m < m + δ - δ/2 by linarith).trans_le (mean_bounds hi).1
  let a := (mean hi - m) / (mean hi - mean lo)
  let b := (m - mean lo) / (mean hi - mean lo)
  have hd : 0 < mean hi - mean lo := sub_pos.mpr (hl.trans hh)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hh.le) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl.le) hd.le
  have hsum : a + b = 1 := by
    dsimp [a, b]
    field_simp [hd.ne']
    ring
  have hmean : a * mean lo + b * mean hi = m := by
    dsimp [a, b]
    field_simp [hd.ne']
    ring
  let g (k : Shell 8) := Real.sqrt a * lo.fn k + Real.sqrt b * hi.fn k
  have hcross (k : Shell 8) : lo.fn k * hi.fn k = 0 := by
    by_contra! h
    have hlk := abs_le.mp (lo.support k (subset_tsupport _ (left_ne_zero_of_mul h))).2.1
    have hhk := abs_le.mp (hi.support k (subset_tsupport _ (right_ne_zero_of_mul h))).2.1
    linarith [hlk.2, hhk.1]
  have hsplit (k : Shell 8) : g k ^ 2 = a * lo.fn k ^ 2 + b * hi.fn k ^ 2 := by
    calc
      _ = (Real.sqrt a)^2 * lo.fn k ^ 2 + (Real.sqrt b)^2 * hi.fn k ^ 2 +
          (2 * Real.sqrt a * Real.sqrt b) * (lo.fn k * hi.fn k) := by unfold g; ring
      _ = _ := by rw [hcross, mul_zero, add_zero, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hf : HasCompactSupport g :=
    (lo.compact.comp_left (g := fun t => Real.sqrt a * t) (mul_zero _)).add
      (hi.compact.comp_left (g := fun t => Real.sqrt b * t) (mul_zero _))
  refine ⟨a, b, ha, hb, hsum, ?_⟩
  change Centered c m τ C g
  refine ⟨(contDiff_const.mul lo.smooth).add (contDiff_const.mul hi.smooth),
    hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro k p
    simp [g, lo.perm, hi.perm]
  · intro R k
    simp [g, lo.rotate, hi.rotate]
  · intro k hk
    have hk' : k ∈ tsupport lo.fn ∪ tsupport hi.fn := by
      apply (closure_minimal (t := tsupport lo.fn ∪ tsupport hi.fn) ?_
        (isClosed_closure.union isClosed_closure)) hk
      intro p hp
      by_contra! hz
      have hzlo : lo.fn p = 0 := by
        by_contra hn
        exact hz (Or.inl (subset_tsupport _ hn))
      have hzhi : hi.fn p = 0 := by
        by_contra hn
        exact hz (Or.inr (subset_tsupport _ hn))
      exact hp (by simp [g, hzlo, hzhi])
    rcases hk' with h | h
    · obtain ⟨hleg, hE, hp⟩ := lo.support k h
      refine ⟨fun j => ?_, ?_⟩
      · have hj := abs_le.mp (hleg j)
        change m/25 < frequency c (k j) ∧ frequency c (k j) < m/3
        constructor <;> linarith [hj.1, hj.2]
      · have he := abs_le.mp hE
        have hE' : |Body.energy c k - m| ≤ 3*δ/2 := abs_le.mpr ⟨by linarith [he.1], by linarith [he.2]⟩
        linarith
    · obtain ⟨hleg, hE, hp⟩ := hi.support k h
      refine ⟨fun j => ?_, ?_⟩
      · have hj := abs_le.mp (hleg j)
        change m/25 < frequency c (k j) ∧ frequency c (k j) < m/3
        constructor <;> linarith [hj.1, hj.2]
      · have he := abs_le.mp hE
        have hE' : |Body.energy c k - m| ≤ 3*δ/2 := abs_le.mpr ⟨by linarith [he.1], by linarith [he.2]⟩
        linarith
  · simp_rw [hsplit]
    rw [integral_add ((sq_integrable lo).const_mul a) ((sq_integrable hi).const_mul b),
      integral_const_mul, integral_const_mul, lo.normalized, hi.normalized, mul_one, mul_one]
    exact hsum
  · simp_rw [hsplit, mul_add, mul_left_comm (Body.energy c _)]
    rw [integral_add ((moment_integrable lo).const_mul a) ((moment_integrable hi).const_mul b),
      integral_const_mul, integral_const_mul]
    exact hmean

/-- The original exact-mean supplier, forgetting the explicit weights. -/
theorem exists_centered (c : Constants) {m τ C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    ∃ g, Centered c m τ C g := by
  obtain ⟨a, b, _, _, _, h⟩ := exists_centered_explicit c (τ := τ) hm hC
  exact ⟨_, h⟩

end QG.Scalar.Microscopic.PhysicalHardShellMean
