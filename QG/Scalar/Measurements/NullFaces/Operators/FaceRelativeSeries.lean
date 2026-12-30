import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeScalar
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Normalized spectral mass cancellation and the support-failure contribution. -/

noncomputable section
open scoped ENNReal

namespace QG.Scalar.Laboratory.RelativeVariational

/-- The logarithmic term in a complete pair of spectral bases. -/
def logTerm (p q overlap : ℝ) : ℝ := (overlap * p) * (Real.log p - Real.log q)

/-- The positive mass-corrected contribution in a complete pair of spectral bases. -/
def spectralTerm (p q overlap : ℝ) : ℝ≥0∞ := ENNReal.ofReal overlap * massRelative p q

private theorem log_correction_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ p * (Real.log p - Real.log q) - p + q := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_sub, mul_one, mul_comm p (q / p), div_mul_cancel₀ _ hp.ne'] at hmul
  linarith

private theorem correction_value {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hs : 0 < p → q = 0 → c = 0) :
    0 ≤ logTerm p q c - c * p + c * q ∧
      spectralTerm p q c = ENNReal.ofReal (logTerm p q c - c * p + c * q) := by
  rcases hp.eq_or_lt with hp0 | hp
  · rw [← hp0]
    simp only [logTerm, zero_mul, mul_zero, sub_zero, zero_add, spectralTerm, massRelative,
      ite_true, ← ENNReal.ofReal_mul hc, and_true]
    exact mul_nonneg hc hq
  rcases hq.eq_or_lt with hq0 | hq
  · rw [hs hp hq0.symm]
    simp [logTerm, spectralTerm]
  have hdist : logTerm p q c - c * p + c * q =
      c * (p * (Real.log p - Real.log q) - p + q) := by unfold logTerm; ring
  rw [hdist]
  refine ⟨mul_nonneg hc (log_correction_nonneg hp hq), ?_⟩
  rw [spectralTerm, massRelative, ite_eq_right hp.ne', ite_eq_right hq.ne', ← ENNReal.ofReal_mul hc,
    Real.log_div hp.ne' hq.ne']

private theorem correction_cancel {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hs : 0 < p → q = 0 → c = 0) :
    spectralTerm p q c + ENNReal.ofReal (-logTerm p q c) + ENNReal.ofReal (c * p) =
      ENNReal.ofReal (logTerm p q c) + ENNReal.ofReal (c * q) := by
  obtain ⟨hg, he⟩ := correction_value hp hq hc hs
  rw [he]
  have hp' := mul_nonneg hc hp
  have hq' := mul_nonneg hc hq
  rcases le_total 0 (logTerm p q c) with hd | hd
  · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hd), add_zero,
      ← ENNReal.ofReal_add hg hp', ← ENNReal.ofReal_add hd hq']
    congr 1
    ring
  · rw [ENNReal.ofReal_eq_zero.mpr hd, zero_add,
      ← ENNReal.ofReal_add hg (neg_nonneg.mpr hd),
      ← ENNReal.ofReal_add (add_nonneg hg (neg_nonneg.mpr hd)) hp']
    congr 1
    ring

/-- Under support containment, the sum of negative logarithmic terms is bounded
by the reference mass of the sampled spectral pairs. -/
theorem negative_log_le_mass {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hs : 0 < p → q = 0 → c = 0) :
    ENNReal.ofReal (-logTerm p q c) ≤ ENNReal.ofReal (c * q) := by
  have h := (correction_value hp hq hc hs).1
  have hp' := mul_nonneg hc hp
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- On normalized complete spectral pairs, the mass correction converts the
positive series to the difference of the original two logarithmic sums. -/
theorem massRelative_series_supported {β : Type*} (p q c : β → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, 0 ≤ c i)
    (hs : ∀ i, 0 < p i → q i = 0 → c i = 0)
    (hP : (∑' i, ENNReal.ofReal (c i * p i)) = 1)
    (hQ : (∑' i, ENNReal.ofReal (c i * q i)) = 1) :
    (∑' i, spectralTerm (p i) (q i) (c i)) =
      (∑' i, ENNReal.ofReal (logTerm (p i) (q i) (c i))) -
        ∑' i, ENNReal.ofReal (-logTerm (p i) (q i) (c i)) := by
  have hneg : (∑' i, ENNReal.ofReal (-logTerm (p i) (q i) (c i))) ≤ 1 := by
    rw [← hQ]
    exact ENNReal.tsum_le_tsum fun i => negative_log_le_mass (hp i) (hq i) (hc i) (hs i)
  have hfin : (∑' i, ENNReal.ofReal (-logTerm (p i) (q i) (c i))) ≠ ⊤ :=
    (hneg.trans_lt ENNReal.one_lt_top).ne
  have hsum := tsum_congr (L := SummationFilter.unconditional β)
    fun i => correction_cancel (hp i) (hq i) (hc i) (hs i)
  simp only [ENNReal.tsum_add, hP, hQ] at hsum
  exact ENNReal.eq_sub_of_add_eq hfin ((ENNReal.add_left_inj ENNReal.one_ne_top).mp hsum)

/-- A single positive-mass overlap into the second kernel gives an
infinite positive series. -/
theorem massRelative_series_support_failure {β : Type*} (p q c : β → ℝ)
    (i : β) (hp : 0 < p i) (hq : q i = 0) (hc : 0 < c i) :
    (∑' k, spectralTerm (p k) (q k) (c k)) = ⊤ := by
  apply top_unique
  have h : spectralTerm (p i) (q i) (c i) = ⊤ := by
    rw [spectralTerm, massRelative, ite_eq_right hp.ne', ite_eq_left hq,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  rw [← h]
  exact ENNReal.le_tsum (f := fun k => spectralTerm (p k) (q k) (c k)) i

end QG.Scalar.Laboratory.RelativeVariational
