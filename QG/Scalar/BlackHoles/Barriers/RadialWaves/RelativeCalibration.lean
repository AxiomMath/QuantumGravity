import QG.Scalar.BlackHoles.Barriers.RadialWaves.RelativeStationarity
import QG.Scalar.BlackHoles.Barriers.RadialWaves.RelativeSmooth
import QG.Scalar.BlackHoles.Barriers.RadialWaves.ExteriorCurrent
import QG.Scalar.BlackHoles.Barriers.RadialWaves.AdvancedCurrent

/-! Combine the signed exterior currents with the advanced branch and
the relative pressure. Neither its normalization nor the time independence
of the response is required as input. -/

noncomputable section
open Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric comparison entries)
open QG.Canonical.BH.Late (advanced variation calibrated)
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

variable {F : Barrier} {i : ModeIndex} {k a : ℝ} {b β : ℝ → ℝ}
    {Y : Plane → ℂ} {A : Bool → Plane → ℂ} {U : Bool → Plane → Stress}

theorem horizon_transmission (hk : 0 < k) (ha₀ : 0 < a) (ha : a < 2)
    (hb : step (fun r => (1-b r)/2) 3 5)
    (hc : comparison F i k 1 b false Y) (hy : advanced i k a b Y)
    (hs : ∀ n : ℕ, ContDiffOn ℝ n Y {p | a < p.2}) :
    ‖Y (0,2)‖^2 = Γ F i.type i.degree k := by
  have h := advanced_modeCurrent_eq_horizon ha₀ ha hb hy hs (0, 5/2)
    (by change (5/2 : ℝ) ∈ Ioo a 3; constructor <;> linarith)
  rw [(comparison_modeCurrent hk hb hc _ (by norm_num)).2] at h
  simp only [Bool.false_eq_true, ite_false, neg_one_mul] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr hk.ne') h.symm

private theorem full_branch_current
    (hk : 0 < k) (ha₀ : 0 < a) (ha : a < 2) (hb : step (fun r => (1-b r)/2) 3 5)
    (hc : ∀ h, comparison F i k 1 b h (A h))
    (hy : advanced i k a b (A false))
    (hs : ∀ n : ℕ, ContDiffOn ℝ n (A false) {p | a < p.2})
    (h : Bool) (p : Plane) (hp : (if h then 2 else a) < p.2) :
    ModeHarmonicAt k (A h) p ∧
      modeCurrent b (A h) p = (if h then 1 else -1) * k * Γ F i.type i.degree k := by
  by_cases he : 2 < p.2
  · exact comparison_modeCurrent hk hb (hc h) p he
  cases h
  · have hcp : p.2 ∈ Ioo a 3 := ⟨hp, by linarith⟩
    obtain ⟨hm, hcur⟩ := advanced_modeCurrent ha₀ ha hb hy hs p hcp
    exact ⟨hm, hcur.trans (comparison_modeCurrent hk hb (hc false) _ (by norm_num)).2⟩
  · exact (he hp).elim

private theorem branch_response {h : Bool}
    (hk : 0 < k) (ha₀ : 0 < a) (ha : a < 2) (hb : step (fun r => (1-b r)/2) 3 5)
    (hc : ∀ h, comparison F i k 1 b h (A h))
    (hy : advanced i k a b (A false))
    (hv : ∀ h, variation (vacMetric 1 b) i (A h) (U h) {p | (if h then 2 else a) < p.2})
    (t x : ℝ) (hx : (if h then 2 else a) < x) :
    (U h (t,x)).1 = (U h (0,x)).1 ∧
    4 * Real.pi * x^2 * (U h (t,x)).1 1 0 =
      -(if h then 1 else -1) * (k^2 * Γ F i.type i.degree k) := by
  have hsep (p : Plane) (hp : (if h then 2 else a) < p.2) :
      A h p = QG.ScalarModel.cis (-k*p.1) * A h (0,p.2) := by
    by_cases he : 2 < p.2
    · exact comparison_separated (hc h) p he
    cases h
    · exact (hy p ⟨hp, by linarith⟩).1
    · exact (he hp).elim
  obtain ⟨_, _, _, _, hs, _⟩ := hv false
  obtain ⟨hm, hcur⟩ := full_branch_current hk ha₀ ha hb hc hy
    (fun n => (hs n).2.2) h (t,x) hx
  refine ⟨relative_response_stationary hsep (hv h) t x hx, ?_⟩
  obtain ⟨_, _, _, _, _, hu⟩ := hv h
  have hp : 0 < x := lt_of_lt_of_le ha₀ (le_trans (by split <;> linarith) hx.le)
  rw [(hu (t,x) hx).2, relative_pressure_flux i hb hp hm, hcur]
  ring

/-- A single response for the two relative variations. Both time
independence and the constant outward luminosity hold on the full
unit-mass chart, including the horizon and the transition layer. -/
theorem calibrated_of_variations (hk : 0 < k) (ha₀ : 1.98 < a) (ha : a < 2)
    (hb : step (fun r => (1-b r)/2) 3 5) (hβ : step β 3 5)
    (hc : ∀ h, comparison F i k 1 b h (A h)) (hy : advanced i k a b (A false))
    (hv : ∀ h, variation (vacMetric 1 b) i (A h) (U h) {p | (if h then 2 else a) < p.2})
    (hs : ∀ n : ℕ, ContDiffOn ℝ n (A false) {p | 1.98 < p.2}) :
    ∃ Q, calibrated F i k a b β Q := by
  obtain ⟨Q, hQ, hQ₀⟩ := relative_entries_smooth (D := k^2 * Γ F i.type i.degree k)
    ha₀ ha hb hβ hv hs
  refine ⟨Q, A, U, fun h => ⟨hc h, hv h⟩, hy, hQ, ?_⟩
  intro t x hx
  have h := branch_response (h := false) hk (by linarith) ha hb hc hy hv t x hx
  simp only [Bool.false_eq_true, ite_false, neg_neg, one_mul] at h
  dsimp only
  rw [hQ₀ x hx]
  by_cases h₂ : 2 < x
  · have hj := branch_response (h := true) hk (by linarith) ha hb hc hy hv t x h₂
    simp only [ite_true, neg_one_mul] at hj
    constructor
    · simp only [entries, Prod.fst_sub, Prod.smul_fst, h.1, hj.1]
      rfl
    · simp only [Prod.fst_sub, Prod.smul_fst, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination β x * hj.2 - (1 - β x) * h.2
  · have hzero := hβ.2.2.2.1 x (by linarith)
    simp only [hzero, zero_smul, sub_zero, one_smul, zero_sub]
    constructor
    · simp only [entries, Prod.fst_neg, h.1]
      rfl
    · simp only [Prod.fst_neg, Matrix.neg_apply, mul_neg, h.2]

end QG.Scalar.Barriers
