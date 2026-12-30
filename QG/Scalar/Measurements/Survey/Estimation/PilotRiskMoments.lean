import QG.Canonical.Stations

/-! Finite weighted moments and the success/miss decomposition for pilot fits. -/

noncomputable section

open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {ι : Type*}

def recordMoment (s : Finset ι) (weight error : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ r ∈ s, weight r * (error r)^p

def recordMomentOn (s : Finset ι) (weight : ι → ℝ) (event : ι → Prop) (error : ι → ℝ)
    (p : ℕ) : ℝ :=
  ∑ r ∈ s, if event r then weight r * (error r)^p else 0

def recordMass (s : Finset ι) (weight : ι → ℝ) (event : ι → Prop) : ℝ :=
  ∑ r ∈ s, if event r then weight r else 0

theorem recordMomentOn_true (s : Finset ι) (weight f : ι → ℝ) (p : ℕ) :
    recordMomentOn s weight (fun _ => True) f p = recordMoment s weight f p := by
  simp [recordMomentOn, recordMoment]

theorem recordMomentOn_scale (s : Finset ι) (weight : ι → ℝ) (event : ι → Prop) (f : ι → ℝ)
    (a : ℝ) (p : ℕ) :
    recordMomentOn s weight event (fun r => a * f r) p = a^p * recordMomentOn s weight event f p := by
  unfold recordMomentOn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : event r
  · rw [ite_eq_left h, ite_eq_left h, mul_pow]
    ring
  · simp [h]

theorem recordMomentOn_le (s : Finset ι) (weight : ι → ℝ) (event : ι → Prop) {f g : ι → ℝ}
    (hWeight : ∀ r ∈ s, 0 ≤ weight r) (hf : ∀ r ∈ s, event r → 0 ≤ f r)
    (hfg : ∀ r ∈ s, event r → f r ≤ g r) (p : ℕ) :
    recordMomentOn s weight event f p ≤ recordMomentOn s weight event g p := by
  apply Finset.sum_le_sum
  intro r hr
  by_cases h : event r
  · simp only [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf r hr h) (hfg r hr h) p) (hWeight r hr)
  · simp only [ite_eq_right h, le_refl]

/-- Weighted Markov on the original finite records, with no normalization assumption. -/
theorem recordMass_le_moment (s : Finset ι) (weight error : ι → ℝ) (event : ι → Prop)
    (hWeight : ∀ r ∈ s, 0 ≤ weight r) (hError : ∀ r ∈ s, 0 ≤ error r)
    {τ : ℝ} (hτ : 0 < τ) (p : ℕ) (hEvent : ∀ r ∈ s, event r → τ ≤ error r) :
    recordMass s weight event ≤ recordMoment s weight error p / τ^p := by
  unfold recordMass recordMoment
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro r hr
  by_cases he : event r
  · rw [ite_eq_left he, le_div_iff₀ (pow_pos hτ p)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le (hEvent r hr he) p) (hWeight r hr)
  · rw [ite_eq_right he]
    exact div_nonneg (mul_nonneg (hWeight r hr) (pow_nonneg (hError r hr) p)) (pow_nonneg hτ.le p)

private theorem add_pow_le_twopow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a+b)^p ≤ 2^p * (a^p+b^p) := by
  have hMax : (max a b)^p ≤ a^p+b^p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg ha p)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hb p)
  calc
    _ ≤ (2*max a b)^p := pow_le_pow_left₀ (add_nonneg ha hb)
      (by linarith [le_max_left a b, le_max_right a b]) p
    _ = 2^p * (max a b)^p := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hMax (by positivity)

/-- On successful records the error is bounded by the noise and mesh. On
misses only the deterministic diameter bound is used. -/
theorem recordMoment_success_miss (s : Finset ι) (weight error noise : ι → ℝ) (good : ι → Prop)
    (hWeight : ∀ r ∈ s, 0 ≤ weight r) (hError : ∀ r ∈ s, 0 ≤ error r)
    (hNoise : ∀ r ∈ s, good r → 0 ≤ noise r) {mesh diam : ℝ} (hMesh : 0 ≤ mesh)
    (hFit : ∀ r ∈ s, good r → error r ≤ noise r + mesh)
    (hDiam : ∀ r ∈ s, ¬good r → error r ≤ diam) (p : ℕ) :
    recordMoment s weight error p ≤
      2^p * (recordMomentOn s weight good noise p + mesh^p * ∑ r ∈ s, weight r) +
        diam^p * recordMass s weight (fun r => ¬good r) := by
  unfold recordMoment recordMomentOn recordMass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  have hw := hWeight r hr
  by_cases hg : good r
  · simp only [ite_eq_left hg, ite_eq_right (not_not_intro hg), mul_zero, add_zero]
    calc
      _ ≤ weight r * (noise r + mesh)^p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hError r hr) (hFit r hr hg) p) hw
      _ ≤ weight r * (2^p * ((noise r)^p+mesh^p)) :=
        mul_le_mul_of_nonneg_left (add_pow_le_twopow_mul (hNoise r hr hg) hMesh p) hw
      _ = _ := by ring
  · simp only [ite_eq_right hg, ite_eq_left hg, zero_add]
    calc
      _ ≤ weight r * diam^p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hError r hr) (hDiam r hr hg) p) hw
      _ ≤ _ := by
        rw [mul_comm (weight r) (diam^p)]
        exact le_add_of_nonneg_left (by positivity)

theorem recordMass_union₃_le (s : Finset ι) (weight : ι → ℝ) (f g h : ι → Prop)
    (hWeight : ∀ r ∈ s, 0 ≤ weight r) :
    recordMass s weight (fun r => f r ∨ g r ∨ h r) ≤
      recordMass s weight f + recordMass s weight g + recordMass s weight h := by
  unfold recordMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  have hw := hWeight r hr
  by_cases hf : f r <;> by_cases hg : g r <;> by_cases hh : h r <;>
    simp [hf, hg, hh, hw]

end QG.Scalar.Measurements.Stations
