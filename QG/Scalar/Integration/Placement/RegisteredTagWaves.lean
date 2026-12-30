import QG.Scalar.Integration.Placement.RegisteredReserveWaves

/-! Entry and flight-tag supports give the fixed-width reserve tests. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH Boson
open Canonical.BodyPlacement (Supported)

set_option autoImplicit false

/-- The physical entry support or the tag support with lower dyadic weights
on the non-tag legs. The width bounds the full sum of those weights. -/
def EntryOrTagSupport (c : Constants) (C t b m width : ℝ) {n : ℕ} (k : Shell n) : Prop :=
  (m ≤ (∑ i, if t ≤ frequency c (k i) then frequency c (k i) else 0) ∧
    Body.energy c k ≤ C * m ∧ ∀ i, frequency c (k i) ≤ m^(1/8 : ℝ)) ∨
  ∃ (T : Finset (Fin n)) (flat : Fin n → ℝ),
    (T.card : ℝ) ≤ 2 * m^(3/8 : ℝ) ∧
    (∀ i ∈ T, frequency c (k i) ≤ (1 + 1/25) * m^(1/4 : ℝ)) ∧
    (∀ i ∉ T, frequency c (k i) ≤ m^(1/8 : ℝ) ∧
      flat i ≤ frequency c (k i) ∧ frequency c (k i) ≤ 2 * flat i) ∧
    (∑ i ∈ Finset.univ \ T, flat i) ≤ m * width ∧
    b * m ≤ ∑ i ∈ Finset.univ \ T, if t ≤ frequency c (k i) then flat i else 0

/-- The reserve bounds hold uniformly over all supported configurations
at every sufficiently late index. -/
theorem eventually_entryTag_bounds (c : Constants) {C M t b : ℝ} (hb : b ≤ 1/20)
    {w : ℕ → ℝ} (hw : subpower atTop r w 0) :
    ∀ᶠ j in atTop, M ≤ r j ∧ ∀ {n : ℕ} (k : Shell n),
      EntryOrTagSupport c C t b (r j) (w j) k →
      b * r j ≤ (∑ i, if t ≤ frequency c (k i) then frequency c (k i) else 0) ∧
      Body.energy c k ≤ (r j)^(9/8 : ℝ) ∧
      ∀ i, frequency c (k i) ≤ (r j)^(1/2 : ℝ) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/16)).comp hr
  filter_upwards [hr.eventually_ge_atTop (max M 1), hpow.eventually_ge_atTop (max 5 C),
    hw (1/16) (by norm_num)] with j hj hGrow hwj
  let m := r j
  have hm₁ : 1 ≤ m := (le_max_right M 1).trans hj
  have hm : 0 < m := zero_lt_one.trans_le hm₁
  have hFive : 5 ≤ m^(1/16 : ℝ) := (le_max_left 5 C).trans hGrow
  have hWidth : w j ≤ m^(1/16 : ℝ) :=
    (le_abs_self _).trans (by simpa only [zero_add] using hwj)
  refine ⟨(le_max_left M 1).trans hj, ?_⟩
  intro n k hk
  have hFreq (i : Fin n) : 0 ≤ frequency c (k i) :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hLeg : m^(1/8 : ℝ) ≤ m^(1/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hm₁ (by norm_num)
  rcases hk with ⟨high, energy, legs⟩ | ⟨T, flat, count, tags, rest, total, high⟩
  · refine ⟨(mul_le_of_le_one_left hm.le (hb.trans (by norm_num))).trans high, ?_,
      fun i => (legs i).trans hLeg⟩
    refine energy.trans ?_
    rw [show (9/8 : ℝ) = 1/8 + 1 by norm_num, Real.rpow_add_one hm.ne']
    exact mul_le_mul_of_nonneg_right ((le_max_right 5 C).trans (hGrow.trans
      (Real.rpow_le_rpow_of_exponent_le hm₁ (by norm_num)))) hm.le
  · have hHigh : b * m ≤ ∑ i, if t ≤ frequency c (k i) then frequency c (k i) else 0 := calc
      _ ≤ ∑ i ∈ Finset.univ \ T, if t ≤ frequency c (k i) then flat i else 0 := high
      _ ≤ ∑ i ∈ Finset.univ \ T, if t ≤ frequency c (k i) then frequency c (k i) else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        split_ifs
        · exact (rest i (Finset.mem_sdiff.mp hi).2).2.1
        · exact le_rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => ite_nonneg (hFreq i) le_rfl)
    have hRest : (∑ i ∈ Finset.univ \ T, frequency c (k i)) ≤ (1/2) * m^(9/8 : ℝ) := calc
      _ ≤ ∑ i ∈ Finset.univ \ T, 2 * flat i :=
        Finset.sum_le_sum fun i hi => (rest i (Finset.mem_sdiff.mp hi).2).2.2
      _ = 2 * (∑ i ∈ Finset.univ \ T, flat i) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (m * w j) := mul_le_mul_of_nonneg_left total (by norm_num)
      _ ≤ 2 * (m * m^(1/16 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWidth hm.le) (by norm_num)
      _ = 2 * m^(17/16 : ℝ) := by rw [mul_comm m, ← Real.rpow_add_one hm.ne']; norm_num
      _ ≤ ((1/2) * m^(1/16 : ℝ)) * m^(17/16 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hFive]) (Real.rpow_nonneg hm.le _)
      _ = (1/2) * m^(9/8 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hm]; norm_num
    have hTag : (∑ i ∈ T, frequency c (k i)) ≤ (1/2) * m^(9/8 : ℝ) := calc
      _ ≤ ∑ _i ∈ T, (1 + 1/25) * m^(1/4 : ℝ) := Finset.sum_le_sum tags
      _ = (T.card : ℝ) * ((1 + 1/25) * m^(1/4 : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (2 * m^(3/8 : ℝ)) * ((1 + 1/25) * m^(1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_right count (by positivity)
      _ = (2 * (1 + 1/25)) * (m^(3/8 : ℝ) * m^(1/4 : ℝ)) := by ring
      _ = (2 * (1 + 1/25)) * m^(5/8 : ℝ) := by rw [← Real.rpow_add hm]; norm_num
      _ ≤ ((1/2) * m^(1/2 : ℝ)) * m^(5/8 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm.le _)
        have := hFive.trans (Real.rpow_le_rpow_of_exponent_le hm₁
          (show (1/16 : ℝ) ≤ 1/2 by norm_num))
        linarith only [this]
      _ = (1/2) * m^(9/8 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hm]; norm_num
    refine ⟨hHigh, ?_, fun i => ?_⟩
    · change (∑ i, frequency c (k i)) ≤ m^(9/8 : ℝ)
      rw [← Finset.sum_sdiff (Finset.subset_univ T)]
      linarith only [hRest, hTag]
    · by_cases hi : i ∈ T
      · calc
          _ ≤ (1 + 1/25) * m^(1/4 : ℝ) := tags i hi
          _ ≤ m^(1/4 : ℝ) * m^(1/4 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm.le _)
            exact (by norm_num : (1 + 1/25 : ℝ) ≤ 5).trans
              (hFive.trans (Real.rpow_le_rpow_of_exponent_le hm₁ (by norm_num)))
          _ = m^(1/2 : ℝ) := by rw [← Real.rpow_add hm]; norm_num
      · exact (rest i hi).1.trans hLeg

/-- A wave can use different late entry or tag indices at different configurations. -/
theorem entryTag_reserveWave_of_tail (c : Constants) {C M t b : ℝ} (hb : b ≤ 1/20)
    {w : ℕ → ℝ} (hw : subpower atTop r w 0) :
    ∃ first : ℕ, ∀ {x : Realized c} (v : x.H.E),
      Supported x v (fun _ k _ => ∃ j ≥ first, EntryOrTagSupport c C t b (r j) (w j) k) →
      ReserveWave x M t b v := by
  obtain ⟨first, ready⟩ := eventually_atTop.mp
    (eventually_entryTag_bounds c (C := C) (M := M) (t := t) hb hw)
  refine ⟨first, fun v hv => Or.inr ?_⟩
  intro n
  filter_upwards [hv n] with k hk s hs
  obtain ⟨j, hj, hSupport⟩ := hk s hs
  exact ⟨r j, (ready j hj).1, (ready j hj).2 k hSupport⟩

/-- In particular the entire wave may use a single late entry or tag index. -/
theorem eventually_entryTag_reserveWave (c : Constants) {C M t b : ℝ} (hb : b ≤ 1/20)
    {w : ℕ → ℝ} (hw : subpower atTop r w 0) :
    ∀ᶠ j in atTop, ∀ {x : Realized c} (v : x.H.E),
      Supported x v (fun _ k _ => EntryOrTagSupport c C t b (r j) (w j) k) →
      ReserveWave x M t b v := by
  obtain ⟨first, ready⟩ := entryTag_reserveWave_of_tail c (C := C) (M := M) (t := t) hb hw
  filter_upwards [eventually_ge_atTop first] with j hj x v hv
  apply ready v
  exact fun n => (hv n).mono fun _ hk s hs => ⟨j, hj, hk s hs⟩

end QG.Scalar.Integration.RegisteredPrincipalVacancies
