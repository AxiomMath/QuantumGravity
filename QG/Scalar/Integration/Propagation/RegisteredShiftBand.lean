import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

/-! The response central-band bounds for shells with the physical body filling. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredShift

open Set ScalarModel ScalarModel.BH
open Fields (responseBandSums)
open private centralBand filling from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

open scoped Classical

set_option autoImplicit false

private theorem bandSums_bounds {c : Constants} {n : ℕ} (k : Shell n) {I J : Set ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hIJ : I ⊆ J)
    (hI : ∀ e ∈ I, e ≤ a) (hJ : ∀ e ∈ J, e ≤ b) :
    (responseBandSums c J k).1 ≤ Body.energy c k - Body.bandSum c k I ∧
    (responseBandSums c J k).2 ≤
      a * Body.energy c k + b * (Body.energy c k - Body.bandSum c k I) := by
  let f (i : Fin n) := frequency c (k i)
  let outside (i : Fin n) := if f i ∈ I then 0 else f i
  have hf (i : Fin n) : 0 ≤ f i := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have houtside (i : Fin n) : 0 ≤ outside i := by
    dsimp [outside]
    split
    · exact le_rfl
    · exact hf i
  have hsum : ∑ i, outside i = Body.energy c k - Body.bandSum c k I := by
    unfold Body.energy Body.bandSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change outside i = f i - (if f i ∈ I then f i else 0)
    by_cases hi : f i ∈ I <;> simp [outside, hi]
  rw [← hsum]
  constructor
  · change (∑ i, if f i ∈ J then 0 else f i) ≤ ∑ i, outside i
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : f i ∈ J
    · rw [ite_eq_left hi]
      exact houtside i
    · rw [ite_eq_right hi, show outside i = f i from ite_eq_right (fun hiI => hi (hIJ hiI))]
  · change (∑ i, if f i ∈ J then f i ^ 2 else 0) ≤ a * (∑ i, f i) + b * (∑ i, outside i)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hiJ : f i ∈ J
    · by_cases hiI : f i ∈ I
      · rw [ite_eq_left hiJ, show outside i = 0 from ite_eq_left hiI, mul_zero, add_zero, pow_two]
        exact mul_le_mul_of_nonneg_right (hI _ hiI) (hf i)
      · rw [ite_eq_left hiJ, show outside i = f i from ite_eq_right hiI, pow_two]
        exact (mul_le_mul_of_nonneg_right (hJ _ hiJ) (hf i)).trans
          (le_add_of_nonneg_left (mul_nonneg ha (hf i)))
    · rw [ite_eq_right hiJ]
      exact add_nonneg (mul_nonneg ha (hf i)) (mul_nonneg hb (houtside i))

/-- A shell whose filling scale is comparable to the response dyad meets both
central-band bounds above thresholds depending only on the three comparisons.
The 7/6 remainder covers the body rows and the high polygon residual with
its entire carrier inserted. -/
theorem body_band {l u H : ℝ} (hl : 0 < l) (hu : 0 < u) (hH : 0 < H) :
    ∃ C₀ ≥ (1 : ℝ), ∃ d₀ ≥ (1 : ℝ), ∀ C ≥ C₀, ∀ d ≥ d₀,
      ∀ {c : Constants} {n : ℕ} (k : Shell n) {A : ℝ}, 1 ≤ A →
        l * d ≤ A ^ (5 / 3 : ℝ) → A ^ (5 / 3 : ℝ) ≤ u * d →
        Body.energy c k ≤ H * d →
        Body.energy c k - Body.bandSum c k (Body.filling A) ≤ 20 * A ^ (7 / 6 : ℝ) →
        filling C d (responseBandSums c (centralBand C d) k) := by
  let a := l ^ (-3 / 20 : ℝ)
  let b := u ^ (-6 / 25 : ℝ)
  let M := 20 * u ^ (7 / 10 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hl _
  have hb : 0 < b := Real.rpow_pos_of_pos hu _
  have hM : 0 < M := mul_pos (by norm_num) (Real.rpow_pos_of_pos hu _)
  let C₀ := max 1 (max b⁻¹ (max a (max M (2 * H * a))))
  let d₀ := max 1 ((2 * M) ^ (200 / 59 : ℝ))
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  have hd₀ : 1 ≤ d₀ := le_max_left _ _
  refine ⟨C₀, hC₀, d₀, hd₀, ?_⟩
  intro C hC d hd c n k A hA hAl hAu henergy hrest
  have hC1 := hC₀.trans hC
  have hCp := zero_lt_one.trans_le hC1
  have hd1 := hd₀.trans hd
  have hdp := zero_lt_one.trans_le hd1
  have hAp : 0 ≤ A := zero_le_one.trans hA
  have hCb : b⁻¹ ≤ C := (le_max_left _ _).trans ((le_max_right 1 _).trans hC)
  have hCa : a ≤ C := (le_max_left _ _).trans ((le_max_right b⁻¹ _).trans ((le_max_right 1 _).trans hC))
  have hCM : M ≤ C := (le_max_left _ _).trans
    ((le_max_right a _).trans ((le_max_right b⁻¹ _).trans ((le_max_right 1 _).trans hC)))
  have hCH : 2 * H * a ≤ C := (le_max_right M _).trans
    ((le_max_right a _).trans ((le_max_right b⁻¹ _).trans ((le_max_right 1 _).trans hC)))
  have hlarge : 2 * M ≤ d ^ (59 / 200 : ℝ) := by
    calc
      _ = ((2 * M) ^ (200 / 59 : ℝ)) ^ (59 / 200 : ℝ) := by
        rw [← Real.rpow_mul (by positivity), show (200 / 59 : ℝ) * (59 / 200) = 1 by norm_num,
          Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) ((le_max_right 1 _).trans hd) (by norm_num)
  have hlower : b * d ^ (-6 / 25 : ℝ) ≤ A ^ (-2 / 5 : ℝ) := by
    calc
      _ = (u * d) ^ (-6 / 25 : ℝ) := (Real.mul_rpow hu.le hdp.le).symm
      _ ≤ (A ^ (5 / 3 : ℝ)) ^ (-6 / 25 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _) hAu (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hAp]; norm_num
  have hupper : A ^ (-1 / 4 : ℝ) ≤ a * d ^ (-3 / 20 : ℝ) := by
    calc
      _ = (A ^ (5 / 3 : ℝ)) ^ (-3 / 20 : ℝ) := by rw [← Real.rpow_mul hAp]; norm_num
      _ ≤ (l * d) ^ (-3 / 20 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hl hdp) hAl (by norm_num)
      _ = _ := Real.mul_rpow hl.le hdp.le
  have hrest' : Body.energy c k - Body.bandSum c k (Body.filling A) ≤ M * d ^ (7 / 10 : ℝ) := by
    have hpower : A ^ (7 / 6 : ℝ) ≤ u ^ (7 / 10 : ℝ) * d ^ (7 / 10 : ℝ) := by
      calc
        _ = (A ^ (5 / 3 : ℝ)) ^ (7 / 10 : ℝ) := by rw [← Real.rpow_mul hAp]; norm_num
        _ ≤ (u * d) ^ (7 / 10 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hAp _) hAu (by norm_num)
        _ = _ := Real.mul_rpow hu.le hdp.le
    simpa only [M, mul_assoc] using
      hrest.trans (mul_le_mul_of_nonneg_left hpower (show (0 : ℝ) ≤ 20 by norm_num))
  have hsub : Body.filling A ⊆ centralBand C d := by
    intro e he
    constructor
    · have h1 : 1 ≤ b * C := calc
        _ = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hCb hb.le
      have hpow : d ^ (-49 / 200 : ℝ) ≤ d ^ (-6 / 25 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      have hedge : d ^ (-49 / 200 : ℝ) / C ≤ b * d ^ (-6 / 25 : ℝ) := by
        apply (div_le_iff₀ hCp).mpr
        rw [mul_right_comm]
        exact hpow.trans (le_mul_of_one_le_left (by positivity) h1)
      exact hedge.trans (hlower.trans he.1)
    · have hpow : d ^ (-3 / 20 : ℝ) ≤ d ^ (-29 / 200 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      exact he.2.trans (hupper.trans (mul_le_mul hCa hpow (by positivity) hCp.le))
  obtain ⟨hoff, hsq⟩ := bandSums_bounds k (a := A ^ (-1 / 4 : ℝ))
    (b := C * d ^ (-29 / 200 : ℝ)) (by positivity) (by positivity) hsub
    (fun _ he => he.2) (fun _ he => he.2)
  refine ⟨hoff.trans (hrest'.trans ?_), hsq.trans ?_⟩
  · exact mul_le_mul hCM (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) (by positivity) hCp.le
  have hbodySq : A ^ (-1 / 4 : ℝ) * Body.energy c k ≤ (C / 2) * d ^ (17 / 20 : ℝ) := by
    calc
      _ ≤ A ^ (-1 / 4 : ℝ) * (H * d) := mul_le_mul_of_nonneg_left henergy (by positivity)
      _ ≤ (a * d ^ (-3 / 20 : ℝ)) * (H * d) :=
        mul_le_mul_of_nonneg_right hupper (mul_nonneg hH.le hdp.le)
      _ = (H * a) * (d ^ (-3 / 20 : ℝ) * d ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = (H * a) * d ^ (17 / 20 : ℝ) := by rw [← Real.rpow_add hdp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hCH]) (by positivity)
  have hrestPow : d ^ (-29 / 200 : ℝ) * (M * d ^ (7 / 10 : ℝ)) ≤ d ^ (17 / 20 : ℝ) / 2 := by
    calc
      _ = M * d ^ (111 / 200 : ℝ) := by rw [mul_left_comm, ← Real.rpow_add hdp]; norm_num
      _ ≤ (d ^ (59 / 200 : ℝ) / 2) * d ^ (111 / 200 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlarge]) (by positivity)
      _ = _ := by rw [div_mul_eq_mul_div, ← Real.rpow_add hdp]; norm_num
  have hrestSq : (C * d ^ (-29 / 200 : ℝ)) * (Body.energy c k - Body.bandSum c k (Body.filling A)) ≤
      (C / 2) * d ^ (17 / 20 : ℝ) := by
    calc
      _ ≤ (C * d ^ (-29 / 200 : ℝ)) * (M * d ^ (7 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrest' (by positivity)
      _ ≤ C * (d ^ (17 / 20 : ℝ) / 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hrestPow hCp.le
      _ = _ := by ring
  linarith only [hbodySq, hrestSq]

end QG.Scalar.Integration.RegisteredShift
