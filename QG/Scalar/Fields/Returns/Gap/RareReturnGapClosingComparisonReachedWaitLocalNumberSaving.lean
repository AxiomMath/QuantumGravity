import QG.Scalar.Fields.Operators.MarkedNumberSaving

/-! Centered occupation controls the pre-placement lower clock weight. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private markedEnergyOccupation_cut_support marked_number_scalar
  from QG.Scalar.Fields.Operators.MarkedNumberSaving

variable {H : Hilbert}

private def reachedCenteredOccupation (M : ℝ) (p : ℕ) (q : ℝ × ℝ) : ℂ :=
  (((1+(q.2-M)^2/(1+M))^p : ℝ) : ℂ)

private def reachedLowerClockWeight (L α : ℝ) (m j : ℕ) (q : ℝ × ℝ) : ℂ :=
  ((q.1^α * (1+L*q.1+q.2)^m/(1+q.2)^j : ℝ) : ℂ)

private theorem lower_clock_scalar {L α B e n M : ℝ}
    (hL : 0 < L) (hα : 0 ≤ α) (hα₃ : α ≤ 3)
    (hB : 0 ≤ B) (he : 0 ≤ e) (hn : 0 ≤ n) (hM : 0 ≤ M) (hBand : e ≤ B*n)
    (m p j : ℕ) (hj : m+3+p ≤ j) :
    (1+M)^p * (e^α * (1+L*e+n)^m/(1+n)^j) ≤
      ((1+L*B)^(m+3) * 4^p * L^(-α)) * (1+(n-M)^2/(1+M))^p := by
  let u := 1+L*e+n
  let K := 1+L*B
  have hu : 1 ≤ u := by dsimp [u]; linarith [mul_nonneg hL.le he]
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBase : u ≤ K*(1+n) := by
    have h := mul_le_mul_of_nonneg_left hBand hL.le
    dsimp only [u, K]
    nlinarith only [h, mul_nonneg hL.le hB]
  have hE : e^α ≤ L^(-α)*u^3 := by
    have hLe : L*e ≤ u := by dsimp [u]; linarith
    have hStep : (L*e)^α ≤ u^3 :=
      (Real.rpow_le_rpow (mul_nonneg hL.le he) hLe hα).trans (by
        rw [← Real.rpow_natCast u 3]
        exact Real.rpow_le_rpow_of_exponent_le hu (by exact_mod_cast hα₃))
    rw [Real.mul_rpow hL.le he] at hStep
    rw [Real.rpow_neg hL.le, inv_mul_eq_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr (by rwa [mul_comm])
  have hOld := marked_number_scalar hn hn hM (by rw [one_mul])
    (m+3) p j hj
  have hOld' : (1+M)^p * ((1+n)^(m+3)/(1+n)^j) ≤
      4^p * (1+(n-M)^2/(1+M))^p := by
    simpa only [max_self, one_pow, mul_one, one_mul, show max (4 : ℝ) 2 = 4 by norm_num]
      using hOld
  calc
    _ ≤ (1+M)^p * ((L^(-α)*u^3)*u^m/(1+n)^j) := by
      gcongr
    _ = L^(-α) * ((1+M)^p * (u^(m+3)/(1+n)^j)) := by
      rw [pow_add, mul_comm (u^m) (u^3)]
      ring
    _ ≤ L^(-α) * ((1+M)^p * ((K*(1+n))^(m+3)/(1+n)^j)) := by
      gcongr
    _ = (K^(m+3) * L^(-α)) * ((1+M)^p * ((1+n)^(m+3)/(1+n)^j)) := by
      rw [mul_pow]
      ring
    _ ≤ (K^(m+3) * L^(-α)) * (4^p * (1+(n-M)^2/(1+M))^p) := by
      gcongr
    _ = _ := by ring

/-- The lower comparison's input weight costs the full laboratory power
(L^{-\alpha}) and gains ((1+M)^{-p}) from the normalized centered number
graph. The weights act on the same untruncated vector before placement.
Here (B) bounds the physical energy of one leg. The estimate applies to
arbitrary total occupation in the original symmetric Lebesgue sectors. -/
theorem rareReturn_closing_local_lower_number_saving (S : Sectors H)
    {h L α B M : ℝ} (hh : 0 ≤ h) (hL : 0 < L) (hα : 0 ≤ α) (hα₃ : α ≤ 3)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (m p j : ℕ) (hj : m+3+p ≤ j) {v z : H.E}
    (hSupport : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < h*‖k i‖) → S.wave n v k = 0)
    (hz : Graph (((markedEnergyOccupation h).spectral S).mult (reachedCenteredOccupation M p)) v z) :
    ∃ u, Graph (((markedEnergyOccupation h).spectral S).mult (reachedLowerClockWeight L α m j)) v u ∧
      (1+M)^p * ‖u‖ ≤ ((1+L*B)^(m+3) * 4^p * L^(-α)) * ‖z‖ := by
  let E := (markedEnergyOccupation h).spectral S
  let C := (1+L*B)^(m+3) * 4^p * L^(-α)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm : 0 < (1+M)^p := by positivity
  have hf : Measurable (reachedLowerClockWeight L α m j) := by
    unfold reachedLowerClockWeight
    fun_prop
  have hg : Measurable (reachedCenteredOccupation M p) := by
    unfold reachedCenteredOccupation
    fun_prop
  have hdom : ∀ᵐ q ∂E.law v,
      ‖reachedLowerClockWeight L α m j q‖ ≤ C/(1+M)^p * ‖reachedCenteredOccupation M p q‖ := by
    filter_upwards [markedEnergyOccupation_cut_support S hh hSupport] with q hq
    obtain ⟨he, hn, hBn⟩ := hq
    simp only [reachedLowerClockWeight, reachedCenteredOccupation, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ q.1^α * (1+L*q.1+q.2)^m/(1+q.2)^j by positivity),
      Real.norm_of_nonneg (show 0 ≤ (1+(q.2-M)^2/(1+M))^p by positivity)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm _ ((1+M)^p)]
    exact lower_clock_scalar hL hα hα₃ hB he hn hM hBn m p j hj
  obtain ⟨u, hu, huN⟩ := graphOfDomination hf hg hz (div_nonneg hC hm.le) hdom
  refine ⟨u, hu, (mul_le_mul_of_nonneg_left huN hm.le).trans_eq ?_⟩
  change (1+M)^p * (C/(1+M)^p * ‖z‖) = C * ‖z‖
  field_simp

end QG.Scalar.Fields
