import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBand

/-! Scale restrictions and frequency enclosure when the main band meets the kick. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

variable {c : Constants} {x : Realized c}

private theorem impulse_log_eventually_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℝ in atTop, 1 + Real.log d ≤ d^ε := by
  have hp : 0 < ε/2 := half_pos hε
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hp).eventually_ge_atTop (1 + 1/(ε/2))] with d hd hD
  have hd₀ := zero_lt_one.trans_le hd
  have hOne := Real.one_le_rpow hd hp.le
  have hLog := Real.log_le_rpow_div hd₀.le hp
  calc
    1 + Real.log d ≤ d^(ε/2) + d^(ε/2)/(ε/2) := add_le_add hOne hLog
    _ = (1 + 1/(ε/2))*d^(ε/2) := by rw [div_eq_mul_inv]; ring
    _ ≤ d^(ε/2)*d^(ε/2) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = d^ε := by rw [← Real.rpow_add hd₀]; congr 1; ring

/-- A logarithmic impulse band meeting the central band forces `L ≤ d ≤ L^8`.
The union stays within the central power bounds enlarged by any positive loss. -/
theorem impulse_logBand_meeting {a b C α β η : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hα : α < 1/2) (hβ : 1/8 < β) (hη : 0 < η) :
    ∀ᶠ d : ℝ in atTop, ∀ {L : ℝ}, 1 ≤ L →
      let I := Icc (d^(-α)/C) (C*d^(-β))
      let J := Icc (a/(L*(1 + Real.log L))) (b*(1 + Real.log L)/L)
      (I ∩ J).Nonempty → L ≤ d ∧ d ≤ L^8 ∧
        I ∪ J ⊆ Icc (d^(-α-η)) (d^(-β+η)) := by
  let ε := min ((β - 1/8)/2) (η/4)
  have hε : 0 < ε := lt_min (half_pos (sub_pos.mpr hβ)) (by positivity)
  have hεβ : 0 < β - (1/8 + ε) := by
    have := min_le_left ((β - 1/8)/2) (η/4)
    dsimp only [ε]
    linarith
  have hεη : ε + ε ≤ η/2 := by
    have := min_le_right ((β - 1/8)/2) (η/4)
    dsimp only [ε]
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), impulse_log_eventually_le_rpow hε,
    (tendsto_rpow_atTop (sub_pos.mpr hα)).eventually_gt_atTop (3*b*C),
    (tendsto_rpow_atTop hεβ).eventually_ge_atTop (C/a),
    (tendsto_rpow_atTop (half_pos hη)).eventually_ge_atTop (max C (C*b/a))]
    with d hd hLogD hMaxL hMinL hLoss
  intro L hL I J hMeet
  obtain ⟨z, hzI, hzJ⟩ := hMeet
  have hd₀ := zero_lt_one.trans_le hd
  have hL₀ := zero_lt_one.trans_le hL
  let ℓ := 1 + Real.log L
  have hℓ : 1 ≤ ℓ := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hLlog : ℓ ≤ 3 * L^(1/2 : ℝ) := by
    have h₁ := Real.one_le_rpow hL (by norm_num : 0 ≤ (1/2 : ℝ))
    have h₂ := Real.log_le_rpow_div hL₀.le (by norm_num : 0 < (1/2 : ℝ))
    dsimp only [ℓ]
    linarith
  have hTop : L ≤ d := by
    have hCross : d^(-α)/C ≤ b*ℓ/L := hzI.1.trans hzJ.2
    have hCross' : L ≤ b*C*d^α*ℓ := by
      rw [Real.rpow_neg hd₀.le, ← one_div, div_div] at hCross
      have hCross'' := (div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hd₀ α) hC) hL₀).mp hCross
      calc
        L ≤ (b*ℓ)*(d^α*C) := by simpa only [one_mul] using hCross''
        _ = b*C*d^α*ℓ := by ring
    have hSq : L^(1/2 : ℝ) * L^(1/2 : ℝ) = L := by
      rw [← Real.rpow_add hL₀, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
    have hPow : L^(1/2 : ℝ) ≤ 3*b*C*d^α := by
      apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hL₀ _)).mp
      calc
        L^(1/2 : ℝ)*L^(1/2 : ℝ) = L := hSq
        _ ≤ b*C*d^α*ℓ := hCross'
        _ ≤ b*C*d^α*(3*L^(1/2 : ℝ)) := mul_le_mul_of_nonneg_left hLlog (by positivity)
        _ = _ := by ring
    by_contra! h
    have hdPow : d^(1/2 : ℝ) ≤ 3*b*C*d^α :=
      (Real.rpow_le_rpow hd₀.le h.le (by norm_num)).trans hPow
    have hCancel := (div_le_iff₀ (Real.rpow_pos_of_pos hd₀ α)).2 hdPow
    rw [← Real.rpow_sub hd₀] at hCancel
    exact (not_le_of_gt hMaxL) hCancel
  have hℓd : ℓ ≤ d^ε :=
    (add_le_add_right (Real.log_le_log hL₀ hTop) 1).trans hLogD
  have hBottom : d ≤ L^8 := by
    have hCross : a/(L*ℓ) ≤ C*d^(-β) := hzJ.1.trans hzI.2
    have hCross' : d^β ≤ (C/a)*L*ℓ := by
      rw [Real.rpow_neg hd₀.le, ← div_eq_mul_inv] at hCross
      have hCross'' := (div_le_div_iff₀ (mul_pos hL₀ hℓ₀) (Real.rpow_pos_of_pos hd₀ _)).mp hCross
      apply (mul_le_mul_iff_right₀ ha).mp
      calc
        a*d^β ≤ C*(L*ℓ) := hCross''
        _ = a*((C/a)*L*ℓ) := by field_simp
    have hCost : (C/a)*L*ℓ ≤ (C/a)*L*d^ε := mul_le_mul_of_nonneg_left hℓd (by positivity)
    have hPower : (C/a)*d^(1/8 : ℝ)*d^ε ≤ d^β := by
      calc
        (C/a)*d^(1/8 : ℝ)*d^ε ≤ d^(β-(1/8+ε))*d^(1/8 : ℝ)*d^ε := by gcongr
        _ = d^β := by rw [← Real.rpow_add hd₀, ← Real.rpow_add hd₀]; congr 1; ring
    have hRoot : d^(1/8 : ℝ) ≤ L := by
      have h := hPower.trans (hCross'.trans hCost)
      exact (mul_le_mul_iff_right₀ (div_pos hC ha)).mp
        ((mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hd₀ ε)).mp h)
    have hRaised := pow_le_pow_left₀ (Real.rpow_nonneg hd₀.le _) hRoot 8
    convert hRaised using 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd₀.le]
    norm_num
  have hℓsq : ℓ*ℓ ≤ d^(η/2) := by
    calc
      ℓ*ℓ ≤ d^ε*d^ε := mul_le_mul hℓd hℓd hℓ₀.le (by positivity)
      _ = d^(ε+ε) := (Real.rpow_add hd₀ _ _).symm
      _ ≤ d^(η/2) := Real.rpow_le_rpow_of_exponent_le hd hεη
  have hF : C*b/a*(ℓ*ℓ) ≤ d^η := by
    calc
      _ ≤ d^(η/2)*d^(η/2) := mul_le_mul ((le_max_right C _).trans hLoss) hℓsq (by positivity) (by positivity)
      _ = d^η := by rw [← Real.rpow_add hd₀]; congr 1; ring
  have hCη : C ≤ d^η :=
    ((le_max_left C _).trans hLoss).trans (Real.rpow_le_rpow_of_exponent_le hd (by linarith))
  have hIlo : d^(-α-η)*C ≤ d^(-α) := by
    calc
      _ ≤ d^(-α-η)*d^η := mul_le_mul_of_nonneg_left hCη (by positivity)
      _ = d^(-α) := by rw [← Real.rpow_add hd₀]; congr 1; ring
  have hIhi : C*d^(-β) ≤ d^(-β+η) := by
    calc
      _ ≤ d^η*d^(-β) := mul_le_mul_of_nonneg_right hCη (by positivity)
      _ = d^(-β+η) := by rw [← Real.rpow_add hd₀]; congr 1; ring
  have hJlo : d^(-α-η) ≤ a/(L*ℓ) := by
    have hRatio : C*b/a*(ℓ*ℓ)*(a/(L*ℓ)) = C*(b*ℓ/L) := by field_simp
    have hz := mul_le_mul_of_nonneg_left (hzI.1.trans hzJ.2) hC.le
    rw [show C*(d^(-α)/C) = d^(-α) by field_simp, ← hRatio] at hz
    have hz' := hz.trans (mul_le_mul_of_nonneg_right hF (by positivity))
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hd₀ η)).mp
    rwa [← Real.rpow_add hd₀, show η+(-α-η) = -α by ring]
  have hJhi : b*ℓ/L ≤ d^(-β+η) := by
    have hRatio : (b/a*(ℓ*ℓ))*(a/(L*ℓ)) = b*ℓ/L := by field_simp
    calc
      b*ℓ/L = (b/a*(ℓ*ℓ))*(a/(L*ℓ)) := hRatio.symm
      _ ≤ (b/a*(ℓ*ℓ))*(C*d^(-β)) := mul_le_mul_of_nonneg_left (hzJ.1.trans hzI.2) (by positivity)
      _ = (C*b/a*(ℓ*ℓ))*d^(-β) := by ring
      _ ≤ d^η*d^(-β) := mul_le_mul_of_nonneg_right hF (by positivity)
      _ = d^(-β+η) := by rw [← Real.rpow_add hd₀]; congr 1; ring
  refine ⟨hTop, hBottom, ?_⟩
  rintro y (hy | hy)
  · exact ⟨((le_div_iff₀ hC).2 hIlo).trans hy.1, hy.2.trans hIhi⟩
  · exact ⟨hJlo.trans hy.1, hy.2.trans hJhi⟩

/-- An actual meeting with the impulse annulus allows a measurable enlargement
of the main band, with the required polynomial comparison of scales. -/
theorem impulseAnnulus_meeting_enclosure (c : Constants) {r R C α β η : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hC : 0 < C) (hα : α < 1/2) (hβ : 1/8 < β) (hη : 0 < η) :
    ∀ᶠ d : ℝ in atTop, ∀ {L : ℝ}, 1 ≤ L → ∀ {I : Set ℝ}, MeasurableSet I →
      I ⊆ Icc (d^(-α)/C) (C*d^(-β)) →
      (∃ k ∈ impulseAnnulus r R L, frequency c k ∈ I) →
      L ≤ d ∧ d ≤ L^8 ∧ ∃ J : Set ℝ, MeasurableSet J ∧ I ⊆ J ∧
        (∀ k ∈ impulseAnnulus r R L, frequency c k ∈ J) ∧
        J ⊆ Icc (d^(-α-η)) (d^(-β+η)) := by
  obtain ⟨a, ha, b, hb, hAnnulus⟩ := impulseAnnulus_log_enlargement hr hR
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  filter_upwards [impulse_logBand_meeting (mul_pos hLength ha) (mul_pos hLength hb) hC hα hβ hη]
    with d hd
  intro L hL I hI hMain hMeet
  let J₀ := Icc ((c.length*a)/(L*(1+Real.log L))) ((c.length*b)*(1+Real.log L)/L)
  have hCover (k : Space3) (hk : k ∈ impulseAnnulus r R L) : frequency c k ∈ J₀ := by
    have h := hAnnulus L hL hk
    change a/(L*(1+Real.log L)) ≤ ‖k‖ ∧ ‖k‖ ≤ b*(1+Real.log L)/L at h
    change ((c.length*a)/(L*(1+Real.log L))) ≤ c.length*‖k‖ ∧
      c.length*‖k‖ ≤ ((c.length*b)*(1+Real.log L))/L
    simpa only [mul_div_assoc, mul_assoc] using
      And.intro (mul_le_mul_of_nonneg_left h.1 hLength.le) (mul_le_mul_of_nonneg_left h.2 hLength.le)
  obtain ⟨k, hk, hkI⟩ := hMeet
  obtain ⟨hLd, hdL, hUnion⟩ := hd hL ⟨frequency c k, hMain hkI, hCover k hk⟩
  refine ⟨hLd, hdL, I ∪ J₀, hI.union measurableSet_Icc, subset_union_left, ?_, ?_⟩
  · exact fun k hk => Or.inr (hCover k hk)
  · exact (union_subset_union hMain (Subset.rfl : J₀ ⊆ J₀)).trans hUnion

end QG.Scalar.Dynamics.Radiation
