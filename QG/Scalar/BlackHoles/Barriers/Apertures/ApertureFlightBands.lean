import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCovered
import QG.Canonical.BlackHoles.ReleasedColumn

/-! The release and travelling frequency intervals for the aperture,
including the incoming prompt band and a margin after optical dilation. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.Aperture
open QG.Canonical.ReleasedColumn (opticalPhaseGap)

namespace QG.Scalar.Barriers

/-- Half-width in the logarithmic frequency variable after exponentiation. -/
def apertureFlightWidth (l : Tag) : ℝ := 4*(growth (total l))^6

def apertureFlightBand (l : Tag) : Set ℝ :=
  Icc (apertureFlightWidth l)⁻¹ (apertureFlightWidth l)

def apertureFlightGap (l : Tag) : ℝ := 1/(4*apertureFlightWidth l)

private theorem growth_one_le {R : ℝ} (hR : 0 ≤ R) : 1 ≤ growth R := by
  have h₀ := Real.log_le_log (Real.exp_pos (Real.exp 1))
    (le_add_of_nonneg_right (a := Real.exp (Real.exp 1)) hR)
  rw [Real.log_exp] at h₀
  have h₁ := Real.log_le_log (Real.exp_pos 1) h₀
  rw [Real.log_exp] at h₁
  unfold growth
  linarith

private theorem apertureFlightWidth_four_le {l : Tag} (h : 0 ≤ total l) :
    4 ≤ apertureFlightWidth l := by
  unfold apertureFlightWidth
  have hg := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (growth_one_le h) 6
  simp only [one_pow] at hg
  linarith

theorem apertureFlightGap_pos {l : Tag} (h : 0 ≤ total l) : 0 < apertureFlightGap l := by
  unfold apertureFlightGap
  have hw := apertureFlightWidth_four_le h
  positivity

theorem aperture_prompt_mem_flightBand {l : Tag} (h : 0 ≤ total l) :
    promptBand l ⊆ apertureFlightBand l := by
  have hg := growth_one_le h
  have hW : growth (total l) ≤ apertureFlightWidth l := by
    unfold apertureFlightWidth
    have h := Real.rpow_le_rpow_of_exponent_le hg (by norm_num : (1:ℝ) ≤ 6)
    rw [Real.rpow_one] at h
    have h' := h.trans_eq (Real.rpow_natCast (growth (total l)) 6)
    exact h'.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 4 by norm_num) (pow_nonneg (zero_le_one.trans hg) 6))
  exact Icc_subset_Icc (inv_anti₀ (zero_lt_one.trans_le hg) hW) hW

theorem aperture_support_release_margin {l : Tag} (h : 0 ≤ total l) {k k' : ℝ}
    (hk : k ∈ supportWindow (total l)) (hk' : k' ∉ apertureFlightBand l) :
    apertureFlightGap l ≤ |k-k'| := by
  let W := apertureFlightWidth l
  have hW : 4 ≤ W := apertureFlightWidth_four_le h
  have hW₀ : 0 < W := by linarith
  have hkL : 2/W ≤ k := by
    refine le_trans ?_ hk.1
    unfold W apertureFlightWidth
    have hg := growth_pos h
    change 2/(4*(growth (total l))^6) ≤ (2*(growth (total l))^6)⁻¹
    field_simp
    norm_num
  have hkU : k ≤ W/2 := by
    refine hk.2.trans_eq ?_
    unfold W apertureFlightWidth
    ring
  have hd : apertureFlightGap l = 1/(4*W) := by rfl
  change k' ∉ Icc W⁻¹ W at hk'
  simp only [mem_Icc, not_and_or, not_le] at hk'
  rcases hk' with h | h
  · have hEq : 2/W = 2*(1/W) := by ring
    rw [hEq] at hkL
    rw [← one_div] at h
    have hi : 0 ≤ 1/W := by positivity
    rw [abs_of_nonneg (by linarith only [h, hkL, hi]), hd]
    have hle : 1/(4*W) ≤ 1/W :=
      one_div_le_one_div_of_le hW₀ (by linarith)
    linarith only [h, hkL, hle, hi]
  · rw [abs_of_nonpos (by linarith), hd]
    have hle : 1/(4*W) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith

/-- Once the dyadic scale is large, the prescribed travel interval has room
on each side of the entire release interval and all factor-two dilations. -/
theorem aperture_flight_chart_margin :
    ∃ n : ℕ, ∀ (s : Schedule) (l : Tag), n ≤ s.floor →
      QG.Canonical.BH.valid s l →
      ∀ k ∈ apertureFlightBand l, ∀ d ∈ Icc (1/2:ℝ) 2, ∀ k', ¬ chartBand l k' →
        apertureFlightGap l ≤ |k*d-k'| := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((hr.eventually_ge_atTop (256:ℝ)).and ((cover_growth_tendsto.comp hr).eventually_ge_atTop 64))
  refine ⟨n, fun s l hs hl k hk d hd k' hk' => ?_⟩
  let R := r l.1
  let W := apertureFlightWidth l
  let G := growth R
  have hR : 256 ≤ R := (hn l.1 (hs.trans hl.1)).1
  have hG : 64 ≤ G := (hn l.1 (hs.trans hl.1)).2
  have hR₀ : 0 < R := by linarith
  have ha : active R l.1 := ⟨by change R/4 ≤ R; linarith, by change R ≤ 4*R; linarith⟩
  have hMass := cover_label_mass_band hR₀ hl ha
  have hTotal := cover_total_band hR₀ ha hl.2.1
  have ht : 0 ≤ total l := (by positivity : 0 ≤ R/10).trans hTotal.1
  have hGc := cover_growth_band hR hG
    (show total l ∈ Icc (R/16) (16*R) from ⟨by linarith [hTotal.1], by linarith [hTotal.2]⟩)
  have hW : 4 ≤ W := apertureFlightWidth_four_le ht
  have hW₀ : 0 < W := by linarith
  have hG₀ : 0 < G := by linarith
  have hwide : 64*W ≤ G^16 := calc
    _ ≤ 64*(4*(2*G)^6) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (growth_pos ht).le hGc.2 _) (by norm_num)) (by norm_num)
    _ = 16384*G^6 := by ring
    _ ≤ G^10*G^6 := mul_le_mul_of_nonneg_right
      ((by norm_num : (16384:ℝ) ≤ 64^10).trans
        (pow_le_pow_left₀ (by norm_num) hG _)) (by positivity)
    _ = _ := by ring
  have hm : 0 < M l := (by positivity : 0 < R/16).trans_le hMass.1
  have hscL : 1/16 ≤ M l/R := (le_div_iff₀ hR₀).mpr (by
    convert hMass.1 using 1
    ring)
  have hscU : M l/R ≤ 16 := (div_le_iff₀ hR₀).mpr hMass.2
  have hL : M l/R*(G^16)⁻¹ ≤ 1/(4*W) := calc
    _ ≤ 16*(G^16)⁻¹ := mul_le_mul_of_nonneg_right hscU (by positivity)
    _ ≤ 16*(64*W)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hwide) (by norm_num)
    _ = _ := by
      field_simp [hW₀.ne']
      norm_num
  have hU : 4*W ≤ M l/R*G^16 := calc
    _ = (1/16)*(64*W) := by ring
    _ ≤ (M l/R)*G^16 := mul_le_mul hscL hwide (mul_nonneg (by norm_num) hW₀.le) (by positivity)
  have hk₀ : 0 < k := (inv_pos.mpr hW₀).trans_le hk.1
  have hkdL : 1/(2*W) ≤ k*d := calc
    _ = W⁻¹*(1/2) := by rw [one_div, mul_inv]; ring
    _ ≤ _ := mul_le_mul hk.1 hd.1 (by norm_num) hk₀.le
  have hkdU : k*d ≤ 2*W := by
    have h := mul_le_mul hk.2 hd.2 (by linarith [hd.1] : 0 ≤ d) hW₀.le
    linarith
  have houtside : k' < M l/R*(G^16)⁻¹ ∨ M l/R*G^16 < k' := by
    unfold chartBand at hk'
    rw [cover_plateau_eq_inverse] at hk'
    simp only [mem_Icc, not_and_or, not_le] at hk'
    rcases hk' with h | h
    · left
      change R*(k'/M l) < (G^16)⁻¹ at h
      have h₁ := (div_lt_iff₀ hm).1 (show (R*k')/M l < (G^16)⁻¹ by
        simpa only [mul_div_assoc] using h)
      have h₂ : k'*R < (M l)*(G^16)⁻¹ := by convert h₁ using 1 <;> ring
      rw [div_mul_eq_mul_div]
      exact (lt_div_iff₀ hR₀).2 h₂
    · right
      change G^16 < R*(k'/M l) at h
      have h₁ := (lt_div_iff₀ hm).1 (show G^16 < (R*k')/M l by
        simpa only [mul_div_assoc] using h)
      have h₂ : M l*G^16 < k'*R := by convert h₁ using 1 <;> ring
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ hR₀).2 h₂
  change 1/(4*W) ≤ |k*d-k'|
  rcases houtside with h | h
  · have hd : 1/(2*W) = 2*(1/(4*W)) := by
      field_simp [hW₀.ne']
      norm_num
    rw [hd] at hkdL
    have hgap : 0 < 1/(4*W) := by positivity
    rw [abs_of_nonneg (by linarith only [h, hL, hkdL, hgap])]
    linarith only [h, hL, hkdL]
  · have hgap : 1/(4*W) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [abs_of_nonpos (by linarith only [h, hU, hkdU, hW])]
    linarith only [h, hU, hkdU, hgap, hW]

theorem aperture_flightChart_measurable (l : Tag) :
    MeasurableSet {k : ℝ | chartBand l k} := by
  change MeasurableSet ((fun k : ℝ => r l.1*(k/M l)) ⁻¹' plateau (r l.1) 16)
  exact measurableSet_Icc.preimage (by fun_prop)

theorem aperture_flightChart_positive {l : Tag} (hM : 0 < M l) :
    {k : ℝ | chartBand l k} ⊆ Ioi 0 := by
  intro k hk
  change chartBand l k at hk
  unfold chartBand at hk
  rw [cover_plateau_eq_inverse] at hk
  have hr : 0 < r l.1 := by unfold r; positivity
  have hp : 0 < r l.1*(k/M l) :=
    (inv_pos.mpr (pow_pos (growth_pos hr.le) 16)).trans_le hk.1
  exact (div_pos_iff_of_pos_right hM).mp (pos_of_mul_pos_right hp hr.le)

theorem aperture_release_margin {F : Barrier} {E : Family F} {s : Schedule}
    (hE : E.Margins s) {l : Tag} (hl : QG.Canonical.BH.valid s l) {i : Multiplet}
    {k k' : ℝ} (hk : k ∈ tsupport (amplitudeOpen (E.design (total l)) i) ∩ Ioi 0)
    (hk' : k' ∉ apertureFlightBand l) :
    apertureFlightGap l ≤ |k-k'| := by
  have hr : 0 < r l.1 := by unfold r; positivity
  have htotal : 0 ≤ total l :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.45) hr.le).trans hl.2.1.1
  have hsupport := (hE l.1 hl.1 _ hl.2.1).2.2.2.1
  exact aperture_support_release_margin htotal
    (hsupport ⟨tsupport_mul_subset_left hk.1, hk.2⟩) hk'

end QG.Scalar.Barriers
