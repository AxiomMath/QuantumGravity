import QG.Scalar.BlackHoles.Barriers.Apertures.FluxLoss

/-! Finite differences at the two observation windows and the entropy budget
at exhaustion for the canonical reference pair. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH (alpha powerBound Barrier occupation sigmaRate boson)
open QG.Canonical.BH
open scoped Topology

namespace QG.Scalar.Barriers

variable {J : ℝ} (a : Pair J) (F : Barrier) (i : Bool)

theorem mass_before_source (h : alpha F < 1 / 12500) {y : ℝ}
    (hy : y ∈ Icc 0 (sourceEnd a i)) : muLaw a F i y ∈ Ioo (9 / 10) 1 := by
  obtain ⟨hl, hu⟩ := mass_band a F i h hy
  obtain ⟨h₁, h₂⟩ := mf_bounds a i
  exact ⟨by linarith, hu.trans_lt h₂⟩

private theorem cubic_difference {p q b d : ℝ}
    (hp : p ∈ Ioo (9 / 10) 1) (hq : q ∈ Ioo (9 / 10) 1) (hqp : q ≤ p)
    (hb : b ∈ Ioo 0 (1 / 12500)) (hd : 0 < d)
    (he : p ^ 3 - q ^ 3 = 3 * b * d) :
    |(p - q) / d - b / p ^ 2| ≤ d := by
  obtain ⟨hp₁, hp₂⟩ := hp
  obtain ⟨hq₁, hq₂⟩ := hq
  obtain ⟨hb₁, hb₂⟩ := hb
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := by linarith
  let D := p ^ 2 + p * q + q ^ 2
  have hD : 2 < D := by dsimp [D]; nlinarith
  have hD₀ : 0 < D := by linarith
  have he' : (p - q) * D = 3 * b * d := by dsimp [D]; linarith
  have hdiff : p - q ≤ d := by nlinarith
  have heq : (p - q) / d - b / p ^ 2 = b * (2 * p + q) * (p - q) / (D * p ^ 2) := by
    rw [show (p - q) / d = 3 * b / D by rw [div_eq_div_iff hd.ne' hD₀.ne']; exact he']
    field_simp
    dsimp [D]
    ring
  rw [heq, abs_of_nonneg (by have := sub_nonneg.mpr hqp; positivity),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 1 * d := mul_le_mul (by nlinarith) hdiff (sub_nonneg.mpr hqp) zero_le_one
    _ ≤ _ := by rw [mul_comm 1]; gcongr; nlinarith

theorem mass_window_difference (h : alpha F < 1 / 12500) {y d : ℝ}
    (hy : y ∈ QG.ScalarModel.BH.windows) (hd : d ∈ Ioc 0 1) :
    |(muLaw a F i y - muLaw a F i (y + d)) / d - alpha F / muLaw a F i y ^ 2| ≤ d := by
  have hy' : y ∈ Icc (20 : ℝ) 80 := by
    rcases hy with hy | hy <;> constructor <;> linarith [hy.1, hy.2]
  have h₁ : y ∈ Icc 0 (sourceEnd a i) := ⟨by linarith [hy'.1],
    by linarith [hy'.2, (sourceEnd_bounds a i).1]⟩
  have h₂ : y + d ∈ Icc 0 (sourceEnd a i) := ⟨add_nonneg h₁.1 hd.1.le,
    by linarith [hy'.2, hd.2, (sourceEnd_bounds a i).1]⟩
  have ht := sourceEnd_before_extinction a F i (by linarith)
  have ht₁ := h₁.2.trans_lt ht
  have ht₂ := h₂.2.trans_lt ht
  refine cubic_difference (mass_before_source a F i h h₁) (mass_before_source a F i h h₂)
    (mass_decreasing a F i ht₁ ht₂ (lt_add_of_pos_right _ hd.1)).le
    ⟨alpha_pos F, h⟩ hd.1 ?_
  rw [mass_cube a F i ht₁, mass_cube a F i ht₂]
  ring

def referenceMass (R t : ℝ) : ℝ := R * muLaw a F i (t / R ^ 3)

theorem referenceMass_window (h : powerBound F) {y R : ℝ}
    (hy : y ∈ QG.ScalarModel.BH.windows) (hR : 1 ≤ R) :
    |R * (referenceMass a F i R (y * R ^ 3) - referenceMass a F i R (y * R ^ 3 + R)) -
      alpha F / muLaw a F i y ^ 2| ≤ 1 / R ^ 2 := by
  have hr : 0 < R := by linarith
  have hd : 1 / R ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_iff₀ (by positivity)]
    nlinarith⟩
  have he := mass_window_difference a F i (by linarith [h.2.2]) hy hd
  unfold referenceMass
  rw [mul_div_cancel_right₀ _ (by positivity : R ^ 3 ≠ 0),
    show (y * R ^ 3 + R) / R ^ 3 = y + 1 / R ^ 2 by field_simp]
  convert he using 3
  field_simp

theorem referenceMass_deriv {R t : ℝ} (hR : 0 < R) (ht : t / R ^ 3 < extinction a F i) :
    HasDerivAt (referenceMass a F i R) (-(alpha F / referenceMass a F i R t ^ 2)) t := by
  have hd := (hasDerivAt_id' t).div_const (R ^ 3)
  have hm := mass_pos a F i ht
  unfold referenceMass
  convert ((mass_deriv a F i ht).comp t hd).const_mul R using 1
  · rfl
  field_simp

theorem oldEntropy_initial : oldEntropy a F i 0 = 0 := by
  have hs : 0 ≤ sourceEnd a i := by linarith [(sourceEnd_bounds a i).1]
  rw [oldEntropy, min_eq_left hs, mass_initial, sub_self, mul_zero]

theorem oldEntropy_at_exhaustion (h : powerBound F) (hσ : sigmaRate F ≤ 0.0036) :
    oldEntropy a F i (sourceEnd a i) < 0.8 ∧ 0.8 < 4 * Real.pi * atExhaustion a F i ^ 2 := by
  have hα : alpha F < 1 / 12500 := by linarith [h.2.2]
  have ht := sourceEnd_before_extinction a F i (by linarith)
  have hs := sourceEnd_bounds a i
  have h₀ : 0 ≤ sourceEnd a i := by linarith [hs.1]
  constructor
  · have hi := oldEntropy_integral a F i h₀ le_rfl ht
    rw [oldEntropy_initial, sub_zero] at hi
    rw [← hi]
    have sub : uIcc 0 (sourceEnd a i) ⊆ Iio (extinction a F i) := by
      rw [uIcc_of_le h₀]
      exact fun _ hy => hy.2.trans_lt ht
    have hc : ContinuousOn (fun y => sigmaRate F / muLaw a F i y) (uIcc 0 (sourceEnd a i)) :=
      continuousOn_const.div ((mass_smooth a F i 1).continuousOn.mono sub)
        fun _ hy => (mass_pos a F i (sub hy)).ne'
    calc
      _ ≤ ∫ _ : ℝ in 0..sourceEnd a i, (0.004 : ℝ) := by
        refine intervalIntegral.integral_mono_on h₀ hc.intervalIntegrable intervalIntegrable_const
          fun y hy => ?_
        have hb := (mass_before_source a F i hα hy).1
        change sigmaRate F / muLaw a F i y ≤ 0.004
        rw [div_le_iff₀ (by linarith : 0 < muLaw a F i y)]
        linarith
      _ < _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; linarith [hs.2]
  · have hb : 9 / 10 < atExhaustion a F i := (mass_before_source a F i hα ⟨h₀, le_rfl⟩).1
    have hsq : 0.81 < atExhaustion a F i ^ 2 := by nlinarith
    nlinarith [Real.pi_gt_three]

end QG.Scalar.Barriers
