import QG.Scalar.Scattering.Shifts.HardShiftWindow
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable

/-! The timelike margins and the unique softest leg on the exact
lower-clock shift window. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private theorem future_of_cone {P : Four} (hP : P ∈ futureCone) : future P :=
  ⟨(norm_nonneg _).trans_lt hP, invariantMass_pos_of_future _ hP⟩

private theorem rest_mem_cone {P Q : Four} (hP : P ∈ futureCone) (hQ : Q ∈ futureCone) :
    rest P Q ∈ futureCone := by
  have hPr : (P.1, -P.2) ∈ futureCone := by
    change ‖-P.2‖ < P.1
    simpa only [norm_neg, futureCone, mem_ofPred_eq] using hP
  exact lorentz_mem_futureCone (pairBoost (P.1, -P.2) hPr) hQ

private theorem rest_null_spatial_ne_zero {P : Four} (hP : P ∈ futureCone)
    {v : Space3} (hv : v ≠ 0) : (rest P (nullVec v)).2 ≠ 0 := by
  intro hz
  have hPr : ‖-P.2‖ < P.1 := by simpa only [norm_neg, futureCone, mem_ofPred_eq] using hP
  have htime := boostTo_null_energy (P.1, -P.2) hPr v
  change (rest P (nullVec v)).1 = ‖(rest P (nullVec v)).2‖ at htime
  rw [hz, norm_zero] at htime
  have hp : ‖P.2‖ < P.1 := hP
  have h := (pairBoost P hp).L.symm.injective
    (show (pairBoost P hp).L.symm (nullVec v) = (pairBoost P hp).L.symm 0 by
      rw [map_zero]
      change rest P (nullVec v) = 0
      exact Prod.ext htime hz)
  exact hv (congrArg Prod.snd h)

private theorem hardShift_direction_norm {k : Shell 3} (hk : massShell k)
    (hQ : recoil k ∈ futureCone) : ‖direction k‖ = 1 := by
  have hP := future_total_of_massShell hk
  let w := rest (total k) (nullVec (k 0))
  have hw : nullVec w.2 = w := by
    refine Prod.ext ?_ ?_
    · change ‖w.2‖ = w.1
      have hPr : ‖-(total k).2‖ < (total k).1 := by
        simpa only [norm_neg, futureCone, mem_ofPred_eq] using hP
      exact (boostTo_null_energy ((total k).1, -(total k).2) hPr _).symm
    · rfl
  have hne : (rest (recoil k) w).2 ≠ 0 := by
    rw [← hw]
    exact rest_null_spatial_ne_zero hQ (rest_null_spatial_ne_zero hP (hk.1 0))
  change ‖unitDirection (rest (recoil k) w).2‖ = 1
  rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

private theorem hardShift_hard_leg {k : Shell 3}
    (hgap : 4 * radius k < energy k - ‖(total k).2‖) (i : Fin 2) :
    radius k < ‖k i.castSucc‖ := by
  have hg (a b : Space3) :
      ‖b‖ ≤ ‖a + b + k 2‖ + ‖a‖ + ‖k 2‖ := by
    have h := norm_sub_le (a + b + k 2) (a + k 2)
    rw [show a + b + k 2 - (a + k 2) = b by abel] at h
    linarith [norm_add_le a (k 2)]
  have he : energy k = ‖k 0‖ + ‖k 1‖ + ‖k 2‖ := by
    simp [energy, total, Fin.sum_univ_three, nullVec, add_assoc]
  have hs : (total k).2 = k 0 + k 1 + k 2 := by
    simp [total, Fin.sum_univ_three, nullVec, add_assoc]
  rw [he, hs] at hgap
  change 4 * ‖k 2‖ < _ at hgap
  fin_cases i
  · change ‖k 2‖ < ‖k 0‖
    linarith [hg (k 0) (k 1)]
  · change ‖k 2‖ < ‖k 1‖
    have h := hg (k 1) (k 0)
    rw [add_comm (k 1) (k 0)] at h
    linarith

theorem hardShiftMask_energyGap (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) :
    4 * radius k < energy k - ‖(total k).2‖ := by
  have hP := future_total_of_massShell hk
  let e := energy k
  let m := Canonical.HardShift.mass k
  let s := scale c k
  have he : 0 < e := (norm_nonneg _).trans_lt hP
  have hs : 0 < s := div_pos he (by exact Real.sqrt_pos.mpr (div_pos c.quantum c.gravity))
  have hp : arguments k ∈ positiveWindow := ⟨he, hk.2, norm_pos_iff.mpr (hk.1 2)⟩
  have hout := hardShiftMask_support c hB ⟨subset_tsupport _ hm, hp⟩
  obtain ⟨heB, _, _, hr⟩ := hout
  have hs₀ : s < 1/4 := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity))).mpr
    change e < B/2 at heB
    change e < (1/4 : ℝ) * c.mass
    linarith only [heB, hsmall]
  obtain ⟨_, hboost, _, _⟩ :=
    hardShiftMask_closedBounds c hB hp (subset_tsupport _ hm)
  have hmass : m^2 = e^2 - ‖(total k).2‖^2 := invariantMass_sq_of_future _ hP
  have hme : m^2 ≤ e^2 := by linarith [sq_nonneg ‖(total k).2‖]
  have hm₂ : e^2 * s ≤ m^2 := by
    have h₄ : e^4 * s ≤ m^4 := by
      change (e / m)^4 * s ≤ 1 at hboost
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (show 0 < m from hk.2) 4), one_mul] at hboost
      exact hboost
    apply le_of_mul_le_mul_left _ (show 0 < e^2 by positivity)
    calc
      e^2 * (e^2 * s) = e^4 * s := by ring
      _ ≤ m^4 := h₄
      _ ≤ e^2 * m^2 := by nlinarith [mul_le_mul_of_nonneg_right hme (sq_nonneg m)]
  have hgap : e * s / 2 ≤ e - ‖(total k).2‖ := by
    have hn : ‖(total k).2‖ < e := hP
    have hprod := mul_le_mul_of_nonneg_left (show e + ‖(total k).2‖ ≤ 2 * e by linarith)
      (sub_nonneg.mpr hn.le)
    apply le_of_mul_le_mul_left _ (show 0 < 2 * e by positivity)
    linarith only [hm₂, hprod, hmass,
      show (2 * e) * (e * s / 2) = e ^ 2 * s by ring,
      show (e - ‖(total k).2‖) * (e + ‖(total k).2‖) = m^2 by rw [hmass]; ring]
  have hrad : radius k ≤ s^4 * e := (div_le_iff₀ he).mp hr
  have hs₃ : s^3 ≤ (1/4 : ℝ)^3 := pow_le_pow_left₀ hs.le hs₀.le _
  have hpow : 4 * (s^4 * e) < e * s / 2 := by
    have hh : 4 * s^3 < 1/2 := by linarith
    have hh' := mul_lt_mul_of_pos_right hh (mul_pos he hs)
    linarith only [hh',
      show (4 * s^3) * (e * s) = 4 * (s^4 * e) by ring,
      show (1/2 : ℝ) * (e * s) = e * s / 2 by ring]
  exact (mul_le_mul_of_nonneg_left hrad (by norm_num)).trans_lt (hpow.trans_le hgap)

theorem hardShift_emissionAngle (k : Shell 3) (i : Fin 2) :
    emissionAngle k i ∈ Icc (0 : ℝ) 2 := by
  have hn : ‖unitDirection (nominal k i).2‖ * ‖unitDirection (k 2)‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (norm_unitDirection_le_one _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using norm_unitDirection_le_one (k 2))
  have hi := abs_le.mp ((abs_real_inner_le_norm
    (unitDirection (nominal k i).2) (unitDirection (k 2))).trans hn)
  unfold emissionAngle
  exact ⟨by linarith [hi.2], by linarith [hi.1]⟩

/-- Both emitted shifts change the lab energy by at most five halves of
the marked radius and preserve its spatial total definitionally. -/
theorem hardShift_energy_displacement (c : Constants) (k : Shell 3) (i : Fin 2)
    {b : ℝ} (hb : |b| ≤ 1/2) :
    |(shifted c k i b).1 - energy k| ≤ (5/2) * radius k := by
  have hl : 1 ≤ logFactor c k := by unfold logFactor; linarith [abs_nonneg (Real.log (scale c k))]
  have hdiv : |b / logFactor c k| ≤ 1/2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < logFactor c k)]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hr : 0 ≤ radius k := norm_nonneg _
  have ha := hardShift_emissionAngle k i
  change |energy k - radius k * emissionAngle k i +
    radius k * b / logFactor c k - energy k| ≤ _
  rw [mul_div_assoc, show ∀ e r a d : ℝ, e - r * a + r * d - e = r * (d - a)
    by intros; ring, abs_mul, abs_of_nonneg hr]
  refine mul_le_mul_of_nonneg_left ?_ hr |>.trans_eq (mul_comm _ _)
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha.1]; linarith [ha.2])

theorem hardShiftMask_geometry (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (k : Shell 3) (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) :
    markedShell k ∧ ratio k ∈ Ioo (0 : ℝ) 1 ∧
      ∀ (i : Fin 2) (b : ℝ), |b| < 1/2 → future (shifted c k i b) := by
  have hP := future_total_of_massShell hk
  have he : 0 < energy k := (norm_nonneg _).trans_lt hP
  have hr : 0 < radius k := norm_pos_iff.mpr (hk.1 2)
  have hg := hardShiftMask_energyGap c hB hsmall hk hm
  have hQ : total k - nullVec (k 2) ∈ futureCone := by
    change ‖(total k).2 - k 2‖ < energy k - radius k
    exact (norm_sub_le _ _).trans_lt (by change ‖(total k).2‖ + radius k < _; linarith)
  have hQr : recoil k ∈ futureCone := rest_mem_cone hP hQ
  refine ⟨⟨hk, future_of_cone hQr, hardShift_direction_norm hk hQr, hardShift_hard_leg hg⟩,
    ⟨div_pos hr he, (div_lt_one he).mpr (by linarith [norm_nonneg (total k).2])⟩, ?_⟩
  intro i b hb
  apply future_of_cone
  have ha := (hardShift_emissionAngle k i).2
  have hl : 1 ≤ logFactor c k := by unfold logFactor; linarith [abs_nonneg (Real.log (scale c k))]
  have hb' : -(1/2 : ℝ) ≤ b / logFactor c k := by
    apply (le_div_iff₀ (by linarith : 0 < logFactor c k)).mpr
    linarith [(abs_lt.mp hb).1]
  change ‖(total k).2‖ < energy k - radius k * emissionAngle k i + radius k * b / logFactor c k
  rw [mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left ha hr.le, mul_le_mul_of_nonneg_left hb' hr.le]

end QG.Scalar.Scattering
