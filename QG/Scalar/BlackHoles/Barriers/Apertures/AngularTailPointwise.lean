import QG.Scalar.BlackHoles.Barriers.Apertures.Evanescent
import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalHighPointwise
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Rational majorants for the low-frequency part of the high angular tail. -/

noncomputable section
open Set MeasureTheory Finset QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

namespace QG.Scalar.Barriers

def angularTailRatio : ℝ := 1081/5000

def angularTailExponent : ℝ := (7/2+2*Real.log 8)/5

theorem angularTailExponent_bounds : (15317/10000 : ℝ) < angularTailExponent ∧
    angularTailExponent ≤ 8/5 := by
  have hlog : Real.log 8 = 3*Real.log 2 := by
    rw [show (8 : ℝ) = 2^(3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  unfold angularTailExponent
  rw [hlog]
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

theorem angularTailRatio_bounds : 0 < angularTailRatio ∧ angularTailRatio < 1 := by
  norm_num [angularTailRatio]

theorem angularTail_decay_le : Real.exp (-angularTailExponent) ≤ angularTailRatio := by
  let x : ℝ := 5317/10000
  have hx : 0 ≤ x := by norm_num [x]
  have hpartial := Real.sum_le_exp_of_nonneg hx 6
  have hprod := mul_le_mul Real.exp_one_gt_d9.le hpartial
    (show 0 ≤ ∑ i ∈ range 6, x^i/(i.factorial : ℝ) from sum_nonneg (fun _ _ => by positivity))
    (Real.exp_pos 1).le
  have hlower : angularTailRatio⁻¹ ≤ Real.exp angularTailExponent := calc
    _ ≤ (2.7182818283 : ℝ) * (∑ i ∈ range 6, x^i/(i.factorial : ℝ)) := by
      norm_num [angularTailRatio, x, Finset.sum_range_succ, Nat.factorial]
    _ ≤ Real.exp 1 * Real.exp x := hprod
    _ = Real.exp (1+x) := (Real.exp_add _ _).symm
    _ ≤ Real.exp angularTailExponent := Real.exp_le_exp.mpr (by
      dsimp only [x]
      linarith [angularTailExponent_bounds.1])
  rw [Real.exp_neg, ← inv_inv angularTailRatio]
  exact inv_anti₀ (by have := angularTailRatio_bounds.1; positivity) hlower

private theorem angularTail_pow_small {l : ℕ} (hl : 18 ≤ l) :
    Real.exp (-angularTailExponent)^l ≤ angularTailRatio^l ∧
      angularTailRatio^l ≤ (1/1000 : ℝ) := by
  refine ⟨pow_le_pow_left₀ (Real.exp_pos _).le angularTail_decay_le _, ?_⟩
  calc
    angularTailRatio^l ≤ angularTailRatio^18 :=
      pow_le_pow_of_le_one angularTailRatio_bounds.1.le angularTailRatio_bounds.2.le hl
    _ ≤ _ := by norm_num [angularTailRatio]

def angularTailTransmissionBound (l : ℕ) : ℝ :=
  3210 * angularTailRatio^l / (l : ℝ)^2

theorem gamma_angular_tail_le (F : Barrier) (i : ModeIndex) (hi : 18 ≤ i.degree)
    {z : ℝ} (hz : 0 < z) (hzl : z ≤ (i.degree : ℝ)/12) :
    Γ F i.type i.degree z ≤ angularTailTransmissionBound i.degree * z^2 := by
  let l := i.degree
  let q := Real.exp (-angularTailExponent)
  have hL : 0 < (l : ℝ) := by
    have hh : 18 ≤ (l : ℝ) := by exact_mod_cast hi
    linarith
  have hgamma : Γ F i.type l z ≤ 3200*z^2*q^l / ((l : ℝ)^2*(1-q^l)^2) := by
    simpa only [q, angularTailExponent, neg_div] using
      gamma_evanescent_high F i.type l i.high hi hz hzl
  obtain ⟨hQ, hR⟩ := angularTail_pow_small hi
  have hqd : (999/1000 : ℝ) ≤ 1 - q^l := by
    have hh : q^l ≤ (1/1000 : ℝ) := hQ.trans hR
    linarith
  have hd : 0 < (l : ℝ)^2 * (999/1000 : ℝ)^2 := by positivity
  refine hgamma.trans ?_
  calc
    _ ≤ 3200*z^2*q^l / ((l : ℝ)^2*(999/1000 : ℝ)^2) :=
      div_le_div_of_nonneg_left (by dsimp only [q]; positivity) hd (by gcongr)
    _ ≤ 3200*z^2*angularTailRatio^l / ((l : ℝ)^2*(999/1000 : ℝ)^2) := by gcongr
    _ ≤ angularTailTransmissionBound l * z^2 := by
      have hh : 3200 / ((999/1000 : ℝ)^2) ≤ 3210 := by norm_num
      calc
        _ = (3200 / ((999/1000 : ℝ)^2)) * (angularTailRatio^l*z^2/(l : ℝ)^2) := by ring
        _ ≤ 3210 * (angularTailRatio^l*z^2/(l : ℝ)^2) :=
          mul_le_mul_of_nonneg_right hh (by have := angularTailRatio_bounds.1.le; positivity)
        _ = _ := by unfold angularTailTransmissionBound; ring

def angularTailMoment (n : ℕ) (z : ℝ) : ℝ := z^n * Real.exp (-25*z)

def angularTailPlanckMajorant (n : ℕ) (z : ℝ) : ℝ :=
  angularTailMoment n z + (1/25) * angularTailMoment (n-1) z

theorem angularTailMoment_integrable (n : ℕ) :
    IntegrableOn (angularTailMoment n) (Ioi 0) := by
  unfold angularTailMoment
  simpa only [angularTailMoment, Real.rpow_natCast, Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := 25)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) (by norm_num) (by norm_num)

theorem angularTailMoment_integral (n : ℕ) :
    (∫ z in Ioi 0, angularTailMoment n z) = (n.factorial : ℝ) / 25^(n+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ)+1) (r := 25)
    (by positivity) (by norm_num)
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  rw [show (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) by norm_cast] at h
  simp only [Real.rpow_natCast] at h
  unfold angularTailMoment
  simpa only [angularTailMoment, neg_mul, mul_comm (25 : ℝ), one_div, one_mul, inv_pow,
    div_eq_mul_inv, mul_comm ((25 : ℝ)^ (n+1))⁻¹] using h

theorem angularTailPlanckMajorant_integrable (n : ℕ) :
    IntegrableOn (angularTailPlanckMajorant n) (Ioi 0) :=
  (angularTailMoment_integrable n).add ((angularTailMoment_integrable (n-1)).const_mul (1/25))

theorem angularTailPlanckMajorant_integral (n : ℕ) :
    (∫ z in Ioi 0, angularTailPlanckMajorant n z) =
      (n.factorial : ℝ) / 25^(n+1) + (1/25)*((n-1).factorial : ℝ)/25^((n-1)+1) := by
  unfold angularTailPlanckMajorant
  rw [integral_add (angularTailMoment_integrable n)
      ((angularTailMoment_integrable (n-1)).const_mul (1/25)),
    integral_const_mul, angularTailMoment_integral, angularTailMoment_integral]
  ring

theorem thermal_angularTail_le {z : ℝ} (hz : 0 < z) :
    thermal z ≤ Real.exp (-25*z) * (1 + 1/(25*z)) := by
  have hD : 0 < Real.exp (25*z)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hle : Real.exp (25*z)-1 ≤ Real.exp (8*Real.pi*z)-1 := by
    gcongr
    nlinarith [Real.pi_gt_d2]
  have he : 25*z ≤ Real.exp (25*z)-1 := by linarith [Real.add_one_le_exp (25*z)]
  unfold thermal
  refine (inv_anti₀ hD hle).trans ?_
  calc
    _ = Real.exp (-25*z) * (1 + 1/(Real.exp (25*z)-1)) := by
      rw [show -25*z = -(25*z) by ring, Real.exp_neg]
      field_simp
      ring
    _ ≤ _ := by
      gcongr

private theorem planck_majorization {z : ℝ} (hz : 0 < z) {n : ℕ} (hn : 0 < n) :
    z^n * thermal z ≤ angularTailPlanckMajorant n z := by
  refine (mul_le_mul_of_nonneg_left (thermal_angularTail_le hz) (by positivity)).trans_eq ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold angularTailPlanckMajorant angularTailMoment
  rw [Nat.succ_sub_one, pow_succ]
  field_simp

def angularTailPowerMajorant (l : ℕ) (z : ℝ) : ℝ :=
  (angularTailTransmissionBound l / (157/25)) * angularTailPlanckMajorant 3 z

def angularTailEntropyMajorant (l : ℕ) (z : ℝ) : ℝ :=
  (angularTailTransmissionBound l / (157/25)) *
    ((8/5*(l : ℝ))*angularTailPlanckMajorant 2 z + 25*angularTailPlanckMajorant 3 z) +
    ((101/100)*angularTailRatio^l/(157/25))*angularTailMoment 0 z

theorem power_angularTail_integrand_le (F : Barrier) (i : ModeIndex) (hi : 18 ≤ i.degree)
    {z : ℝ} (hz : 0 < z) (hzl : z ≤ (i.degree : ℝ)/12) :
    z * occupation F i z / (2*Real.pi) ≤ angularTailPowerMajorant i.degree z := by
  let l := i.degree
  let M := angularTailTransmissionBound l
  have hM : 0 ≤ M := by
    have := angularTailRatio_bounds.1.le
    dsimp only [M, angularTailTransmissionBound]
    positivity
  have hg := gamma_angular_tail_le F i hi hz hzl
  have hnorm : (157/25 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_d2]
  unfold occupation
  calc
    _ ≤ z * (M*z^2*thermal z) / (2*Real.pi) := by
      gcongr
      exact (thermal_pos hz).le
    _ = (M/(2*Real.pi)) * (z^3*thermal z) := by ring
    _ ≤ (M/(157/25)) * angularTailPlanckMajorant 3 z :=
      mul_le_mul (div_le_div_of_nonneg_left hM (by norm_num) hnorm)
        (planck_majorization hz (by decide)) (by have := thermal_pos hz; positivity) (by positivity)
    _ = angularTailPowerMajorant l z := rfl

theorem entropy_angularTail_integrand_le (F : Barrier) (i : ModeIndex) (hi : 18 ≤ i.degree)
    {z : ℝ} (hz : 0 < z) (hzl : z ≤ (i.degree : ℝ)/12) :
    boson (occupation F i z) / (2*Real.pi) ≤ angularTailEntropyMajorant i.degree z := by
  let l := i.degree
  let M := angularTailTransmissionBound l
  let a := angularTailExponent*l + 25*z
  let Q := Real.exp (-a)
  have hL : 0 < (l : ℝ) := by
    have h18 : 18 ≤ (l : ℝ) := by exact_mod_cast hi
    linarith
  have ha : 0 < a := by
    have hκ : 0 < angularTailExponent := by linarith [angularTailExponent_bounds.1]
    dsimp only [a]
    positivity
  have ha' : a ≤ 8/5*(l : ℝ) + 25*z := by
    dsimp only [a]
    gcongr
    exact angularTailExponent_bounds.2
  have hM : 0 ≤ M := by
    have := angularTailRatio_bounds.1.le
    dsimp only [M, angularTailTransmissionBound]
    positivity
  have hnorm : (157/25 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_d2]
  have hg := gamma_angular_tail_le F i hi hz hzl
  have hocc : occupation F i z ≤ M * (z^2*thermal z) := by
    unfold occupation
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg (thermal_pos hz).le
  have hQ : Q = Real.exp (-angularTailExponent)^l * Real.exp (-25*z) := by
    dsimp only [Q, a]
    rw [neg_add, Real.exp_add, ← Real.exp_nat_mul]
    congr 2 <;> ring
  obtain ⟨hQpow, hR⟩ := angularTail_pow_small hi
  have hQle : Q ≤ angularTailRatio^l * Real.exp (-25*z) := by
    rw [hQ]
    exact mul_le_mul_of_nonneg_right hQpow (Real.exp_pos _).le
  have hQsmall : Q ≤ (1/1000 : ℝ) :=
    hQle.trans ((mul_le_of_le_one_right (by have := angularTailRatio_bounds.1.le; positivity)
      (Real.exp_le_one_iff.mpr (by linarith))).trans hR)
  have hQden : (100/101 : ℝ) ≤ 1-Q := by linarith
  have hG : Q/(1-Q) ≤ (101/100)*angularTailRatio^l*angularTailMoment 0 z := calc
    _ ≤ Q/(100/101 : ℝ) := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hQden
    _ ≤ (angularTailRatio^l * Real.exp (-25*z))/(100/101 : ℝ) :=
      div_le_div_of_nonneg_right hQle (by norm_num)
    _ = _ := by simp only [angularTailMoment, pow_zero, one_mul]; ring
  have hthermal := thermal_pos hz
  have haocc : a * occupation F i z ≤
      M * ((8/5*(l : ℝ))*angularTailPlanckMajorant 2 z + 25*angularTailPlanckMajorant 3 z) := calc
    _ ≤ (8/5*(l : ℝ)+25*z) * (M*(z^2*thermal z)) :=
      mul_le_mul ha' hocc (occupation_pos F i hz).le (by positivity)
    _ = M * ((8/5*(l : ℝ))*(z^2*thermal z) + 25*(z^3*thermal z)) := by ring
    _ ≤ _ := by
      gcongr
      · exact planck_majorization hz (by decide)
      · exact planck_majorization hz (by decide)
  have hB := boson_gibbs_le ha (occupation_pos F i hz)
  have hT : 0 ≤ (8/5*(l : ℝ))*angularTailPlanckMajorant 2 z +
      25*angularTailPlanckMajorant 3 z := by
    unfold angularTailPlanckMajorant angularTailMoment
    positivity
  have hA : 0 ≤ ((101/100)*angularTailRatio^l*angularTailMoment 0 z) := by
    have := angularTailRatio_bounds.1.le
    unfold angularTailMoment
    positivity
  calc
    _ ≤ (a * occupation F i z + Q/(1-Q)) / (2*Real.pi) :=
      div_le_div_of_nonneg_right hB (by positivity)
    _ ≤ (M * ((8/5*(l : ℝ))*angularTailPlanckMajorant 2 z + 25*angularTailPlanckMajorant 3 z) +
      ((101/100)*angularTailRatio^l*angularTailMoment 0 z)) / (2*Real.pi) :=
      div_le_div_of_nonneg_right (add_le_add haocc hG) (by positivity)
    _ ≤ (M * ((8/5*(l : ℝ))*angularTailPlanckMajorant 2 z + 25*angularTailPlanckMajorant 3 z) +
      ((101/100)*angularTailRatio^l*angularTailMoment 0 z)) / (157/25) :=
      div_le_div_of_nonneg_left (add_nonneg (mul_nonneg hM hT) hA) (by norm_num) hnorm
    _ = angularTailEntropyMajorant l z := by unfold angularTailEntropyMajorant; ring

end QG.Scalar.Barriers
