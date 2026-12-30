import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFade
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureGapScale
import QG.Scalar.BlackHoles.Records.OpticalTransport.Aperture
import QG.ScalarModel.BlackHoles.Combine

/-! Smooth opening cutoffs at the original turn, activation, ageing,
and comoving frequency thresholds. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Barriers (apertureStep apertureStep_spec)

open scoped Topology

namespace QG.Scalar.Microscopic

open private plateauCut plateauCut_spec from QG.Scalar.BlackHoles.Records.OpticalTransport.Aperture

/-- The interpolation switch at the prescribed angular endpoints. -/
def openingTurn := apertureStep (Real.pi / 2) (3 * Real.pi / 2)

theorem openingTurn_shape : step openingTurn (Real.pi / 2) (3 * Real.pi / 2) :=
  apertureStep_spec (by linarith [Real.pi_pos])

/-- The activation ramp on the prescribed unit interval. -/
def openingRamp := apertureStep 0 1

theorem openingRamp_shape : step openingRamp 0 1 := apertureStep_spec zero_lt_one

/-- Use the four original radial ageing thresholds of the opening. -/
def openingAge (s : IdleLaw.Setting) (h : ℝ) :=
  plateauCut (4 * r s.1 * h) (8 * r s.1 * h) (r s.1 ^ 4 / 2) (r s.1 ^ 4)

theorem openingAge_guard (s : IdleLaw.Setting) {h : ℝ} (hh : 0 < h) :
    ageing s h (openingAge s h) := by
  have hr : 0 < r s.1 := by unfold r; positivity
  refine plateauCut_spec ?_ ?_
  · exact mul_lt_mul_of_pos_right (by linarith) hh
  · have hp : 0 < r s.1 ^ 4 := pow_pos hr _
    linarith

private def openingFrequencyLower (s : IdleLaw.Setting) : ℝ :=
  (growth (r s.1)) ^ (-(16 : ℤ)) / r s.1

private def openingFrequencyUpper (s : IdleLaw.Setting) : ℝ :=
  (growth (r s.1)) ^ (16 : ℕ) / r s.1

private theorem openingGrowth_one_le (s : IdleLaw.Setting) : 1 ≤ growth (r s.1) := by
  have hr : 0 ≤ r s.1 := by unfold r; positivity
  have ha := Real.log_le_log (Real.exp_pos (Real.exp 1))
    (le_add_of_nonneg_right (a := Real.exp (Real.exp 1)) hr)
  rw [Real.log_exp] at ha
  have hb := Real.log_le_log (Real.exp_pos 1) ha
  rw [Real.log_exp] at hb
  unfold growth
  linarith

private theorem openingGrowth_pos (s : IdleLaw.Setting) : 0 < growth (r s.1) :=
  zero_lt_one.trans_le (openingGrowth_one_le s)

/-- A compactly supported taper which is one on the original profile
plateau in comoving frequency. -/
def openingFrequency (s : IdleLaw.Setting) := plateauCut
  (openingFrequencyLower s / 2) (openingFrequencyLower s)
  (openingFrequencyUpper s) (2 * openingFrequencyUpper s)

private theorem openingFrequency_plateau (s : IdleLaw.Setting) :
    Driven.positivePlateau (openingFrequency s) (openingFrequencyLower s / 2)
      (openingFrequencyLower s) (openingFrequencyUpper s) (2 * openingFrequencyUpper s) := by
  have hG := openingGrowth_pos s
  have hR : 0 < r s.1 := by unfold r; positivity
  have hl : 0 < openingFrequencyLower s := div_pos (zpow_pos hG _) hR
  have hu : 0 < openingFrequencyUpper s := div_pos (pow_pos hG _) hR
  exact plateauCut_spec (by linarith) (by linarith)

theorem openingFrequency_taper (s : IdleLaw.Setting) :
    positiveBand (fun k => (openingFrequency s k : ℂ)) ∧
      ∀ k, openingFrequency s k ∈ Icc 0 1 := by
  have h := openingFrequency_plateau s
  have hs : tsupport (fun k => (openingFrequency s k : ℂ)) = tsupport (openingFrequency s) := by
    unfold tsupport
    congr 1
    ext k
    simp [Function.mem_support]
  have hG := openingGrowth_pos s
  have hR : 0 < r s.1 := by unfold r; positivity
  have hl : 0 < openingFrequencyLower s / 2 := by
    unfold openingFrequencyLower
    positivity
  refine ⟨⟨fun n => Complex.ofRealCLM.contDiff.comp (h.1 n), ?_, ?_⟩, h.2.1⟩
  · change IsCompact (tsupport (fun k => (openingFrequency s k : ℂ)))
    rw [hs]
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h.2.2.2
  · rw [hs]
    exact fun k hk => hl.trans_le (h.2.2.2 hk).1

theorem openingFrequency_working (s : IdleLaw.Setting) {h : ℝ}
    (hh : r s.1 * h ∈ plateau (r s.1) 16) : openingFrequency s h = 1 := by
  have hr : 0 < r s.1 := by unfold r; positivity
  apply (openingFrequency_plateau s).2.2.1
  exact ⟨(div_le_iff₀ hr).2 (by simpa [mul_comm h] using hh.1),
    (le_div_iff₀ hr).2 (by simpa [mul_comm h] using hh.2)⟩

/-- Uniform subpower support around the inverse dyadic frequency scale. -/
theorem openingFrequency_support_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → tsupport (openingFrequency s) ⊆
      Icc (r j ^ (-1 - ε)) (r j ^ (-1 + ε)) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually (QG.Scalar.Barriers.aperture_growth_pow_small 16
    (c := 1 / 2) (by norm_num) hε)] with j hj s hs
  subst j
  have hm : 0 < r s.1 := by unfold r; positivity
  have hg : 0 < growth (r s.1) := openingGrowth_pos s
  have hpow : 0 < growth (r s.1) ^ (16 : ℕ) := pow_pos hg _
  have hbudget : 2 * growth (r s.1) ^ (16 : ℕ) ≤ r s.1 ^ ε := by
    change growth (r s.1) ^ (16 : ℕ) ≤ 1 / 2 * r s.1 ^ ε at hj
    linarith
  have hupper : 2 * openingFrequencyUpper s ≤ r s.1 ^ (-1 + ε) := by
    rw [Real.rpow_add hm, Real.rpow_neg_one, openingFrequencyUpper, ← mul_div_assoc]
    simpa only [div_eq_inv_mul] using mul_le_mul_of_nonneg_left hbudget (inv_nonneg.mpr hm.le)
  have hlower : r s.1 ^ (-1 - ε) ≤ openingFrequencyLower s / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add hm, Real.rpow_neg_one, Real.rpow_neg hm.le,
      openingFrequencyLower, zpow_neg]
    have h := inv_anti₀ (by positivity : 0 < 2 * growth (r s.1) ^ (16 : ℕ)) hbudget
    calc
      _ ≤ (r s.1)⁻¹ * (2 * growth (r s.1) ^ (16 : ℕ))⁻¹ :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm.le)
      _ = _ := by
        field_simp [hpow.ne', hm.ne']
  exact (openingFrequency_plateau s).2.2.2.trans (Icc_subset_Icc hlower hupper)

private theorem smoothTransition_deriv_bound (n : ℕ) :
    ∃ K ≥ 0, ∀ x, |iteratedDeriv n Real.smoothTransition x| ≤ K := by
  have hc := (Real.smoothTransition.contDiff (n := (n : ℕ∞))).continuous_iteratedDeriv' n
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 K, zero_le_one.trans (le_max_left _ _), fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    split <;> simp
  rcases le_or_gt x 1 with hx' | hx'
  · simpa only [Real.norm_eq_abs] using (hK x ⟨hx, hx'⟩).trans (le_max_right 1 K)
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx'] with y hy using Real.smoothTransition.one_of_one_le hy.le
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    split <;> simp

private theorem smoothTransition_affine_deriv (n : ℕ) (m b : ℝ) :
    iteratedDeriv n (fun x => Real.smoothTransition (m * x + b)) =
      fun x => m ^ n * iteratedDeriv n Real.smoothTransition (m * x + b) := by
  rw [iteratedDeriv_comp_const_mul (f := fun y => Real.smoothTransition (y + b))
    (Real.smoothTransition.contDiff.comp (by fun_prop)) m,
    iteratedDeriv_comp_add_const]

/-- Each derivative is controlled by the smaller of the two physical
taper widths, up to a constant depending only on its order. -/
theorem openingFrequency_deriv_bound (n : ℕ) : ∃ C ≥ 0, ∀ s : IdleLaw.Setting, ∀ x,
    |iteratedDeriv n (openingFrequency s) x| ≤
      C * (2 * r s.1 * growth (r s.1) ^ (16 : ℕ)) ^ n := by
  choose K hK hk using smoothTransition_deriv_bound
  let C : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K i * K (n - i)
  refine ⟨C, Finset.sum_nonneg fun i _ => by positivity [hK i, hK (n - i)], ?_⟩
  intro s x
  let R := r s.1
  let G := growth R ^ (16 : ℕ)
  let L := openingFrequencyLower s
  let U := openingFrequencyUpper s
  let a := (L / 2)⁻¹
  let b := -U⁻¹
  let A := 2 * R * G
  have hR : 0 < R := by dsimp [R]; unfold r; positivity
  have hG : 0 < G := pow_pos (openingGrowth_pos s) _
  have hG₁ : 1 ≤ G := one_le_pow₀ (openingGrowth_one_le s)
  have hL : L = G⁻¹ / R := by
    change growth R ^ (-(16 : ℤ)) / R = _
    rw [zpow_neg]
    rfl
  have hU : U = G / R := rfl
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have ha : a = A := by dsimp [a, A]; rw [hL]; field_simp
  have hb : |b| ≤ A := by
    dsimp [b, A]
    rw [hU, abs_neg, inv_div, abs_of_nonneg (div_nonneg hR.le hG.le)]
    apply (div_le_iff₀ hG).2
    have hGG := mul_le_mul hG₁ hG₁ zero_le_one hG.le
    nlinarith only [mul_le_mul_of_nonneg_left hGG hR.le, hR]
  let f : ℝ → ℝ := fun y => Real.smoothTransition (a * y - 1)
  let g : ℝ → ℝ := fun y => Real.smoothTransition (b * y + 2)
  have he : openingFrequency s = f * g := by
    funext y
    change Real.smoothTransition ((y - L / 2) / (L - L / 2)) *
      Real.smoothTransition ((2 * U - y) / (2 * U - U)) = f y * g y
    have hl : L ≠ 0 := by rw [hL]; positivity
    have hu : U ≠ 0 := by rw [hU]; positivity
    have hf : (y - L / 2) / (L - L / 2) = a * y - 1 := by dsimp [a]; field_simp; ring
    have hg : (2 * U - y) / (2 * U - U) = b * y + 2 := by dsimp [b]; field_simp; ring
    rw [hf, hg]
  have hf (i : ℕ) : |iteratedDeriv i f x| ≤ A ^ i * K i := by
    rw [show f = fun y => Real.smoothTransition (a * y + (-1)) from by simp [f, sub_eq_add_neg],
      smoothTransition_affine_deriv, abs_mul, abs_pow, ha, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left (hk i _) (pow_nonneg hA _)
  have hg (i : ℕ) : |iteratedDeriv i g x| ≤ A ^ i * K i := by
    rw [show g = (fun y => Real.smoothTransition (b * y + 2)) from rfl,
      smoothTransition_affine_deriv, abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg b) hb _) (hk i _) (abs_nonneg _) (pow_nonneg hA _)
  have hfs : ContDiff ℝ n f := Real.smoothTransition.contDiff.comp (by dsimp [f]; fun_prop)
  have hgs : ContDiff ℝ n g := Real.smoothTransition.contDiff.comp (by dsimp [g]; fun_prop)
  rw [he, iteratedDeriv_mul hfs.contDiffAt hgs.contDiffAt]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold C
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.choose i : ℝ))]
    have h := mul_le_mul (hf i) (hg (n - i)) (abs_nonneg _) (by positivity [hK i])
    have hpow : A ^ i * A ^ (n - i) = A ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    calc
      _ = (n.choose i : ℝ) * (|iteratedDeriv i f x| * |iteratedDeriv (n - i) g x|) := by ring
      _ ≤ (n.choose i : ℝ) * (A ^ i * K i * (A ^ (n - i) * K (n - i))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = ((n.choose i : ℝ) * K i * K (n - i)) * A ^ n := by
        rw [← hpow]
        ring

/-- The original opening taper meets the derivative power in `Table.bounds`
on every sufficiently late dyad, uniformly over its live labels. -/
theorem openingFrequency_deriv_eventually (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ x,
      |iteratedDeriv n (openingFrequency s) x| ≤ r j ^ ((n : ℝ) + ε) := by
  obtain ⟨C, hC, hb⟩ := openingFrequency_deriv_bound n
  let D := max 1 (C * 2 ^ n)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually (QG.Scalar.Barriers.aperture_growth_pow_small (16 * n)
    (c := D⁻¹) (inv_pos.mpr hD) hε)] with j hj s hs x
  subst j
  have hR : 0 < r s.1 := by unfold r; positivity
  change growth (r s.1) ^ (16 * n) ≤ D⁻¹ * r s.1 ^ ε at hj
  calc
    _ ≤ C * (2 * r s.1 * growth (r s.1) ^ (16 : ℕ)) ^ n := hb s x
    _ = (C * 2 ^ n) * (growth (r s.1) ^ (16 * n)) * (r s.1) ^ n := by
      rw [mul_pow, mul_pow, pow_mul]
      ring
    _ ≤ D * (D⁻¹ * r s.1 ^ ε) * (r s.1) ^ n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hj
        (pow_nonneg (openingGrowth_pos s).le _) hD.le) (pow_nonneg hR.le _)
    _ = r s.1 ^ ((n : ℝ) + ε) := by
      rw [← mul_assoc D, mul_inv_cancel₀ hD.ne', one_mul, Real.rpow_add hR, Real.rpow_natCast, mul_comm]

end QG.Scalar.Microscopic
