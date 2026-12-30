import QG.ScalarModel.BlackHoles.ClockScale
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A smooth square partition on the physical dyadic energy axis. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Integration

open ScalarModel.BH

private def gateAngle (u : ℝ) : ℝ :=
  Real.pi / 2 * Real.smoothTransition (2 * u - 1)

private theorem gateAngle_smooth : ContDiff ℝ ∞ gateAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.sub contDiff_const))

private theorem gateAngle_bounds (u : ℝ) : 0 ≤ gateAngle u ∧ gateAngle u ≤ Real.pi / 2 := by
  unfold gateAngle
  exact ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩

private theorem gateAngle_zero {u : ℝ} (h : u ≤ 1 / 2) : gateAngle u = 0 := by
  rw [gateAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem gateAngle_high {u : ℝ} (h : 1 ≤ u) : gateAngle u = Real.pi / 2 := by
  rw [gateAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private def gateProfile (u : ℝ) : ℝ :=
  Real.sin (gateAngle u) * Real.cos (gateAngle (u / 2))

private theorem gateProfile_smooth : ContDiff ℝ ∞ gateProfile :=
  gateAngle_smooth.sin.mul (gateAngle_smooth.comp (contDiff_id.div_const 2)).cos

private theorem gateProfile_nonneg (u : ℝ) : 0 ≤ gateProfile u := by
  obtain ⟨hl, hh⟩ := gateAngle_bounds u
  obtain ⟨hl', hh'⟩ := gateAngle_bounds (u / 2)
  exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hl (by linarith [Real.pi_pos]))
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hh'⟩)

private theorem gateProfile_zero_low {u : ℝ} (h : u ≤ 1 / 2) : gateProfile u = 0 := by
  rw [gateProfile, gateAngle_zero h, Real.sin_zero, zero_mul]

private theorem gateProfile_zero_high {u : ℝ} (h : 2 ≤ u) : gateProfile u = 0 := by
  rw [gateProfile, gateAngle_high (by linarith : 1 ≤ u / 2), Real.cos_pi_div_two, mul_zero]

private theorem gateProfile_sq (u : ℝ) :
    gateProfile u ^ 2 = Real.sin (gateAngle u) ^ 2 - Real.sin (gateAngle (u / 2)) ^ 2 := by
  by_cases h : 1 ≤ u
  · rw [gateProfile, gateAngle_high h, Real.sin_pi_div_two, one_mul, one_pow]
    nlinarith [Real.sin_sq_add_cos_sq (gateAngle (u / 2))]
  · have hl : u / 2 ≤ 1 / 2 := by linarith [lt_of_not_ge h]
    simp [gateProfile, gateAngle_zero hl]

/-- All gates above the floor are dilates of the same compact smooth profile. -/
def dyadicGate (floor j : ℕ) (u : ℝ) : ℝ :=
  if floor ≤ j then gateProfile (u / r j) else 0

/-- The omitted low energies use the complementary factor of the same transition. -/
def dyadicLowGate (floor : ℕ) (u : ℝ) : ℝ :=
  Real.cos (gateAngle (u / r floor))

private theorem dyadicRadius_pos (j : ℕ) : 0 < r j := by
  unfold r
  positivity

private theorem dyadicRadius_succ (j : ℕ) : r (j + 1) = 2 * r j := by
  rw [r, pow_succ, ← r, mul_comm]

theorem dyadicGate_support (floor j : ℕ) :
    (∀ n : ℕ, ContDiff ℝ n (dyadicGate floor j)) ∧
    tsupport (dyadicGate floor j) ⊆ Icc (r j / 2) (2 * r j) ∧
    ∀ u, 0 ≤ dyadicGate floor j u := by
  by_cases hj : floor ≤ j
  · have he : dyadicGate floor j = fun u => gateProfile (u / r j) := by
      ext u
      simp [dyadicGate, hj]
    rw [he]
    refine ⟨fun n => (gateProfile_smooth.comp (contDiff_id.div_const (r j))).of_le (by simp),
      closure_minimal ?_ isClosed_Icc, fun u => gateProfile_nonneg _⟩
    intro u hu
    change gateProfile (u / r j) ≠ 0 at hu
    have hr := dyadicRadius_pos j
    constructor
    · by_contra! h
      exact hu (gateProfile_zero_low ((div_le_iff₀ hr).2 (by linarith)))
    · by_contra! h
      exact hu (gateProfile_zero_high ((le_div_iff₀ hr).2 h.le))
  · have he : dyadicGate floor j = 0 := by ext u; simp [dyadicGate, hj]
    rw [he]
    refine ⟨fun n => ?_, by simp, by simp⟩
    simpa only [Pi.zero_def] using (contDiff_const (c := (0 : ℝ)))

private theorem dyadicGate_hasSum_shift (floor : ℕ) (u : ℝ) :
    HasSum (fun j => dyadicGate floor (j + floor) u ^ 2) (1 - dyadicLowGate floor u ^ 2) := by
  let b (j : ℕ) := Real.sin (gateAngle (u / r (j + floor))) ^ 2
  have hdiff (j : ℕ) : dyadicGate floor (j + floor) u ^ 2 = b j - b (j + 1) := by
    rw [dyadicGate, ite_eq_left (Nat.le_add_left _ _), gateProfile_sq]
    simp only [b, show j + 1 + floor = j + floor + 1 by omega, dyadicRadius_succ]
    rw [div_div, mul_comm (r (j + floor))]
  have hpow : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hsmall : ∀ᶠ j in atTop, b j = 0 := by
    filter_upwards [(hpow.comp (tendsto_add_atTop_nat floor)).eventually
      (eventually_gt_atTop (2 * u))] with j hj
    have hr := dyadicRadius_pos (j + floor)
    change 2 * u < r (j + floor) at hj
    dsimp [b]
    rw [gateAngle_zero ((div_le_iff₀ hr).2 (by linarith)), Real.sin_zero, zero_pow (by decide)]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => sq_nonneg _) _).2
  have he : ∀ᶠ N in atTop, (∑ j ∈ Finset.range N, dyadicGate floor (j + floor) u ^ 2) =
      1 - dyadicLowGate floor u ^ 2 := by
    filter_upwards [hsmall] with N hN
    simp_rw [hdiff]
    rw [Finset.sum_range_sub', hN, sub_zero]
    simp only [b, zero_add, dyadicLowGate]
    nlinarith [Real.sin_sq_add_cos_sq (gateAngle (u / r floor))]
  exact tendsto_const_nhds.congr' <| he.mono fun _ h => h.symm

/-- The shifted square sum and the low-energy switch are exactly the
fields required by the common schedule. -/
theorem dyadicGate_unit (floor : ℕ) (u : ℝ) (hu : 2 * r floor ≤ u) :
    HasSum (fun j => dyadicGate floor (j + floor) u ^ 2) 1 := by
  have hz : dyadicLowGate floor u = 0 := by
    rw [dyadicLowGate, gateAngle_high, Real.cos_pi_div_two]
    apply (le_div_iff₀ (dyadicRadius_pos _)).2
    linarith [dyadicRadius_pos floor]
  simpa [hz] using dyadicGate_hasSum_shift floor u

theorem dyadicGate_inactive (floor : ℕ) :
    (∀ j < floor, dyadicGate floor j = 0) ∧
    (∀ n : ℕ, ContDiff ℝ n (dyadicLowGate floor)) ∧
    (∀ u ≤ r floor / 2, dyadicLowGate floor u = 1) ∧
    (∀ u ≥ 2 * r floor, dyadicLowGate floor u = 0) ∧
    ∀ u ≥ 0, HasSum (fun j => dyadicGate floor j u ^ 2) (1 - dyadicLowGate floor u ^ 2) := by
  refine ⟨fun j hj => by ext u; simp [dyadicGate, Nat.not_le.mpr hj],
    fun n => (gateAngle_smooth.comp (contDiff_id.div_const (r floor))).cos.of_le (by simp), ?_, ?_, ?_⟩
  · intro u hu
    rw [dyadicLowGate, gateAngle_zero ((div_le_iff₀ (dyadicRadius_pos _)).2
      (by linarith)), Real.cos_zero]
  · intro u hu
    rw [dyadicLowGate, gateAngle_high, Real.cos_pi_div_two]
    apply (le_div_iff₀ (dyadicRadius_pos _)).2
    linarith [dyadicRadius_pos floor]
  · intro u _
    have hSum : ∑ j ∈ Finset.range floor, dyadicGate floor j u ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [dyadicGate, Nat.not_le.mpr (Finset.mem_range.mp hj)]
    apply (hasSum_nat_add_iff' floor).mp
    simpa only [hSum, sub_zero] using dyadicGate_hasSum_shift floor u

/-- Fix the explicit partition before constructing the fitted clock. -/
def withDyadicGates (s : Schedule) : Schedule where
  __ := s
  χ := dyadicGate s.floor
  support := dyadicGate_support s.floor
  unit := dyadicGate_unit s.floor
  lowχ := dyadicLowGate s.floor
  inactive := dyadicGate_inactive s.floor

/-- One derivative constant serves every floor and dyadic radius. -/
theorem dyadicGate_deriv_sq_le :
    ∃ C ≥ (0 : ℝ), ∀ floor j u,
      |deriv (fun t => dyadicGate floor j t ^ 2) u| ≤ C / r j := by
  let P : ℝ → ℝ := fun u => gateProfile u ^ 2
  have hP : ContDiff ℝ 2 P := (gateProfile_smooth.pow 2).of_le (by simp)
  have hs : tsupport P ⊆ Icc (1 / 2) 2 := by
    apply closure_minimal _ isClosed_Icc
    intro u hu
    change P u ≠ 0 at hu
    constructor
    · by_contra! h
      exact hu (by simp [P, gateProfile_zero_low h.le])
    · by_contra! h
      exact hu (by simp [P, gateProfile_zero_high h.le])
  have hc : HasCompactSupport P :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨C, hC⟩ := hc.deriv.exists_bound_of_continuous (hP.continuous_deriv (by decide))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun floor j u => ?_⟩
  by_cases hj : floor ≤ j
  · have he : (fun t => dyadicGate floor j t ^ 2) = fun t => P (t / r j) := by
      funext t
      simp [dyadicGate, P, hj]
    have hi : HasDerivAt (fun t : ℝ => t / r j) (1 / r j) u := (hasDerivAt_id u).div_const _
    rw [he]
    change |deriv (P ∘ fun t => t / r j) u| ≤ C / r j
    rw [((hP.differentiable (by decide) _).hasDerivAt.comp u hi).deriv,
      abs_mul, abs_of_nonneg (div_nonneg zero_le_one (dyadicRadius_pos j).le)]
    simpa only [div_eq_mul_inv, one_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (hC (u / r j)) (inv_nonneg.mpr (dyadicRadius_pos j).le)
  · have he : (fun t => dyadicGate floor j t ^ 2) = fun _ => 0 := by
      funext t
      simp [dyadicGate, hj]
    rw [he, deriv_const, abs_zero]
    exact div_nonneg ((norm_nonneg _).trans (hC 0)) (dyadicRadius_pos j).le

private theorem dyadicGate_nonzero_bounds {floor j : ℕ} {u : ℝ}
    (h : dyadicGate floor j u ≠ 0) : r j / 2 < u ∧ u < 2 * r j := by
  have hj : floor ≤ j := by by_contra! hn; simp [dyadicGate, hn.not_ge] at h
  rw [dyadicGate, ite_eq_left hj] at h
  have hr := dyadicRadius_pos j
  constructor
  · by_contra! hn
    exact h (gateProfile_zero_low ((div_le_iff₀ hr).2 (by linarith)))
  · by_contra! hn
    exact h (gateProfile_zero_high ((le_div_iff₀ hr).2 hn))

private theorem dyadicGate_deriv_sq_zero {floor j : ℕ} {u : ℝ}
    (h : dyadicGate floor j u = 0) :
    deriv (fun t => dyadicGate floor j t ^ 2) u = 0 := by
  have hd : DifferentiableAt ℝ (dyadicGate floor j) u :=
    ((dyadicGate_support floor j).1 1).differentiable (by decide) u
  change deriv (dyadicGate floor j ^ 2) u = 0
  rw [(hd.hasDerivAt.pow 2).deriv, h]
  norm_num

/-- The total variation at a positive energy is of inverse-energy
order. At most two adjacent gates contribute, including at dyadic joins. -/
theorem dyadicGate_deriv_sq_sum_le :
    ∃ C ≥ (0 : ℝ), ∀ floor u, 0 < u →
      (∑' j, |deriv (fun t => dyadicGate floor j t ^ 2) u|) ≤ C / u := by
  classical
  obtain ⟨D, hD, hDeriv⟩ := dyadicGate_deriv_sq_le
  refine ⟨4 * D, by positivity, fun floor u hu => ?_⟩
  by_cases hn : ∃ j, dyadicGate floor j u ≠ 0
  · let k := Nat.find hn
    have hk := dyadicGate_nonzero_bounds (Nat.find_spec hn)
    have hmono : Monotone r := pow_right_mono₀ (by norm_num)
    have hzeros : ∀ j ∉ ({k, k + 1} : Finset ℕ), dyadicGate floor j u = 0 := by
      intro j hj
      by_contra h
      have hkj : k ≤ j := Nat.find_min' hn h
      have hgap : k + 2 ≤ j := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        omega
      have hlarge := hmono hgap
      rw [show r (k + 2) = 4 * r k by rw [r, pow_add, ← r]; ring] at hlarge
      have hl := (dyadicGate_nonzero_bounds h).1
      linarith [hk.2]
    have hK : D / r k ≤ 2 * D / u := by
      apply (div_le_div_iff₀ (dyadicRadius_pos k) hu).2
      linarith [mul_le_mul_of_nonneg_left hk.2.le hD]
    have hK₁ : D / r (k + 1) ≤ 2 * D / u :=
      (div_le_div_of_nonneg_left hD (dyadicRadius_pos k) (hmono (Nat.le_succ k))).trans hK
    rw [tsum_eq_sum (s := {k, k + 1}) (fun j hj => by rw [dyadicGate_deriv_sq_zero (hzeros j hj), abs_zero]),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    exact (add_le_add ((hDeriv floor k u).trans hK) ((hDeriv floor (k + 1) u).trans hK₁)).trans_eq
      (by ring)
  · have hz (j : ℕ) : dyadicGate floor j u = 0 := by simpa using not_exists.mp hn j
    simp only [dyadicGate_deriv_sq_zero (hz _), abs_zero, tsum_zero]
    exact div_nonneg (by positivity) hu.le

end QG.Scalar.Integration
