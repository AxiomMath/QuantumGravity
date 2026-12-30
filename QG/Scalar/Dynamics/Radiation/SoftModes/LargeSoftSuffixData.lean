import QG.Scalar.Dynamics.Radiation.Counting.LargeRawMoments
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardJoin

/-! Uniform label and stage prices along the lower RMS filter. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition Fields QG.Spectral
open QG.Scalar.Geometry (xNorm_smul xNorm_nonneg xNorm_add_le)
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {d : History}
    {L b : ℕ → ℝ} {y grad : ℕ → Amp} {r : Amp} {F : ℝ → Amp → ℝ}

/-- For nonzero strength the fitted displacement uses the original unnormalized endpoint. -/
theorem fittedDisplacement_eq_soft (S : Sectors x.H) {u t : ℝ} (ht : t ≠ 0) (a : Amp) :
    fittedDisplacement (x := x) S u t a =
      (S.displacement (u • toAmp c a)).trans (S.scaling u) := by
  unfold fittedDisplacement
  rw [toAmp_smul_eq, smul_smul, mul_inv_cancel_right₀ (pow_ne_zero 2 ht)]

private theorem softSuffix_label_bound (hEnd : FittedEndpoint e d L b y grad F)
    (hsmall : SmallSignal L b) (hr : Canonical.ReturnWave e d r) (j : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm j (y n) ≤ b n ^ 2 * M := by
  let M := 1 + xNorm j (toEnergy c r)
  refine ⟨M, by dsimp [M]; positivity [xNorm_nonneg j (toEnergy c r)], ?_⟩
  filter_upwards [(hEnd.1.limits hr hsmall.2).2 j |>.eventually_lt_const zero_lt_one,
    hsmall.2.eventually self_mem_nhdsWithin] with n hConv hb
  have hb' : b n ≠ 0 := hb
  let a := (b n ^ 2)⁻¹ • y n
  have hA : xNorm j a ≤ M := by
    have h := xNorm_add_le (hEnd.1.difference hr j n) (hr.2.1 j)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add hConv.le le_rfl)
  have hEq : (b n ^ 2) • a = y n := by
    dsimp only [a]
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hb'), one_smul]
  rw [← hEq, xNorm_smul _ (hEnd.1.smooth n j), abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hA (sq_nonneg _)

/-- Each fixed ordinary endpoint weight has a bound over the entire sequence. -/
theorem softSuffix_label_bounds (hEnd : FittedEndpoint e d L b y grad F)
    (hsmall : SmallSignal L b) (hr : Canonical.ReturnWave e d r) :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ ∀ j n, xNorm j (y n) ≤ M j := by
  have h : ∀ j, ∃ B ≥ (0 : ℝ), ∀ n, xNorm j (y n) ≤ B := by
    intro j
    obtain ⟨M,hM,hBound⟩ := softSuffix_label_bound hEnd hsmall hr j
    have hB : ∀ᶠ n in atTop, |b n| < 1 :=
      ((tendsto_nhds_of_tendsto_nhdsWithin hsmall.2).abs).eventually_lt_const (by norm_num)
    have hEventually : ∀ᶠ n in atTop, xNorm j (y n) ≤ M := by
      filter_upwards [hBound,hB] with n hn hBn
      have hSquare : b n ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (b n)]
      exact hn.trans (mul_le_of_le_one_left hM hSquare)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hEventually
    let B := M + ∑ n ∈ Finset.range N, xNorm j (y n)
    have hNonneg : ∀ n, 0 ≤ xNorm j (y n) := fun n => xNorm_nonneg j (y n)
    have hSum : 0 ≤ ∑ n ∈ Finset.range N, xNorm j (y n) :=
      Finset.sum_nonneg (fun n _ => hNonneg n)
    refine ⟨B, add_nonneg hM hSum, fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (le_add_of_nonneg_right hSum)
    · exact (Finset.single_le_sum (fun i _ => hNonneg i)
        (Finset.mem_range.mpr (lt_of_not_ge hn))).trans (le_add_of_nonneg_left hM)
  choose M hM hCases using h
  exact ⟨M,hM,hCases⟩

/-- The (L^{-1/8}) strength cap makes the original stage test eventually true
for every fixed positive numerator. -/
theorem softSuffix_stage (W : Canonical.RadialDelay.Windows) {ε : ℝ} (hε : 0 < ε)
    (hEnd : FittedEndpoint e d L b y grad F) (hsmall : SmallSignal L b)
    (hr : Canonical.ReturnWave e d r) :
    ∀ᶠ n in atTop ⊓ 𝓟 {n | |b n| ≤ L n ^ (-(1/8:ℝ))},
      xNorm 1 (y n)^2 * (1+(W.stage (L n^5):ℝ)) ≤ ε := by
  obtain ⟨M,hM,hBound⟩ := softSuffix_label_bound hEnd hsmall hr 1
  have hSmall : ∀ᶠ n in atTop ⊓ 𝓟 {n | |b n| ≤ L n ^ (-(1/8:ℝ))},
      |b n| ≤ L n ^ (-(1/8:ℝ)) := by
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun _ h => h
  have hStage := hsmall.1.eventually (softGuard_stage_lower W hε)
  have hLarge := (tendsto_rpow_atTop (show 0 < (7/20:ℝ) by norm_num)).comp hsmall.1
  filter_upwards [hSmall,hBound.filter_mono inf_le_left,hStage.filter_mono inf_le_left,
    (hsmall.1.eventually_ge_atTop 1).filter_mono inf_le_left,
    (hLarge.eventually_ge_atTop (M^2)).filter_mono inf_le_left]
    with n hSmall hBound hStage hL hLarge
  have hL₀ := zero_lt_one.trans_le hL
  have hB : b n ^ 4 ≤ L n ^ (-(1/2:ℝ)) := by
    rw [show b n ^ 4 = |b n| ^ 4 from calc
      _ = (b n ^ 2)^2 := by ring
      _ = (|b n| ^ 2)^2 := by rw [sq_abs]
      _ = _ := by ring]
    refine (pow_le_pow_left₀ (abs_nonneg (b n)) hSmall 4).trans_eq ?_
    rw [← Real.rpow_mul_natCast hL₀.le]
    norm_num
  apply (le_div_iff₀ (show 0 < 1+(W.stage (L n^5):ℝ) by positivity)).mp
  calc
    _ ≤ (b n ^ 2 * M)^2 := pow_le_pow_left₀ (xNorm_nonneg 1 (y n)) hBound 2
    _ = b n ^ 4 * M^2 := by ring
    _ ≤ L n ^ (-(1/2:ℝ)) * L n ^ (7/20:ℝ) :=
      mul_le_mul hB hLarge (sq_nonneg _) (Real.rpow_nonneg hL₀.le _)
    _ = L n ^ (-3/20:ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
    _ ≤ _ := hStage

end QG.Scalar.Dynamics.Radiation
