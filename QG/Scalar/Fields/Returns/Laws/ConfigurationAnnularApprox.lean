import QG.Scalar.Fields.Returns.Laws.ShortClosedPulse
import QG.Scalar.Geometry.Dirichlet.AuxSobolev
import QG.Boson.Annulus.InverseSlice
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Annular real configuration approximants for the canonical quadratic force. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Classical ComplexConjugate ContDiff ENNReal SchwartzMap Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.Labels QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private def innerAnnularBump (n : ℕ) : ContDiffBump (0 : Space3) :=
  ⟨(sobolevRadius n)⁻¹ / 2, (sobolevRadius n)⁻¹,
    by positivity [sobolevRadius_pos n], by linarith [inv_pos.mpr (sobolevRadius_pos n)]⟩

private def pulseCutoff (n : ℕ) (k : Space3) : ℝ :=
  sobolevCutoff n k * (1 - innerAnnularBump n k)

private theorem pulseCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (pulseCutoff n) :=
  (sobolevCutoff n).contDiff.mul (contDiff_const.sub (innerAnnularBump n).contDiff)

private theorem pulseCutoff_bounds (n : ℕ) (k : Space3) : pulseCutoff n k ∈ Icc 0 1 := by
  have hlo : 0 ≤ 1 - innerAnnularBump n k := sub_nonneg.mpr (innerAnnularBump n).le_one
  have hhi : 1 - innerAnnularBump n k ≤ 1 := sub_le_self _ (innerAnnularBump n).nonneg
  exact ⟨mul_nonneg (sobolevCutoff n).nonneg hlo,
    (mul_le_mul_of_nonneg_left hhi (sobolevCutoff n).nonneg).trans
      (by simpa only [mul_one] using (sobolevCutoff n).le_one (x := k))⟩

private theorem pulseCutoff_zero_below (n : ℕ) {k : Space3}
    (h : ‖k‖ ≤ (sobolevRadius n)⁻¹ / 2) : pulseCutoff n k = 0 := by
  have hB : k ∈ closedBall (0 : Space3) (innerAnnularBump n).rIn := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  simp [pulseCutoff, (innerAnnularBump n).one_of_mem_closedBall hB]

private theorem pulseCutoff_zero_above (n : ℕ) {k : Space3}
    (h : 2 * sobolevRadius n ≤ ‖k‖) : pulseCutoff n k = 0 := by
  have hB : (sobolevCutoff n).rOut ≤ dist k (0 : Space3) := by rwa [dist_zero_right]
  simp [pulseCutoff, (sobolevCutoff n).zero_of_le_dist hB]

private theorem pulseCutoff_eventually_one {k : Space3} (hk : k ≠ 0) :
    ∀ᶠ n : ℕ in atTop, pulseCutoff n k = 1 := by
  filter_upwards [sobolevRadius_tendsto.eventually_ge_atTop (max ‖k‖ ‖k‖⁻¹)] with n hn
  have hB : k ∈ closedBall (0 : Space3) (sobolevCutoff n).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_left _ _).trans hn
  have hI : (innerAnnularBump n).rOut ≤ dist k (0 : Space3) := by
    rw [dist_zero_right]
    change (sobolevRadius n)⁻¹ ≤ ‖k‖
    have h := inv_le_inv₀ (sobolevRadius_pos n) (inv_pos.mpr (norm_pos_iff.mpr hk))
      |>.mpr ((le_max_right _ _).trans hn)
    simpa only [inv_inv] using h
  simp [pulseCutoff, (sobolevCutoff n).one_of_mem_closedBall hB,
    (innerAnnularBump n).zero_of_le_dist hI]

private theorem exists_cutoff_config (n : ℕ) (a : Slice) :
    ∃ b : Slice, ∀ k, fourierSlice b k = (pulseCutoff n k : ℂ) • fourierSlice a k := by
  let p (i : Component) (k : Space3) : ℂ := (pulseCutoff n k : ℂ) * transformSchwartz (sliceComponent i a) k
  have hs (i : Component) : ContDiff ℝ ∞ (p i) :=
    (Complex.ofRealCLM.contDiff.comp (pulseCutoff_smooth n)).mul (transformSchwartz (sliceComponent i a)).smooth'
  have hc (i : Component) : HasCompactSupport (p i) := by
    apply (isCompact_closedBall (0 : Space3) (2 * sobolevRadius n)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hk (by simp [p, pulseCutoff_zero_above n h.le])
  let b (i : Component) := (hc i).toSchwartzMap (hs i)
  have hbe (k : Space3) : (fun i => b i k) = (pulseCutoff n k : ℂ) • fourierSlice a k := by
    funext i
    change (pulseCutoff n k : ℂ) * transformSchwartz (sliceComponent i a) k =
      (pulseCutoff n k : ℂ) * fourierSlice a k i
    rw [fourierSlice_component]
  have hbScreen (k : Space3) : Screen k (fun i => b i k) := by
    rw [hbe]
    exact screen_smul _ (fourierSlice_screen a k)
  have hbReal (i : Component) (k : Space3) : conj (b i (-k)) = b i k := by
    have hk := congrFun (congrFun (fourierSlice_mate a) k) i
    change conj (fourierSlice a (-k) i) = fourierSlice a k i at hk
    change conj ((pulseCutoff n (-k) : ℂ) * transformSchwartz (sliceComponent i a) (-k)) =
      (pulseCutoff n k : ℂ) * transformSchwartz (sliceComponent i a) k
    rw [← fourierSlice_component, ← fourierSlice_component, map_mul, Complex.conj_ofReal, hk]
    rw [show pulseCutoff n (-k) = pulseCutoff n k by
      unfold pulseCutoff
      rw [(sobolevCutoff n).neg k, (innerAnnularBump n).neg k]]
  obtain ⟨g, hg⟩ := Boson.Annulus.fourierSlice_preimage b hbScreen hbReal
  exact ⟨g, fun k => (funext (hg k)).trans (hbe k)⟩

private theorem configKick_cutoff {c : Constants} {a b : Slice} {n : ℕ}
    (hg : ∀ k, fourierSlice b k = (pulseCutoff n k : ℂ) • fourierSlice a k) (k : Space3) :
    amplitude c.hbar (b,0) k = (pulseCutoff n k : ℂ) • amplitude c.hbar (a,0) k := by
  funext i
  have hz : fourierSlice 0 k i = 0 := by
    rw [fourierSlice_component, map_zero, map_zero]
    rfl
  simp only [amplitude, hz, hg, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
  ring

private theorem configKick_annular {c : Constants} {a b : Slice} {n : ℕ}
    (hg : ∀ k, fourierSlice b k = (pulseCutoff n k : ℂ) • fourierSlice a k) :
    Annular (amplitude c.hbar (b,0)) := by
  let r := (sobolevRadius n)⁻¹ / 2
  let R := 2 * sobolevRadius n
  have hr : 0 < r := by dsimp [r]; positivity [sobolevRadius_pos n]
  have hR : r < R := by
    have h₁ : 1 ≤ sobolevRadius n := by simp [sobolevRadius]
    have h₂ := inv_le_one_of_one_le₀ h₁
    dsimp only [r, R]
    linarith
  have hzero (k : Space3) (hk : ‖k‖ ∉ Icc r R) :
      amplitude c.hbar (b,0) k = 0 := by
    rw [configKick_cutoff hg k]
    have hχ : pulseCutoff n k = 0 := by
      rcases not_and_or.mp hk with hk | hk
      · exact pulseCutoff_zero_below n (le_of_lt (not_le.mp hk))
      · exact pulseCutoff_zero_above n (le_of_lt (not_le.mp hk))
    simp [hχ]
  refine ⟨amplitude_valid c.quantum _, ?_, r, R, hr, hR, hzero⟩
  intro i m
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : Space3)‖ < r by simpa)] with k hk
    exact congrFun (hzero k (fun h => (not_le_of_gt hk) h.1)) i
  · have hz (l : Space3) : fourierSlice 0 l i = 0 := by
      rw [fourierSlice_component, map_zero, map_zero]
      rfl
    simp only [amplitude, hz, mul_zero, add_zero, fourierSlice_component]
    have hnorm := contDiffAt_norm (𝕜 := ℝ) (n := (m : ℕ∞)) hk
    have harg := (contDiffAt_const (c := 2 * c.hbar)).mul hnorm
    have hpos := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) c.quantum)
      (norm_pos_iff.mpr hk)
    have hroot := harg.sqrt hpos.ne'
    have hrootC : ContDiffAt ℝ m (fun l : Space3 => (Real.sqrt (2 * c.hbar * ‖l‖) : ℂ)) k :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp k hroot
    have hnum : ContDiffAt ℝ m
        (fun l : Space3 => (‖l‖ : ℂ) * transformSchwartz (sliceComponent i b) l) k :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp k hnorm).mul
        ((transformSchwartz (sliceComponent i b)).smooth m).contDiffAt
    simpa only [div_eq_mul_inv] using hnum.mul
      (hrootC.fun_inv (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'))

private theorem configCutoff_coordinates_tendsto (c : Constants) (a : Slice) (b : ℕ → Slice)
    (hg : ∀ n k, fourierSlice (b n) k = (pulseCutoff n k : ℂ) • fourierSlice a k) :
    Tendsto (fun n => coordinates 2 (energyData c (b n,0))) atTop
      (𝓝 (coordinates 2 (energyData c (a,0)))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  let y := energyData c (a,0)
  let u (n : ℕ) := energyData c (b n,0)
  let F (k : Space3) := xWeight 2 y k i
  let U (n : ℕ) (k : Space3) := xWeight 2 (u n) k i
  have hF : MemLp F 2 volume := (Canonical.CarrierLabels.smoothLabels c (a,0) 2).1 i
  have hU (n : ℕ) : MemLp (U n) 2 volume :=
    (Canonical.CarrierLabels.smoothLabels c (b n,0) 2).1 i
  have hC (n : ℕ) : coordinates 2 (u n) i = (hU n).toLp (U n) := dite_eq_left (hU n)
  have hCf : coordinates 2 y i = hF.toLp F := dite_eq_left hF
  change Tendsto (fun n => coordinates 2 (u n) i) atTop (𝓝 (coordinates 2 y i))
  simp only [hC, hCf]
  apply tendsto_iff_dist_tendsto_zero.mpr
  let D (n : ℕ) (k : Space3) : ℝ := ‖U n k - F k‖ ^ 2
  have hI : Integrable (fun k => ‖F k‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hF.integrable_norm_rpow (by norm_num) (by norm_num)
  have hUeq (n : ℕ) (k : Space3) : U n k = (pulseCutoff n k : ℂ) * F k := by
    simp only [U, F, y, u, xWeight, energyData, toEnergy, weightedAmp, configKick_cutoff (hg n),
      Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hlim : Tendsto (fun n => ∫ k, D n k) atTop (𝓝 (0 : ℝ)) := by
    rw [← integral_zero]
    refine tendsto_integral_of_dominated_convergence (fun k => ‖F k‖ ^ 2) ?_ hI ?_ ?_
    · intro n
      exact ((hU n).aestronglyMeasurable.sub hF.aestronglyMeasurable).norm.pow _
    · intro n
      filter_upwards with k
      change ‖‖U n k - F k‖ ^ (2 : ℕ)‖ ≤ ‖F k‖ ^ 2
      have hsub : U n k - F k = ((pulseCutoff n k - 1 : ℝ) : ℂ) * F k := by
        rw [hUeq, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hsub, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (pulseCutoff_bounds n k).2)]
      have hχ := (pulseCutoff_bounds n k).1
      apply pow_le_pow_left₀ (mul_nonneg (by linarith [(pulseCutoff_bounds n k).2]) (norm_nonneg (F k)))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show -(pulseCutoff n k - 1) ≤ 1 by linarith)
        (norm_nonneg (F k))
    · filter_upwards [show ∀ᵐ k : Space3 ∂volume, k ≠ 0 from ae_iff.mpr (by simp)] with k hk
      refine tendsto_const_nhds.congr' ((pulseCutoff_eventually_one hk).mono fun n hn => ?_)
      simp [D, hUeq, hn]
  have hroot := (Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by norm_num))).tendsto.comp hlim
  have hroot' : Tendsto (fun n => (∫ k, D n k) ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] using hroot
  refine hroot'.congr fun n => ?_
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  change _ = lpNorm (U n - F) 2 volume
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    ((hU n).sub hF).aestronglyMeasurable]
  simp only [D, ENNReal.toReal_ofNat, Real.rpow_ofNat, Pi.sub_apply]

/-- Any real configuration has annular approximants that preserve pure scalar data
in the order-two coordinates and in the physical order-zero quadratic force. -/
theorem configurationKick_annular_approx {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (a : Slice) :
    ∃ b : ℕ → Slice, (∀ n, Annular (amplitude c.hbar (b n,0))) ∧
      (a.1 = 0 → ∀ n, ScalarOnly (amplitude c.hbar (b n,0))) ∧
      Tendsto (fun n => coordinates 2 (energyData c (b n,0))) atTop
        (𝓝 (coordinates 2 (energyData c (a,0)))) ∧
      Tendsto (fun n => initialClosingForce B (b n,0)) atTop
        (𝓝 (initialClosingForce B (a,0))) := by
  choose b hb using fun n => exists_cutoff_config n a
  have hlim := configCutoff_coordinates_tendsto c a b hb
  refine ⟨b, fun n => configKick_annular (hb n), ?_, hlim, ?_⟩
  · intro ha n
    filter_upwards with k
    intro i j
    rw [configKick_cutoff (hb n) k]
    have hzero : transform 0 k = 0 := by simp [transform]
    rcases a with ⟨q,f⟩
    change q = 0 at ha
    subst q
    simp [Pi.smul_apply, tt, amplitude, fourierSlice, hzero]
  · obtain ⟨G, hG, hGeq, _⟩ := vacuum_gradient_extension B
    let A (p : Phase) := (2 : ℝ)⁻¹ • flightSpeed 0 (vacuumGradientSecond G p)
    have hA : Continuous A := by
      unfold A vacuumGradientSecond
      fun_prop
    have hEq (z : Label) : A (coordinates 2 (energyData c z)) = initialClosingForce B z := by
      simp only [A, initialClosingForce, vacuumGradientSecond_eq_ray B hG hGeq
        (Canonical.CarrierLabels.smoothLabels c z 2)]
    simpa only [Function.comp_def, hEq] using hA.continuousAt.tendsto.comp hlim

end QG.Scalar.Fields
