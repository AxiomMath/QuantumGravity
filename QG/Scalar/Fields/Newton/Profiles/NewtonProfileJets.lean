import QG.Scalar.Fields.Newton.Profiles.NewtonColourCut
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Univariate jets of the occupation factors in the displaced Newton profile. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The logarithmic factor, obtained by setting the affine argument to zero. -/
def newtonColourLogFactor (δ a j q : ℝ) : ℝ := newtonColourCut δ a j q 0

/-- The affine factor is independent of the logarithmic charge scale. -/
def newtonColourAffineFactor (δ j y : ℝ) : ℝ := newtonColourCut δ 0 j 0 y

private def logTransition (t : ℝ) : ℝ :=
  Real.cos ((Real.pi / 2) *
    Real.smoothTransition (2 * Real.smoothTransition (4 * t + 2) - 1 / 2))

private def affineTransition (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 / 3 * t - 1 / 3)

private def logArgument (δ a j q : ℝ) : ℝ := Real.log (a * q / δ ^ 2) / Real.log j

private theorem logFactor_eq (δ a j q : ℝ) :
    newtonColourLogFactor δ a j q = if q = 0 then 1 else logTransition (logArgument δ a j q) := by
  have h : Real.smoothTransition (- (1 / 3 : ℝ)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp only [newtonColourLogFactor, newtonColourCut, logTransition, logArgument, mul_zero,
    zero_div, zero_sub, h, sub_zero, mul_one]

private theorem affineFactor_eq (δ j : ℝ) :
    newtonColourAffineFactor δ j = affineTransition ∘ fun y => j ^ (1 / 64 : ℝ) / δ ^ 2 * y := by
  funext y
  simp only [newtonColourAffineFactor, newtonColourCut, ite_true, one_mul, Function.comp_apply,
    affineTransition]
  rw [mul_div_right_comm]

/-- The two univariate factors multiply to the original profile for all real arguments. -/
theorem newtonColourCut_factor (δ a j q y : ℝ) :
    newtonColourCut δ a j q y =
      newtonColourLogFactor δ a j q * newtonColourAffineFactor δ j y := by
  rw [logFactor_eq, affineFactor_eq]
  change _ = (if q = 0 then 1 else logTransition (logArgument δ a j q)) *
    affineTransition (j ^ (1 / 64 : ℝ) / δ ^ 2 * y)
  have hs : j ^ (1 / 64 : ℝ) / δ ^ 2 * y = j ^ (1 / 64 : ℝ) * y / δ ^ 2 := by ring
  rw [hs]
  rfl

private theorem logTransition_smooth : ContDiff ℝ ∞ logTransition := by
  have h₀ : ContDiff ℝ ∞ (fun t : ℝ => 4 * t + 2) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have h₁ := Real.smoothTransition.contDiff.comp h₀
  have h₂ : ContDiff ℝ ∞ (fun t : ℝ => 2 * Real.smoothTransition (4 * t + 2) - 1/2) :=
    (contDiff_const.mul h₁).sub contDiff_const
  exact Real.contDiff_cos.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp h₂))

private theorem affineTransition_smooth : ContDiff ℝ ∞ affineTransition :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

private theorem logTransition_left {t : ℝ} (ht : t ≤ -1/2) : logTransition t = 1 := by
  have hInner : 4 * t + 2 ≤ 0 := by linarith
  have hOuter : 2 * (0 : ℝ) - 1/2 ≤ 0 := by norm_num
  rw [logTransition, Real.smoothTransition.zero_of_nonpos hInner,
    Real.smoothTransition.zero_of_nonpos hOuter, mul_zero, Real.cos_zero]

private theorem logTransition_right {t : ℝ} (ht : -1/4 ≤ t) : logTransition t = 0 := by
  have hInner : 1 ≤ 4 * t + 2 := by linarith
  have hOuter : 1 ≤ 2 * (1 : ℝ) - 1/2 := by norm_num
  rw [logTransition, Real.smoothTransition.one_of_one_le hInner,
    Real.smoothTransition.one_of_one_le hOuter, mul_one, Real.cos_pi_div_two]

private theorem affineTransition_left {t : ℝ} (ht : t ≤ 1/4) : affineTransition t = 1 := by
  rw [affineTransition, Real.smoothTransition.zero_of_nonpos (show 4/3 * t - 1/3 ≤ 0 by linarith),
    sub_zero]

private theorem affineTransition_right {t : ℝ} (ht : 1 ≤ t) : affineTransition t = 0 := by
  rw [affineTransition, Real.smoothTransition.one_of_one_le (show 1 ≤ 4/3 * t - 1/3 by linarith),
    sub_self]

private theorem plateau_jets (N : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {l r : ℝ} (hlr : l ≤ r)
    (hLeft : ∀ ⦃x⦄, x ≤ l → f x = 1) (hRight : ∀ ⦃x⦄, r ≤ x → f x = 0) :
    ∃ C ≥ (1 : ℝ), ∀ n ≤ N, ∀ x, ‖iteratedDeriv n f x‖ ≤ C := by
  have bound (n : ℕ) : ∃ M ≥ (1 : ℝ), ∀ x, ‖iteratedDeriv n f x‖ ≤ M := by
    have hc : Continuous (iteratedDeriv n f) := hf.continuous_iteratedDeriv n (by simp)
    obtain ⟨u, hu, hMax⟩ := isCompact_Icc.exists_isMaxOn
      (f := fun x => ‖iteratedDeriv n f x‖) (nonempty_Icc.mpr hlr) hc.norm.continuousOn
    refine ⟨max 1 ‖iteratedDeriv n f u‖, le_max_left .., fun x => ?_⟩
    by_cases hx : x ∈ Icc l r
    · exact (hMax hx).trans (le_max_right ..)
    · have hOutside : x < l ∨ r < x := by
        simpa only [mem_Icc, not_and_or, not_le] using hx
      have hConst : ∃ v : ℝ, ‖v‖ ≤ 1 ∧ f =ᶠ[𝓝 x] fun _ => v := by
        rcases hOutside with h | h
        · refine ⟨1, by simp, ?_⟩
          filter_upwards [Iio_mem_nhds h] with z hz
          exact hLeft hz.le
        · refine ⟨0, by simp, ?_⟩
          filter_upwards [Ioi_mem_nhds h] with z hz
          exact hRight hz.le
      obtain ⟨v, hv, he⟩ := hConst
      apply le_trans _ (le_max_left ..)
      rw [he.iteratedDeriv_eq]
      cases n with
      | zero => exact hv
      | succ n => simp [iteratedDeriv_const]
  choose M hM hBound using bound
  let C := ∑ n ∈ Finset.range (N+1), M n
  have hLe (n : ℕ) (hn : n ≤ N) : M n ≤ C :=
    Finset.single_le_sum (fun k _ => zero_le_one.trans (hM k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact ⟨C, (hM 0).trans (hLe 0 (Nat.zero_le N)), fun n hn x => (hBound n x).trans (hLe n hn)⟩

private theorem logFactor_plateau {δ a j q : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hj : 1 < j)
    (hq : |q| ≤ δ ^ 2 / (a * j)) : newtonColourLogFactor δ a j q = 1 := by
  rw [logFactor_eq]
  by_cases hz : q = 0
  · rw [ite_eq_left hz]
  rw [ite_eq_right hz]
  apply logTransition_left
  have hj₀ : 0 < j := zero_lt_one.trans hj
  have hδ₂ : 0 < δ ^ 2 := pow_pos hδ _
  have hScaled : a * |q| / δ ^ 2 ≤ j⁻¹ := by
    rw [← one_div, le_div_iff₀ hj₀]
    calc
      a * |q| / δ ^ 2 * j = |q| * (a*j) / δ ^ 2 := by ring
      _ ≤ 1 := (div_le_one hδ₂).mpr ((le_div_iff₀ (mul_pos ha hj₀)).mp hq)
  have hLog : Real.log (a * q / δ ^ 2) ≤ -Real.log j := calc
    _ = Real.log (a * |q| / δ ^ 2) := by
      rw [← Real.log_abs (a * q / δ ^ 2), abs_div, abs_mul, abs_of_pos ha, abs_of_pos hδ₂]
    _ ≤ Real.log j⁻¹ := Real.log_le_log (div_pos (mul_pos ha (abs_pos.mpr hz)) hδ₂) hScaled
    _ = _ := Real.log_inv j
  apply (div_le_iff₀ (Real.log_pos hj)).mpr
  linarith [Real.log_pos hj]

private theorem logArgument_smooth {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (j : ℝ) :
    ContDiffOn ℝ ∞ (logArgument δ a j) ({0}ᶜ : Set ℝ) := by
  intro x hx
  have hx₀ : x ≠ 0 := hx
  have h : ContDiffAt ℝ ∞ (fun q : ℝ => a * q / δ ^ 2) x :=
    (contDiffAt_const.mul contDiffAt_id).div_const _
  have hLog : ContDiffAt ℝ ∞ (logArgument δ a j) x :=
    (h.log (div_ne_zero (mul_ne_zero ha.ne' hx₀) (pow_ne_zero _ hδ.ne'))).div_const _
  exact hLog.contDiffWithinAt

private theorem logFactor_eventually_const {δ a j q : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hj : 1 < j) (hq : |q| < δ ^ 2 / (a*j)) :
    newtonColourLogFactor δ a j =ᶠ[𝓝 q] fun _ => 1 := by
  have hOpen : IsOpen {x : ℝ | |x| < δ ^ 2 / (a*j)} := isOpen_lt continuous_abs continuous_const
  have hNear : {x : ℝ | |x| < δ ^ 2 / (a*j)} ∈ 𝓝 q := hOpen.mem_nhds hq
  filter_upwards [hNear] with x hx
  exact logFactor_plateau hδ ha hj (show |x| < δ^2 / (a*j) from hx).le

private theorem logFactor_eventually_comp {δ a j q : ℝ} (hq : q ≠ 0) :
    newtonColourLogFactor δ a j =ᶠ[𝓝 q] logTransition ∘ logArgument δ a j := by
  have hOpen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  have hNear : ({0}ᶜ : Set ℝ) ∈ 𝓝 q := hOpen.mem_nhds hq
  filter_upwards [hNear] with x hx
  rw [logFactor_eq, ite_eq_right (show x ≠ 0 from hx)]
  rfl

/-- Both factors are smooth on the entire real line, including at zero. -/
theorem newtonColourFactor_smooth {δ a j : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hj : 2 ≤ j) :
    ContDiff ℝ ∞ (newtonColourLogFactor δ a j) ∧
      ContDiff ℝ ∞ (newtonColourAffineFactor δ j) := by
  have hAffine : ContDiff ℝ ∞ (newtonColourAffineFactor δ j) := by
    rw [affineFactor_eq]
    exact affineTransition_smooth.comp (contDiff_const.mul contDiff_id)
  refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_, hAffine⟩
  have hj' : 1 < j := by linarith
  by_cases hz : q = 0
  · subst q
    have hRadius : 0 < δ ^ 2 / (a * j) := div_pos (pow_pos hδ _) (mul_pos ha (by linarith))
    have hNear := logFactor_eventually_const hδ ha hj' (q := 0) (by simpa using hRadius)
    exact contDiffAt_const.congr_of_eventuallyEq hNear
  · have hOpen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    have hLog := (logArgument_smooth hδ ha j).contDiffAt
      (hOpen.mem_nhds (show q ∈ ({0}ᶜ : Set ℝ) from hz))
    exact (logTransition_smooth.contDiffAt.comp q hLog).congr_of_eventuallyEq
      (logFactor_eventually_comp hz)

private theorem logArgument_jet {δ a j q : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (hj : 1 < j) (hq : q ≠ 0) (m : ℕ) :
    ‖iteratedDeriv (m+1) (logArgument δ a j) q‖ =
      (m.factorial : ℝ) / Real.log j * (|q|⁻¹) ^ (m+1) := by
  have hOpen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  have hNear : ({0}ᶜ : Set ℝ) ∈ 𝓝 q := hOpen.mem_nhds hq
  have hEq : logArgument δ a j =ᶠ[𝓝 q]
      (fun x => (Real.log (a / δ ^ 2) + Real.log x) / Real.log j) := by
    filter_upwards [hNear] with x hx
    unfold logArgument
    rw [mul_div_right_comm a x,
      Real.log_mul (div_ne_zero ha.ne' (pow_ne_zero _ hδ.ne')) (show x ≠ 0 from hx)]
  have hExp : (-1 - (m : ℤ)) = -((m+1 : ℕ) : ℤ) := by push_cast; ring
  rw [hEq.iteratedDeriv_eq, iteratedDeriv_div_const, iteratedDeriv_const_add (by omega),
    iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv,
    hExp, zpow_neg, zpow_natCast]
  simp only [norm_div, norm_mul, norm_pow, norm_inv, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_natCast, Real.norm_of_nonneg (Real.log_pos hj).le, Real.norm_eq_abs q]
  rw [inv_pow]
  ring

private theorem profile_pow_le {A j : ℝ} (hA : 1 ≤ A) (hj : 1 ≤ j) {n N : ℕ} (hn : n ≤ N) :
    (A * j)^n ≤ A^N * j^N :=
  (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hA hj) hn).trans_eq (mul_pow ..)

private theorem logFactor_jet_bound {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ j ≥ (2 : ℝ), ∀ n ≤ N, ∀ q,
      ‖iteratedDeriv n (newtonColourLogFactor δ a j) q‖ ≤ C * j^N := by
  obtain ⟨M, hM, hFixed⟩ :=
    plateau_jets N logTransition_smooth (show (-1/2 : ℝ) ≤ -1/4 by norm_num)
      (fun {_} => logTransition_left) (fun {_} => logTransition_right)
  let B : ℝ := max 1 ((N.factorial : ℝ) / Real.log 2)
  let H : ℝ := max 1 (a / δ ^ 2)
  let A := B * H
  have hB : 1 ≤ B := le_max_left ..
  have hH : 1 ≤ H := le_max_left ..
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hB hH
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hFacOne : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast (Nat.factorial_pos N : 1 ≤ N.factorial)
  have hC : 1 ≤ (N.factorial : ℝ) * M * A^N := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hFacOne hM) (one_le_pow₀ hA)
  refine ⟨(N.factorial : ℝ) * M * A^N, hC, ?_⟩
  intro j hj n hn q
  have hj₁ : 1 ≤ j := (by norm_num : (1 : ℝ) ≤ 2).trans hj
  have hj' : 1 < j := (by norm_num : (1 : ℝ) < 2).trans_le hj
  have hj₀ : 0 < j := zero_lt_one.trans hj'
  by_cases h0 : n = 0
  · rw [h0, iteratedDeriv_zero, Real.norm_eq_abs]
    exact (newtonColourCut_bound δ a j q 0).trans
      (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hj₁))
  by_cases hq : |q| < δ ^ 2 / (a*j)
  · rw [(logFactor_eventually_const hδ ha hj' hq).iteratedDeriv_eq, iteratedDeriv_const]
    simp only [h0, ite_false, norm_zero]
    positivity
  have hRadius : 0 < δ ^ 2 / (a*j) := div_pos (pow_pos hδ _) (mul_pos ha hj₀)
  have hLower : δ ^ 2 / (a*j) ≤ |q| := le_of_not_gt hq
  have hq₀ : q ≠ 0 := abs_pos.mp (hRadius.trans_le hLower)
  have hInv : |q|⁻¹ ≤ H*j := calc
    _ ≤ (δ ^ 2 / (a*j))⁻¹ := inv_anti₀ hRadius hLower
    _ = (a / δ ^ 2) * j := by rw [inv_div]; ring
    _ ≤ H*j := mul_le_mul_of_nonneg_right (le_max_right ..) hj₀.le
  have hCoe (m : ℕ) (hm : m ≤ N) : (m.factorial : ℝ) / Real.log j ≤ B := by
    have hFact : (m.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hm
    have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLog : Real.log 2 ≤ Real.log j := Real.log_le_log (by norm_num) hj
    calc
      _ ≤ (N.factorial : ℝ) / Real.log j := div_le_div_of_nonneg_right hFact (Real.log_pos hj').le
      _ ≤ (N.factorial : ℝ) / Real.log 2 := div_le_div_of_nonneg_left (by positivity) hLog₂ hLog
      _ ≤ B := le_max_right ..
  have hInner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedDeriv i (logArgument δ a j) q‖ ≤ (A*j)^i := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [logArgument_jet hδ ha hj' hq₀]
    have hB₀ := zero_le_one.trans hB
    calc
      _ ≤ B * (H*j)^(m+1) := mul_le_mul (hCoe m (by omega))
        (pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg q)) hInv _) (by positivity) hB₀
      _ ≤ B^(m+1) * (H*j)^(m+1) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hB (Nat.succ_ne_zero m)) (by positivity)
      _ = (A*j)^(m+1) := by rw [← mul_pow, ← mul_assoc]
  let S := ({0}ᶜ : Set ℝ)
  have hOpen : IsOpen S := isClosed_singleton.isOpen_compl
  have hMem : q ∈ S := hq₀
  have hChain := norm_iteratedFDerivWithin_comp_le
    (g := logTransition) (f := logArgument δ a j) (n := n) (N := ∞)
    (s := S) (t := univ) (x := q) (C := M) (D := A*j)
    logTransition_smooth.contDiffOn (logArgument_smooth hδ ha j) (by simp)
    uniqueDiffOn_univ (hOpen.uniqueDiffOn) (mapsTo_univ _ _) hMem
    (fun i hi => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hFixed i (hi.trans hn) _)
    (fun i hi hin => by
      rw [iteratedFDerivWithin_of_isOpen i hOpen hMem, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hInner i hi hin)
  rw [iteratedFDerivWithin_of_isOpen n hOpen hMem, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    at hChain
  rw [(logFactor_eventually_comp (δ := δ) (a := a) (j := j) hq₀).iteratedDeriv_eq]
  have hFact : (n.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hn
  exact hChain.trans (by
    calc
      _ ≤ ((N.factorial : ℝ) * M) * (A^N * j^N) := mul_le_mul
        (mul_le_mul_of_nonneg_right hFact hM₀) (profile_pow_le hA hj₁ hn) (by positivity) (by positivity)
      _ = _ := by ring)

private theorem affineFactor_jet_bound (δ : ℝ) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ j ≥ (2 : ℝ), ∀ n ≤ N, ∀ y,
      ‖iteratedDeriv n (newtonColourAffineFactor δ j) y‖ ≤ C * j^N := by
  obtain ⟨M, hM, hFixed⟩ :=
    plateau_jets N affineTransition_smooth (show (1/4 : ℝ) ≤ 1 by norm_num)
      (fun {_} => affineTransition_left) (fun {_} => affineTransition_right)
  let H : ℝ := max 1 (δ ^ 2)⁻¹
  have hH : 1 ≤ H := le_max_left ..
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨M * H^N, one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hH), ?_⟩
  intro j hj n hn y
  have hj₁ : 1 ≤ j := (by norm_num : (1 : ℝ) ≤ 2).trans hj
  have hj₀ : 0 ≤ j := zero_le_one.trans hj₁
  let c := j ^ (1 / 64 : ℝ) / δ ^ 2
  have hc : 0 ≤ c := div_nonneg (Real.rpow_nonneg hj₀ _) (sq_nonneg _)
  have hcLe : c ≤ H*j := calc
    _ ≤ j / δ ^ 2 := div_le_div_of_nonneg_right
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hj₁ (by norm_num : (1/64 : ℝ) ≤ 1)) (sq_nonneg _)
    _ = (δ ^ 2)⁻¹ * j := by ring
    _ ≤ H*j := mul_le_mul_of_nonneg_right (le_max_right ..) hj₀
  rw [affineFactor_eq]
  change ‖iteratedDeriv n (fun z => affineTransition (c*z)) y‖ ≤ _
  rw [iteratedDeriv_comp_const_mul (affineTransition_smooth.of_le (by simp)) c, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hc n)]
  calc
    _ ≤ (H*j)^n * M := mul_le_mul (pow_le_pow_left₀ hc hcLe _) (hFixed n hn _)
      (norm_nonneg _) (pow_nonneg (mul_nonneg hH₀ hj₀) _)
    _ ≤ (H^N*j^N) * M := mul_le_mul_of_nonneg_right (profile_pow_le hH hj₁ hn) hM₀
    _ = _ := by ring

/-- A common polynomial price for every derivative through order `N`,
uniform on the entire real line and over all stages at least two. -/
theorem newtonColourFactor_jet_bound {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ j ≥ (2 : ℝ), ∀ n ≤ N, ∀ z,
      ‖iteratedDeriv n (newtonColourLogFactor δ a j) z‖ ≤ C * j^N ∧
      ‖iteratedDeriv n (newtonColourAffineFactor δ j) z‖ ≤ C * j^N := by
  obtain ⟨C₁, hC₁, hLog⟩ := logFactor_jet_bound hδ ha N
  obtain ⟨C₂, hC₂, hAffine⟩ := affineFactor_jet_bound δ N
  refine ⟨max C₁ C₂, zero_le_one.trans (hC₁.trans (le_max_left ..)), ?_⟩
  intro j hj n hn z
  have hj₀ : 0 ≤ j := by linarith
  exact ⟨(hLog j hj n hn z).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hj₀ _)),
    (hAffine j hj n hn z).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hj₀ _))⟩

/-- The scalar Taylor remainder for any smooth profile with a uniformly
bounded derivative of order `n+1`, for either order of the endpoints. -/
theorem newton_profile_remainder (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (n : ℕ)
    {M : ℝ} (hM : ∀ z, ‖iteratedDeriv (n+1) χ z‖ ≤ M) (a t : ℝ) :
    |χ t - ∑ i ∈ Finset.range (n+1), iteratedDeriv i χ a / i.factorial * (t-a)^i| ≤
      M * |t-a|^(n+1) := by
  by_cases hEq : a = t
  · subst t
    rw [Finset.sum_range_succ']
    simp
  obtain ⟨z, -, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hEq
    ((hχ.of_le (by simp)).contDiffOn)
  have hPoly : taylorWithinEval χ n (uIcc a t) a t =
      ∑ i ∈ Finset.range (n+1), iteratedDeriv i χ a / i.factorial * (t-a)^i := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hEq)
      (hχ.contDiffAt.of_le (by simp)) left_mem_uIcc, smul_eq_mul, div_eq_mul_inv]
    ring
  have hFact : (1 : ℝ) ≤ (n+1).factorial := by
    exact_mod_cast (Nat.factorial_pos (n+1) : 1 ≤ (n+1).factorial)
  rw [← hPoly, hz, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (show (0 : ℝ) ≤ (n+1).factorial by positivity)]
  exact (div_le_self (by positivity) hFact).trans (mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using hM z) (by positivity))

end QG.Scalar.Fields
