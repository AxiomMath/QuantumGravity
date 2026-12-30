import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCauchySymbolBounds
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialInterval
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth positive-frequency taper with two independent transition widths. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology
open QG.ScalarModel

namespace QG.Scalar.Evaporation.TerminalTaperDerivatives

open TerminalRadialWindow (Taper)
open TerminalRadialPacketTail (derivativeL1)
open TerminalOuterSymbolBudget (cartesianTaper directionalJet)

open private directionalJet_eq_fderiv from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterSymbolBudget

private def bandTransition (l r x : ℝ) : ℝ :=
  Real.smoothTransition ((x - l) / (r - l))

private theorem bandTransition_contDiff (l r : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (bandTransition l r) := by
  unfold bandTransition
  fun_prop

private theorem bandTransition_zero {l r x : ℝ} (hlr : l < r) (hx : x ≤ l) :
    bandTransition l r x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_pos.mpr hlr).le)

private theorem bandTransition_one {l r x : ℝ} (hlr : l < r) (hx : r ≤ x) :
    bandTransition l r x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr hlr)).2 (by linarith))

def positiveBandTaper (u a b v x : ℝ) : ℝ :=
  bandTransition u a x - bandTransition b v x

theorem positiveBandTaper_smooth (u a b v : ℝ) :
    ContDiff ℝ ∞ (positiveBandTaper u a b v) :=
  (bandTransition_contDiff u a ⊤).sub (bandTransition_contDiff b v ⊤)

theorem positiveBandTaper_mem_Icc {u a b v : ℝ} (hua : u < a) (hab : a ≤ b)
    (hbv : b < v) (x : ℝ) : positiveBandTaper u a b v x ∈ Icc (0 : ℝ) 1 := by
  unfold positiveBandTaper
  rcases le_or_gt x b with hx | hx
  · rw [bandTransition_zero hbv hx, sub_zero]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · rw [bandTransition_one hua (hab.trans hx.le)]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem positiveBandTaper_one {u a b v x : ℝ} (hua : u < a) (hbv : b < v)
    (hx : x ∈ Icc a b) : positiveBandTaper u a b v x = 1 := by
  simp [positiveBandTaper, bandTransition_one hua hx.1, bandTransition_zero hbv hx.2]

theorem positiveBandTaper_support {u a b v : ℝ} (hua : u < a) (hab : a ≤ b)
    (hbv : b < v) : tsupport (positiveBandTaper u a b v) ⊆ Icc u v := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change positiveBandTaper u a b v x ≠ 0 at hx
  refine ⟨le_of_not_gt (fun h => hx ?_), le_of_not_gt (fun h => hx ?_)⟩
  · simp [positiveBandTaper, bandTransition_zero hua h.le,
      bandTransition_zero hbv (h.le.trans (hua.le.trans hab))]
  · simp [positiveBandTaper, bandTransition_one hua (hab.trans (hbv.le.trans h.le)),
      bandTransition_one hbv h.le]

/-- The same concrete plateau taper can be used in the radial concentration
operator and the Cauchy symbols. -/
def plateauTaper (u a b v : ℝ) (hua : u < a) (hab : a ≤ b) (hbv : b < v) : Taper where
  χ := positiveBandTaper u a b v
  continuous := (positiveBandTaper_smooth u a b v).continuous
  support := isCompact_Icc.of_isClosed_subset isClosed_closure (positiveBandTaper_support hua hab hbv)
  bounded x := by
    obtain ⟨h₀, h₁⟩ := positiveBandTaper_mem_Icc hua hab hbv x
    rwa [abs_of_nonneg h₀]

private theorem iteratedDeriv_smoothTransition_zero {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ≤ 0 ∨ 1 ≤ x) : iteratedDeriv n Real.smoothTransition x = 0 := by
  have hcont := Real.smoothTransition.contDiff.continuous_iteratedDeriv' n
  rcases hx with hx | hx
  · have h : EqOn (iteratedDeriv n Real.smoothTransition) (fun _ => 0) (Iio 0) := by
      intro y hy
      have heq : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 :=
        (gt_mem_nhds hy).mono fun z hz => Real.smoothTransition.zero_of_nonpos hz.le
      simpa [iteratedDeriv_const, Nat.ne_of_gt hn] using (heq.iteratedDeriv n).eq_of_nhds
    exact h.closure hcont continuous_const (by rwa [closure_Iio])
  · have h : EqOn (iteratedDeriv n Real.smoothTransition) (fun _ => 0) (Ioi 1) := by
      intro y hy
      have heq : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 :=
        (lt_mem_nhds hy).mono fun z hz => Real.smoothTransition.one_of_one_le hz.le
      simpa [iteratedDeriv_const, Nat.ne_of_gt hn] using (heq.iteratedDeriv n).eq_of_nhds
    exact h.closure hcont continuous_const (by rwa [closure_Ioi])

private theorem smoothTransition_derivative_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖iteratedDeriv n Real.smoothTransition x‖ ≤ C := by
  by_cases hn : 0 < n
  · obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (f := fun x : ℝ => ‖iteratedDeriv n Real.smoothTransition x‖)
      (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
      (Real.smoothTransition.contDiff.continuous_iteratedDeriv' n).norm.continuousOn
    refine ⟨‖iteratedDeriv n Real.smoothTransition y‖, norm_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact hmax hx
    · simp only [mem_Icc, not_and_or, not_le] at hx
      rw [iteratedDeriv_smoothTransition_zero hn
        (hx.imp le_of_lt le_of_lt), norm_zero]
      exact norm_nonneg _
  · have hn₀ : n = 0 := by omega
    refine ⟨1, zero_le_one, fun x => ?_⟩
    simpa [hn₀, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg x)] using
      Real.smoothTransition.le_one x

private theorem iteratedDeriv_bandTransition (n : ℕ) (l r x : ℝ) :
    iteratedDeriv n (bandTransition l r) x =
      (r - l)⁻¹ ^ n * iteratedDeriv n Real.smoothTransition ((x - l) / (r - l)) := by
  unfold bandTransition
  simp only [div_eq_inv_mul]
  rw [iteratedDeriv_comp_sub_const (f := fun y => Real.smoothTransition ((r - l)⁻¹ * y)),
    iteratedDeriv_comp_const_mul Real.smoothTransition.contDiff]

theorem positiveBandTaper_iteratedDeriv (n : ℕ) (u a b v x : ℝ) :
    iteratedDeriv n (positiveBandTaper u a b v) x =
      (a - u)⁻¹ ^ n * iteratedDeriv n Real.smoothTransition ((x - u) / (a - u)) -
      (v - b)⁻¹ ^ n * iteratedDeriv n Real.smoothTransition ((x - b) / (v - b)) := by
  unfold positiveBandTaper
  rw [iteratedDeriv_fun_sub (bandTransition_contDiff u a (n : ℕ∞)).contDiffAt
    (bandTransition_contDiff b v (n : ℕ∞)).contDiffAt,
    iteratedDeriv_bandTransition, iteratedDeriv_bandTransition]

theorem positiveBandTaper_derivative_bounds (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u a b v : ℝ}, u < a → a ≤ b → b < v → ∀ x : ℝ,
      (x ≤ b → ‖iteratedDeriv n (positiveBandTaper u a b v) x‖ ≤ C / (a - u) ^ n) ∧
      (a ≤ x → ‖iteratedDeriv n (positiveBandTaper u a b v) x‖ ≤ C / (v - b) ^ n) ∧
      ‖iteratedDeriv n (positiveBandTaper u a b v) x‖ ≤
        max (C / (a - u) ^ n) (C / (v - b) ^ n) := by
  obtain ⟨C, hC, hbound⟩ := smoothTransition_derivative_bound n
  refine ⟨C, hC, fun {u a b v} hua hab hbv x => ?_⟩
  have hscale (l r : ℝ) (hlr : l < r) (y : ℝ) :
      ‖(r - l)⁻¹ ^ n * iteratedDeriv n Real.smoothTransition y‖ ≤ C / (r - l) ^ n := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hbound y) (by positivity)
  have hleft (hx : x ≤ b) :
      ‖iteratedDeriv n (positiveBandTaper u a b v) x‖ ≤ C / (a - u) ^ n := by
    rw [positiveBandTaper_iteratedDeriv,
      iteratedDeriv_smoothTransition_zero hn (x := (x - b) / (v - b)) (Or.inl (by
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hbv).le)),
      mul_zero, sub_zero]
    exact hscale u a hua _
  have hright (hx : a ≤ x) :
      ‖iteratedDeriv n (positiveBandTaper u a b v) x‖ ≤ C / (v - b) ^ n := by
    rw [positiveBandTaper_iteratedDeriv,
      iteratedDeriv_smoothTransition_zero hn (x := (x - u) / (a - u)) (Or.inr (by
        exact (le_div_iff₀ (sub_pos.mpr hua)).2 (by linarith))),
      mul_zero, zero_sub, norm_neg]
    exact hscale b v hbv _
  refine ⟨hleft, hright, ?_⟩
  rcases le_or_gt x b with hx | hx
  · exact (hleft hx).trans (le_max_left _ _)
  · exact (hright (hab.trans hx.le)).trans (le_max_right _ _)

private theorem iteratedDeriv_ofReal_local {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    iteratedDeriv n (fun t => (f t : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.iteratedFDeriv_comp_left
    (hf.of_le (by simp : (n : ℕ∞ω) ≤ ∞)) le_rfl
  have he := congrArg (fun m : ℝ [×n]→L[ℝ] ℂ => m (fun _ => 1)) h
  exact he

private theorem integral_norm_le_interval {f : ℝ → ℝ} {l r B : ℝ}
    (hlr : l ≤ r) (hf : Continuous f) (hzero : ∀ x ∉ Icc l r, f x = 0)
    (hB : ∀ x ∈ Icc l r, ‖f x‖ ≤ B) :
    Integrable (fun x => ‖f x‖) ∧ (∫ x, ‖f x‖) ≤ (r - l) * B := by
  have hs : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (Function.support_subset_iff'.2 hzero) isClosed_Icc)
  have hi := (hf.integrable_of_hasCompactSupport (μ := volume) hs).norm
  refine ⟨hi, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc l r)
    (fun x hx => by rw [hzero x hx, norm_zero])]
  calc
    _ ≤ ∫ _ in Icc l r, B :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp)) measurableSet_Icc hB
    _ = _ := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hlr]

/-- Zeroth radial allowance in the Lebesgue frequency measure. -/
theorem plateauTaper_derivativeL1_zero {u a b v : ℝ} (hua : u < a) (hab : a ≤ b) (hbv : b < v) :
    derivativeL1 (fun r => ((plateauTaper u a b v hua hab hbv).χ r : ℂ)) 0 ≤ v - u := by
  have hs := positiveBandTaper_support hua hab hbv
  have h := (integral_norm_le_interval (hua.le.trans (hab.trans hbv.le))
    (positiveBandTaper_smooth u a b v).continuous
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun hx' => hx (hs hx')))
    (B := 1) (fun x _ => by
      obtain ⟨h₀, h₁⟩ := positiveBandTaper_mem_Icc hua hab hbv x
      rwa [Real.norm_of_nonneg h₀])).2
  simpa only [derivativeL1, iteratedDeriv_zero, plateauTaper, Complex.norm_real, mul_one] using h

/-- Each differentiated ramp contributes its own width times its uniform
derivative bound. The plateau length enters only at order zero. -/
theorem plateauTaper_derivativeL1 (n : ℕ) (hn : 0 < n) :
    ∃ C ≥ 0, ∀ {u a b v : ℝ} (hua : u < a) (hab : a ≤ b) (hbv : b < v),
      derivativeL1 (fun r => ((plateauTaper u a b v hua hab hbv).χ r : ℂ)) n ≤
        C * ((a - u) / (a - u)^n + (v - b) / (v - b)^n) := by
  obtain ⟨C, hC, hbound⟩ := smoothTransition_derivative_bound n
  refine ⟨C, hC, fun {u a b v} hua hab hbv => ?_⟩
  have hedge (l r : ℝ) (hlr : l < r) :
      Integrable (fun x => ‖iteratedDeriv n (bandTransition l r) x‖) ∧
        (∫ x, ‖iteratedDeriv n (bandTransition l r) x‖) ≤ (r - l) * (C / (r - l)^n) := by
    have hd : ContDiff ℝ n (bandTransition l r) := bandTransition_contDiff l r n
    apply integral_norm_le_interval hlr.le (hd.continuous_iteratedDeriv' n)
    · intro x hx
      simp only [mem_Icc, not_and_or, not_le] at hx
      have hscaled : (x - l) / (r - l) ≤ 0 ∨ 1 ≤ (x - l) / (r - l) :=
        hx.imp (fun h => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_pos.mpr hlr).le)
          (fun h => (le_div_iff₀ (sub_pos.mpr hlr)).2 (by linarith))
      rw [iteratedDeriv_bandTransition, iteratedDeriv_smoothTransition_zero hn hscaled, mul_zero]
    · intro x _
      rw [iteratedDeriv_bandTransition, norm_mul, Real.norm_of_nonneg (by positivity), inv_pow]
      simpa only [div_eq_inv_mul] using
        mul_le_mul_of_nonneg_left (hbound ((x - l) / (r - l)))
          (show 0 ≤ ((r - l) ^ n)⁻¹ by positivity)
  have hleft := hedge u a hua
  have hright := hedge b v hbv
  unfold derivativeL1 plateauTaper
  simp_rw [iteratedDeriv_ofReal_local (positiveBandTaper_smooth u a b v).contDiffAt,
    Complex.norm_real]
  simp_rw [show positiveBandTaper u a b v = bandTransition u a - bandTransition b v from rfl,
    iteratedDeriv_sub
    (bandTransition_contDiff u a (n : ℕ∞)).contDiffAt
    (bandTransition_contDiff b v (n : ℕ∞)).contDiffAt]
  have hlInt := (integrable_norm_iff
    ((bandTransition_contDiff u a n).continuous_iteratedDeriv' n).aestronglyMeasurable).mp hleft.1
  have hrInt := (integrable_norm_iff
    ((bandTransition_contDiff b v n).continuous_iteratedDeriv' n).aestronglyMeasurable).mp hright.1
  have hi := (hlInt.sub hrInt).norm
  calc
    _ ≤ ∫ x, (‖iteratedDeriv n (bandTransition u a) x‖ +
        ‖iteratedDeriv n (bandTransition b v) x‖) :=
      integral_mono hi (hleft.1.add hright.1) fun x => norm_sub_le _ _
    _ ≤ (a - u) * (C / (a - u)^n) + (v - b) * (C / (v - b)^n) := by
      rw [integral_add hleft.1 hright.1]
      exact add_le_add hleft.2 hright.2
    _ = _ := by ring

private theorem norm_iteratedFDeriv_norm_scale (j : ℕ) {r : ℝ} (hr : 0 < r)
    {k : Space3} (hk : k ≠ 0) :
    r ^ j * ‖iteratedFDeriv ℝ j (norm : Space3 → ℝ) (r • k)‖ =
      r * ‖iteratedFDeriv ℝ j (norm : Space3 → ℝ) k‖ := by
  let L : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  let s : Set Space3 := {0}ᶜ
  have hs : IsOpen s := isOpen_compl_singleton
  have hks : k ∈ s := hk
  have hrs : L k ∈ s := smul_ne_zero hr.ne' hk
  have hnorm (x : Space3) (hx : x ∈ s) : ContDiffAt ℝ (j : ℕ∞ω) (norm : Space3 → ℝ) x :=
    contDiffAt_norm ℝ (show x ≠ 0 from hx)
  have hcomp := L.iteratedFDerivWithin_comp_right
    (fun x hx => (hnorm x hx).contDiffWithinAt)
    hs.uniqueDiffOn (hs.preimage L.continuous).uniqueDiffOn (x := k) hrs
    (show (j : ℕ∞ω) ≤ j from le_rfl)
  have heq : ((norm : Space3 → ℝ) ∘ L) = (fun z : Space3 => r • ‖z‖) := by
    funext z
    exact (norm_smul r z).trans (by rw [Real.norm_of_nonneg hr.le, smul_eq_mul])
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (hs.preimage L.continuous).uniqueDiffOn
      ((hnorm (L k) hrs).comp k L.contDiff.contDiffAt) (show k ∈ L ⁻¹' s from hrs),
    iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (hnorm (L k) hrs) hrs,
    heq, iteratedFDeriv_const_smul_apply' (hnorm k hks)] at hcomp
  have hmap : (iteratedFDeriv ℝ j (norm : Space3 → ℝ) (L k)).compContinuousLinearMap (fun _ => L) =
      r ^ j • iteratedFDeriv ℝ j (norm : Space3 → ℝ) (L k) := by
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      smul_apply]
    simpa only [L, smul_apply, ContinuousLinearMap.id_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ j (norm : Space3 → ℝ) (L k)).map_smul_univ (fun _ => r) v
  rw [hmap] at hcomp
  have h := congrArg norm hcomp.symm
  simpa only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (pow_nonneg hr.le j)] using h

private theorem norm_iteratedFDeriv_norm_le (j : ℕ) :
    ∃ B ≥ 0, ∀ k : Space3, k ≠ 0 →
      ‖iteratedFDeriv ℝ j (norm : Space3 → ℝ) k‖ ≤ B * ‖k‖ * ‖k‖⁻¹ ^ j := by
  let S := Metric.sphere (0 : Space3) 1
  have hc : ContinuousOn (fun k : Space3 => ‖iteratedFDeriv ℝ j (norm : Space3 → ℝ) k‖) S := by
    intro k hk
    have hkn : ‖k‖ = 1 := by simpa [S] using hk
    exact ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp (hkn.trans_ne one_ne_zero)) :
      ContDiffAt ℝ ∞ (norm : Space3 → ℝ) k).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Space3) 1).bddAbove_image hc
  refine ⟨max 0 B, le_max_left _ _, fun k hk => ?_⟩
  let r := ‖k‖
  let y := r⁻¹ • k
  have hr : 0 < r := norm_pos_iff.mpr hk
  have hy : ‖y‖ = 1 := by simp [y, r, norm_smul, norm_ne_zero_iff.mpr hk]
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hyS : y ∈ S := by simpa [S] using hy
  have hky : r • y = k := by simp [y, smul_smul, hr.ne']
  have he := norm_iteratedFDeriv_norm_scale j hr hy₀
  rw [hky] at he
  calc
    _ = (r ^ j * ‖iteratedFDeriv ℝ j (norm : Space3 → ℝ) k‖) * r⁻¹ ^ j := by
      have hpow : r⁻¹ ^ j = (r ^ j)⁻¹ := inv_pow r j
      rw [hpow, mul_comm (r ^ j), mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hr.ne'), mul_one]
    _ = (r * ‖iteratedFDeriv ℝ j (norm : Space3 → ℝ) y‖) * r⁻¹ ^ j := by rw [he]
    _ ≤ max 0 B * r * r⁻¹ ^ j := by
      rw [mul_comm (max 0 B) r]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hB (mem_image_of_mem _ hyS)).trans (le_max_right _ _)) hr.le)
        (by positivity)

private theorem positiveBandTaper_derivative_scale (n : ℕ) :
    ∃ C ≥ 0, ∀ {u a b v S : ℝ}, u < a → a ≤ b → b < v → 0 < S →
      (a - u)⁻¹ ≤ S → (v - b)⁻¹ ≤ S → ∀ x,
      ‖iteratedDeriv n (positiveBandTaper u a b v) x‖ ≤ C * S ^ n := by
  by_cases hn : 0 < n
  · obtain ⟨C, hC, hbound⟩ := positiveBandTaper_derivative_bounds n hn
    refine ⟨C, hC, fun {u a b v S} hua hab hbv hS hl hr x => ?_⟩
    refine (hbound hua hab hbv x).2.2.trans (max_le ?_ ?_)
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl n) hC
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr n) hC
  · have h₀ : n = 0 := by omega
    refine ⟨1, zero_le_one, fun {u a b v S} hua hab hbv _ _ _ x => ?_⟩
    obtain ⟨hx, hx'⟩ := positiveBandTaper_mem_Icc hua hab hbv x
    simpa only [h₀, iteratedDeriv_zero, Real.norm_of_nonneg hx, pow_zero, mul_one] using hx'

/-- Coarse radial allowance used by the Cauchy symbol estimate. -/
theorem plateauTaper_derivativeL1_scale (n : ℕ) :
    ∃ C ≥ 0, ∀ {u a b v S : ℝ} (hua : u < a) (hab : a ≤ b) (hbv : b < v), 0 < S →
      (a - u)⁻¹ ≤ S → (v - b)⁻¹ ≤ S →
      derivativeL1 (fun r => ((plateauTaper u a b v hua hab hbv).χ r : ℂ)) n ≤
        C * (v - u) * S ^ n := by
  obtain ⟨C, hC, hbound⟩ := positiveBandTaper_derivative_scale n
  refine ⟨C, hC, fun {u a b v S} hua hab hbv hS hl hr => ?_⟩
  have hs := positiveBandTaper_support hua hab hbv
  have hc := positiveBandTaper_smooth u a b v
  have h := (integral_norm_le_interval (hua.le.trans (hab.trans hbv.le))
    (hc.continuous_iteratedDeriv n (by simp))
    (fun x hx => by
      have he : positiveBandTaper u a b v =ᶠ[𝓝 x] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.1 (fun hx' => hx (hs hx'))
      simpa using he.iteratedDeriv_eq (n := n)) (fun x _ => hbound hua hab hbv hS hl hr x)).2
  unfold derivativeL1 plateauTaper
  simp_rw [iteratedDeriv_ofReal_local hc.contDiffAt, Complex.norm_real]
  exact h.trans_eq (by ring)

/-- All Cartesian derivatives in operator norm, hence all unit-direction
jets. Each order costs one power of a common bound on the three inverses:
lower band radius and the two transition widths. -/
theorem plateauTaper_cartesian_fderiv (n : ℕ) :
    ∃ C ≥ 0, ∀ {u a b v S : ℝ} (hua : u < a) (hab : a ≤ b) (hbv : b < v),
      0 < u → u⁻¹ ≤ S → (a - u)⁻¹ ≤ S → (v - b)⁻¹ ≤ S →
      ∀ k : Space3, ‖k‖ ∈ Icc u v →
      ‖iteratedFDeriv ℝ n (cartesianTaper (plateauTaper u a b v hua hab hbv)) k‖ ≤
        C * S ^ n := by
  choose A hA₀ hA using positiveBandTaper_derivative_scale
  choose B hB₀ hB using norm_iteratedFDeriv_norm_le
  let Amax := ∑ i ∈ Finset.range (n + 1), A i
  let Bmax := 1 + ∑ i ∈ Finset.range (n + 1), B i
  have hAmax₀ : 0 ≤ Amax := Finset.sum_nonneg fun i _ => hA₀ i
  have hBmax₁ : 1 ≤ Bmax := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB₀ i)
  have hAmax (i : ℕ) (hi : i ≤ n) : A i ≤ Amax :=
    Finset.single_le_sum (fun j _ => hA₀ j) (Finset.mem_range_succ_iff.mpr hi)
  have hBmax (i : ℕ) (hi : i ≤ n) : B i ≤ Bmax :=
    (Finset.single_le_sum (fun j _ => hB₀ j) (Finset.mem_range_succ_iff.mpr hi)).trans
      (le_add_of_nonneg_left zero_le_one)
  let Z := Real.sqrt (2 * Real.pi)
  have hZ : 0 < Z := by dsimp [Z]; positivity
  refine ⟨(n.factorial : ℝ) * (Amax / Z) * Bmax ^ n, by positivity, ?_⟩
  intro u a b v S hua hab hbv hu hlo hleft hright k hk
  have hS : 0 < S := (inv_pos.mpr hu).trans_le hlo
  have hkn : 0 < ‖k‖ := hu.trans_le hk.1
  have hk₀ : k ≠ 0 := norm_pos_iff.mp hkn
  let g (x : ℝ) : ℂ := (positiveBandTaper u a b v (S⁻¹ * x) : ℂ) / Z
  let f (x : Space3) : ℝ := S * ‖x‖
  let s : Set Space3 := {0}ᶜ
  have hs : IsOpen s := isOpen_compl_singleton
  have hks : k ∈ s := hk₀
  have hc := positiveBandTaper_smooth u a b v
  have hscaled : ContDiff ℝ ∞ (fun x => positiveBandTaper u a b v (S⁻¹ * x)) :=
    hc.comp (by fun_prop)
  have hg : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp hscaled).div_const _
  have hf (x : Space3) (hx : x ∈ s) : ContDiffAt ℝ ∞ f x :=
    contDiffAt_const.mul (contDiffAt_norm ℝ (show x ≠ 0 from hx))
  have heq : g ∘ f = cartesianTaper (plateauTaper u a b v hua hab hbv) := by
    funext x
    simp only [g, f, Function.comp_apply, cartesianTaper, plateauTaper, Z]
    rw [← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]
  have hCg (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i g (f k)‖ ≤ Amax / Z := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    unfold g
    rw [iteratedDeriv_div_const, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le,
      iteratedDeriv_ofReal_local hscaled.contDiffAt, Complex.norm_real,
      iteratedDeriv_comp_const_mul (hc.of_le (by simp)) S⁻¹, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ S⁻¹ ^ i)]
    apply div_le_div_of_nonneg_right _ hZ.le
    calc
      _ ≤ S⁻¹ ^ i * (A i * S ^ i) :=
        mul_le_mul_of_nonneg_left (hA i hua hab hbv hS hleft hright _) (by positivity)
      _ = A i := by rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hS.ne', one_pow, mul_one]
      _ ≤ Amax := hAmax i hi
  have hDf (i : ℕ) (hi₀ : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f s k‖ ≤ (Bmax * S) ^ i := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn ((hf k hks).of_le (by simp)) hks]
    unfold f
    change ‖iteratedFDeriv ℝ i (fun x : Space3 => S • ‖x‖) k‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (contDiffAt_norm ℝ hk₀), norm_smul,
      Real.norm_of_nonneg hS.le]
    have hki : ‖k‖⁻¹ ≤ S := (inv_anti₀ hu hk.1).trans hlo
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    calc
      _ ≤ S * (B (j + 1) * ‖k‖ * ‖k‖⁻¹ ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left (hB _ k hk₀) hS.le
      _ = B (j + 1) * S * ‖k‖⁻¹ ^ j := by
        rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (S * B (j + 1)),
          mul_inv_cancel₀ hkn.ne', mul_one, mul_comm S]
      _ ≤ Bmax ^ (j + 1) * S * S ^ j := by
        gcongr
        exact (hBmax _ hi).trans (le_self_pow₀ hBmax₁ (Nat.succ_ne_zero j))
      _ = _ := by
        simp only [mul_pow, pow_succ']
        ring
  have hbnd := norm_iteratedFDerivWithin_comp_le hg.contDiffOn
    (fun x hx => (hf x hx).contDiffWithinAt) (by simp : (n : ℕ∞ω) ≤ ∞)
    uniqueDiffOn_univ hs.uniqueDiffOn (mapsTo_univ _ _) hks
    (by simpa only [iteratedFDerivWithin_univ] using hCg) hDf
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn
    ((hg.contDiffAt.comp k (hf k hks)).of_le (by simp)) hks, heq] at hbnd
  simpa only [mul_pow, mul_assoc] using hbnd

theorem plateauTaper_cartesian_jet (n : ℕ) :
    ∃ C ≥ 0, ∀ {u a b v S : ℝ} (hua : u < a) (hab : a ≤ b) (hbv : b < v),
      0 < u → u⁻¹ ≤ S → (a - u)⁻¹ ≤ S → (v - b)⁻¹ ≤ S →
      ∀ z k : Space3, ‖z‖ = 1 → ‖k‖ ∈ Icc u v →
      ‖directionalJet z n (cartesianTaper (plateauTaper u a b v hua hab hbv)) k‖ ≤
        C * S ^ n := by
  obtain ⟨C, hC, hbound⟩ := plateauTaper_cartesian_fderiv n
  refine ⟨C, hC, fun {u a b v S} hua hab hbv hu hl hw₁ hw₂ z k hz hk => ?_⟩
  have hk₀ : k ≠ 0 := norm_pos_iff.mp (hu.trans_le hk.1)
  have hc : ContDiffAt ℝ ∞ (cartesianTaper (plateauTaper u a b v hua hab hbv)) k := by
    unfold cartesianTaper plateauTaper
    exact ((Complex.ofRealCLM.contDiff.comp (positiveBandTaper_smooth u a b v)).contDiffAt.comp k
      (contDiffAt_norm ℝ hk₀)).div_const _
  rw [directionalJet_eq_fderiv z k n hc]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simpa only [hz, Finset.prod_const_one, mul_one] using hbound hua hab hbv hu hl hw₁ hw₂ k hk

/-- Inputs to the radial and Cartesian annular symbol budgets, for one
family of positive bands. The scale in each consumer remains explicit. -/
theorem plateauFamily_budgets (lo left right hi : ℝ → ℝ)
    (hlo : ∀ R, 0 < lo R) (hl : ∀ R, lo R < left R) (hm : ∀ R, left R ≤ right R)
    (hh : ∀ R, right R < hi R) (K rate : ℝ)
    (hwidth : ∀ R, 1 ≤ R → hi R - lo R ≤ R ^ K)
    (hscale : ∀ R, 1 ≤ R → (lo R)⁻¹ ≤ R ^ rate ∧
      (left R - lo R)⁻¹ ≤ R ^ rate ∧ (hi R - right R)⁻¹ ≤ R ^ rate) :
    let T (R : ℝ) := plateauTaper (lo R) (left R) (right R) (hi R) (hl R) (hm R) (hh R)
    (∀ R, tsupport (T R).χ ⊆ Icc (lo R) (hi R)) ∧
    (∀ R, ContDiff ℝ ∞ (T R).χ) ∧
    (∀ n : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R →
      derivativeL1 (fun r => ((T R).χ r : ℂ)) n ≤ D * R ^ (K + rate * (n : ℝ))) ∧
    (∀ n : ℕ, ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ z k : Space3, ‖z‖ = 1 →
      ‖k‖ ∈ Icc (lo R) (hi R) →
      ‖directionalJet z n (cartesianTaper (T R)) k‖ ≤ D * R ^ (rate * (n : ℝ))) := by
  intro T
  refine ⟨fun R => positiveBandTaper_support (hl R) (hm R) (hh R),
    fun R => positiveBandTaper_smooth (lo R) (left R) (right R) (hi R), ?_, ?_⟩
  · intro n
    obtain ⟨D, hD, hbound⟩ := plateauTaper_derivativeL1_scale n
    refine ⟨D, hD, fun R hR => ?_⟩
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    obtain ⟨_, hl', hh'⟩ := hscale R hR
    calc
      _ ≤ D * (hi R - lo R) * (R ^ rate) ^ n :=
        hbound (hl R) (hm R) (hh R) (Real.rpow_pos_of_pos hR₀ rate) hl' hh'
      _ ≤ D * R ^ K * (R ^ rate) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwidth R hR) hD) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_mul_natCast hR₀.le, ← Real.rpow_add hR₀]
  · intro n
    obtain ⟨D, hD, hbound⟩ := plateauTaper_cartesian_jet n
    refine ⟨D, hD, fun R hR z k hz hk => ?_⟩
    obtain ⟨hlo', hl', hh'⟩ := hscale R hR
    have hh := hbound (hl R) (hm R) (hh R) (hlo R) hlo' hl' hh' z k hz hk
    rwa [← Real.rpow_mul_natCast (by positivity : 0 ≤ R)] at hh

private def terminalLo (R W : ℝ) : ℝ := (2 * R * W ^ 12)⁻¹
private def terminalHi (R W : ℝ) : ℝ := 2 * (W ^ 12 / R)

private theorem terminalAperture_edges {R W : ℝ} (hR : 0 < R) (hW : 1 ≤ W) :
    0 < terminalLo R W ∧ terminalLo R W < 2 * terminalLo R W ∧
    2 * terminalLo R W ≤ W ^ 12 / R ∧ W ^ 12 / R < terminalHi R W := by
  have hP : (1 : ℝ) ≤ W ^ 12 := one_le_pow₀ hW
  have hP₀ : 0 < W ^ 12 := zero_lt_one.trans_le hP
  have hl : 0 < terminalLo R W := by unfold terminalLo; positivity
  have hr : 0 < W ^ 12 / R := div_pos hP₀ hR
  refine ⟨hl, by linarith, ?_, by unfold terminalHi; linarith⟩
  have heq : 2 * terminalLo R W = (W ^ 12)⁻¹ / R := by
    unfold terminalLo
    field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right ((inv_le_one_of_one_le₀ hP).trans hP) hR.le

/-- Terminal plateau from `sp:V:common-scales` in the frequency variable. The plateau in R
times frequency is [W⁻¹², W¹²], with factor-two margins. -/
def terminalAperture (R W : ℝ) (hR : 0 < R) (hW : 1 ≤ W) : Taper :=
  let h := terminalAperture_edges hR hW
  plateauTaper (terminalLo R W) (2 * terminalLo R W) (W ^ 12 / R) (terminalHi R W)
    h.2.1 h.2.2.1 h.2.2.2

theorem terminalAperture_plateau (R W : ℝ) (hR : 0 < R) (hW : 1 ≤ W) :
    ContDiff ℝ ∞ (terminalAperture R W hR hW).χ ∧
    tsupport (terminalAperture R W hR hW).χ ⊆ Icc ((2 * R * W^12)⁻¹) (2 * (W^12 / R)) ∧
    ∀ r ∈ Icc ((W^12)⁻¹ / R) (W^12 / R), (terminalAperture R W hR hW).χ r = 1 := by
  obtain ⟨_, hl, hm, hh⟩ := terminalAperture_edges hR hW
  refine ⟨positiveBandTaper_smooth _ _ _ _, positiveBandTaper_support hl hm hh, fun r hr => ?_⟩
  apply positiveBandTaper_one hl hh
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have heq : 2 * terminalLo R W = (W ^ 12)⁻¹ / R := by
    unfold terminalLo
    field_simp
  rwa [heq]

/-- The common scale and Lebesgue bandwidth costs for the terminal
aperture before any slow-design choice or angular estimates. -/
theorem terminalAperture_allowances (n : ℕ) :
    ∃ Cr ≥ 0, ∃ Cc ≥ 0, ∀ (R W : ℝ) (hR : 0 < R) (hW : 1 ≤ W),
      let T := terminalAperture R W hR hW
      derivativeL1 (fun r => (T.χ r : ℂ)) n ≤ Cr * (2 * (W^12 / R)) * (2 * R * W^12)^n ∧
      ∀ z k : Space3, ‖z‖ = 1 → ‖k‖ ∈ Icc ((2 * R * W^12)⁻¹) (2 * (W^12 / R)) →
        ‖directionalJet z n (cartesianTaper T) k‖ ≤ Cc * (2 * R * W^12)^n := by
  obtain ⟨Cr, hCr, hr⟩ := plateauTaper_derivativeL1_scale n
  obtain ⟨Cc, hCc, hc⟩ := plateauTaper_cartesian_jet n
  refine ⟨Cr, hCr, Cc, hCc, fun R W hR hW => ?_⟩
  let S := 2 * R * W ^ 12
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hS : 0 < S := by dsimp [S]; positivity
  have hP : (1 : ℝ) ≤ W ^ 12 := one_le_pow₀ hW
  obtain ⟨hu, hl, hm, hh⟩ := terminalAperture_edges hR hW
  have hlo : (terminalLo R W)⁻¹ = S := inv_inv _
  have hleft : (2 * terminalLo R W - terminalLo R W)⁻¹ ≤ S := by
    rw [show 2 * terminalLo R W - terminalLo R W = terminalLo R W by ring, hlo]
  have hright : (terminalHi R W - W ^ 12 / R)⁻¹ ≤ S := by
    rw [show terminalHi R W - W ^ 12 / R = W ^ 12 / R by unfold terminalHi; ring, inv_div]
    calc
      _ ≤ R := (div_le_iff₀ (by positivity)).2 (le_mul_of_one_le_right hR.le hP)
      _ ≤ _ := by dsimp [S]; nlinarith
  refine ⟨(hr hl hm hh hS hleft hright).trans ?_, hc hl hm hh hu hlo.le hleft hright⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ hu.le) hCr) (by positivity)

/-- Logarithmic aperture parameter appearing in `sp:V:common-scales`. -/
def terminalLogWidth (c : ℝ) : ℝ := 2 + Real.log (Real.log (Real.exp (Real.exp 1) + c))

theorem terminalLogWidth_one_le {c : ℝ} (hc : 0 ≤ c) : 1 ≤ terminalLogWidth c := by
  have hinner : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + c) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (Real.exp 1))
      (le_add_of_nonneg_right hc)
  have houter : (1 : ℝ) ≤ Real.log (Real.log (Real.exp (Real.exp 1) + c)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hinner
  unfold terminalLogWidth
  linarith

end QG.Scalar.Evaporation.TerminalTaperDerivatives
