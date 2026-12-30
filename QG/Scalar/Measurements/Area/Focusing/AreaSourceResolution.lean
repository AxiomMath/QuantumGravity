import QG.Scalar.Measurements.Area.Focusing.AreaSourceSlope
import QG.Scalar.Measurements.Area.Focusing.AreaSourceWindow
import QG.Scalar.Measurements.Area.Focusing.AreaReadout
import QG.Scalar.Measurements.Area.Focusing.AreaFocus

/-! Quadratic radial accuracy and arbitrary inverse-degree accuracy on one window. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.AreaSource
open scoped Classical ContDiff Topology

namespace QG.Scalar.Laboratory

open private areaSource_lo_pos areaSlopeConst areaSlopeConst_nonneg unmollifiedSlope
  areaSourceSlope_estimates from QG.Scalar.Measurements.Area.Focusing.AreaSourceSlope
open private sourceRadialBudget sourceRadialBudget_nonneg sourceRadialBudget_summable from QG.Scalar.Measurements.Area.Focusing.AreaSourceEnvelope
open private focusDensity focusDensity_continuousOn from QG.Scalar.Measurements.Area.Focusing.AreaFocus
open private source_slope_continuousOn from QG.Scalar.Measurements.Area.Focusing.AreaReadout

variable {I : Band} {Y : Profile} (A : Window I Y)

private def sourceModeFocus (j : ModeIndex) : ℝ :=
  ∫ t in A.lo..A.hi, weight I t * (unmollifiedSlope (Y := Y) j t)^2

private def sourceModeResolved (δ : ℝ) (j : ModeIndex) : ℝ :=
  ∫ t in A.lo..A.hi, weight I t * (A.slope δ j t)^2

private def sourceBudgetConst : ℝ :=
  (A.hi-A.lo) * (I.B^3 * (2 * (areaSlopeConst A)^2))

private theorem sourceBudgetConst_nonneg : 0 ≤ sourceBudgetConst A := by
  unfold sourceBudgetConst
  have hB : 0 ≤ I.B := (areaSource_lo_pos A).le.trans (A.inside.2.1.trans A.inside.2.2).le
  have hW : 0 ≤ A.hi-A.lo := sub_nonneg.mpr A.inside.2.1.le
  positivity

private theorem areaSourceWeight_le {t : ℝ} (ht : t ∈ Icc A.lo A.hi) :
    0 ≤ weight I t ∧ weight I t ≤ I.B^3 := by
  have hp : 0 ≤ t := (areaSource_lo_pos A).le.trans ht.1
  have hq : t ≤ I.B := ht.2.trans A.inside.2.2.le
  have hB : 0 ≤ I.B := hp.trans hq
  refine ⟨mul_nonneg (mul_nonneg hB (sub_nonneg.mpr hq)) hp, ?_⟩
  calc
    I.B * (I.B - t) * t ≤ I.B * I.B * I.B := by
      gcongr
      exact sub_le_self _ hp
    _ = I.B^3 := by ring

private theorem sourceModeFocus_nonneg (j : ModeIndex) : 0 ≤ sourceModeFocus A j :=
  intervalIntegral.integral_nonneg A.inside.2.1.le
    (fun _ ht => mul_nonneg (areaSourceWeight_le A ht).1 (sq_nonneg _))

private theorem sourceModeFocus_eq_full (j : ModeIndex) :
    sourceModeFocus A j =
      ∫ t in 0..I.B, weight I t * (unmollifiedSlope (Y := Y) j t)^2 := by
  have hB : 0 < I.B := (areaSource_lo_pos A).trans (A.inside.2.1.trans A.inside.2.2)
  unfold sourceModeFocus
  rw [intervalIntegral.integral_of_le A.inside.2.1.le, intervalIntegral.integral_of_le hB.le]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (fun _ ht => ⟨(areaSource_lo_pos A).trans ht.1, ht.2.trans A.inside.2.2.le⟩)
  intro t ht
  have hnot : t ∉ tsupport (Y j) := by
    intro hs
    have hSig := A.signal j hs
    exact ht.2 ⟨by linarith [hSig.1, A.marginPositive], by linarith [hSig.2, A.marginPositive]⟩
  have hZero : Y j =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hRatio : (fun r => Y j r / r) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [hZero] with r hr
    change Y j r = 0 at hr
    rw [hr, zero_div]
  simp only [unmollifiedSlope, hRatio.deriv_eq, deriv_const, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero]

private theorem sourceModeFocus_integrable (hY : smoothList Y I.range) (j : ModeIndex) :
    IntervalIntegrable (fun t => weight I t * (unmollifiedSlope (Y := Y) j t)^2) volume A.lo A.hi :=
  (focusDensity_continuousOn (b := I.B) (areaSource_lo_pos A) (hY.2.1 j 2) |>.mono
    (Icc_subset_Icc_right A.inside.2.2.le)).intervalIntegrable_of_Icc A.inside.2.1.le

private theorem sourceModeFocus_le (hY : smoothList Y I.range) (j : ModeIndex) :
    sourceModeFocus A j ≤ sourceBudgetConst A * sourceRadialBudget Y j := by
  let Q := sourceRadialBudget Y j
  have hQ : 0 ≤ Q := sourceRadialBudget_nonneg Y j
  have hC := areaSlopeConst_nonneg A
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => weight I t * (unmollifiedSlope (Y := Y) j t)^2)
    (a := A.lo) (b := A.hi) (C := I.B^3 * (2 * (areaSlopeConst A)^2) * Q)
    (fun t ht => by
      have hI : t ∈ Icc A.lo A.hi :=
        Ioc_subset_Icc_self (by simpa only [uIoc_of_le A.inside.2.1.le] using ht)
      obtain ⟨_, hv, _⟩ := areaSourceSlope_estimates A hY (δ := 1) zero_lt_one j hI.1
      have hv' := pow_le_pow_left₀ (norm_nonneg _) hv 2
      rw [mul_pow, Real.sq_sqrt hQ, Real.norm_eq_abs, sq_abs] at hv'
      obtain ⟨hw, hw'⟩ := areaSourceWeight_le A hI
      rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _))]
      have hB : 0 ≤ I.B := ((areaSource_lo_pos A).le.trans hI.1).trans (hI.2.trans A.inside.2.2.le)
      calc
        _ ≤ I.B^3 * ((areaSlopeConst A)^2 * Q) :=
          mul_le_mul hw' hv' (sq_nonneg _) (pow_nonneg hB _)
        _ ≤ _ := by
          rw [show I.B^3 * (2 * areaSlopeConst A ^ 2) * Q =
            2 * (I.B^3 * (areaSlopeConst A ^ 2 * Q)) by ring]
          exact le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [← sourceModeFocus, Real.norm_of_nonneg (sourceModeFocus_nonneg A j),
    abs_of_nonneg (sub_nonneg.mpr A.inside.2.1.le)] at h
  convert h using 1
  unfold sourceBudgetConst
  ring

private theorem sourceModeResolved_error (hY : smoothList Y I.range) {δ : ℝ} (hδ : 0 < δ)
    (j : ModeIndex) :
    ‖sourceModeResolved A δ j - sourceModeFocus A j‖ ≤
      sourceBudgetConst A * δ^2 * sourceRadialBudget Y j := by
  let C := areaSlopeConst A
  let Q := sourceRadialBudget Y j
  let M := Real.sqrt Q
  let f (t : ℝ) := weight I t * (A.slope δ j t)^2
  let g (t : ℝ) := weight I t * (unmollifiedSlope (Y := Y) j t)^2
  have hQ : 0 ≤ Q := sourceRadialBudget_nonneg Y j
  have hf : IntervalIntegrable f volume A.lo A.hi := by
    have hw : Continuous (weight I) := by unfold weight; fun_prop
    have hfC : ContinuousOn f (Icc A.lo A.hi) :=
      hw.continuousOn.mul ((source_slope_continuousOn A hδ hY j).pow 2)
    exact hfC.intervalIntegrable_of_Icc A.inside.2.1.le
  have hg : IntervalIntegrable g volume A.lo A.hi := sourceModeFocus_integrable A hY j
  change ‖(∫ t in A.lo..A.hi, f t) - ∫ t in A.lo..A.hi, g t‖ ≤ _
  rw [← intervalIntegral.integral_sub hf hg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := A.lo) (b := A.hi)
    (f := fun t => f t - g t) (C := I.B^3 * (2 * C^2) * δ^2 * Q) (fun t ht => by
      have hI : t ∈ Icc A.lo A.hi :=
        Ioc_subset_Icc_self (by simpa only [uIoc_of_le A.inside.2.1.le] using ht)
      obtain ⟨hS, hU, hD⟩ := areaSourceSlope_estimates A hY hδ j hI.1
      obtain ⟨hw, hw'⟩ := areaSourceWeight_le A hI
      let u := A.slope δ j t
      let v := unmollifiedSlope (Y := Y) j t
      have hSum : ‖u+v‖ ≤ 2*C*M := (norm_add_le _ _).trans
        (by change ‖u‖ ≤ C*M at hS; change ‖v‖ ≤ C*M at hU; linarith)
      change ‖weight I t * u^2 - weight I t * v^2‖ ≤ _
      rw [show weight I t * u^2 - weight I t * v^2 = weight I t * ((u-v)*(u+v)) by ring,
        norm_mul, norm_mul, Real.norm_of_nonneg hw]
      have hB : 0 ≤ I.B := ((areaSource_lo_pos A).le.trans hI.1).trans (hI.2.trans A.inside.2.2.le)
      calc
        _ ≤ I.B^3 * ((C*M*δ^2)*(2*C*M)) := by
          have hD₀ : 0 ≤ C*M*δ^2 :=
            mul_nonneg (mul_nonneg (areaSlopeConst_nonneg A) (Real.sqrt_nonneg _)) (sq_nonneg _)
          exact mul_le_mul hw' (mul_le_mul hD hSum (norm_nonneg _) hD₀)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hB _)
        _ = _ := by
          have he : M^2 = Q := Real.sq_sqrt hQ
          calc
            _ = I.B^3 * (2 * C^2) * δ^2 * M^2 := by ring
            _ = _ := by rw [he])
  rw [abs_of_nonneg (sub_nonneg.mpr A.inside.2.1.le)] at h
  convert h using 1
  unfold sourceBudgetConst C Q
  ring

private theorem sourceFocus_tail {S : Set Species} (hY : smoothList Y I.range)
    (hS : ∀ j, j.type ∉ S → Y j = 0) (m J : ℕ) :
    0 ≤ (∑' j, sourceModeFocus A j) - ∑ j ∈ areaSourceLines S J, sourceModeFocus A j ∧
    (∑' j, sourceModeFocus A j) - ∑ j ∈ areaSourceLines S J, sourceModeFocus A j ≤
      sourceBudgetConst A * (∑' j : ModeIndex, ((j.degree : ℝ)+1)^m * sourceRadialBudget Y j) *
        (1+(J:ℝ))^(-(m:ℤ)) := by
  let F := sourceModeFocus A
  let Q := sourceRadialBudget Y
  let C := sourceBudgetConst A
  let s := areaSourceLines S J
  let W (j : ModeIndex) := ((j.degree : ℝ)+1)^m
  let tail (j : ModeIndex) := if j ∈ s then 0 else F j
  have hC : 0 ≤ C := sourceBudgetConst_nonneg A
  have hW (j : ModeIndex) : 0 ≤ W j := by dsimp [W]; positivity
  have hQ (j : ModeIndex) : 0 ≤ Q j := sourceRadialBudget_nonneg Y j
  have hF₀ (j : ModeIndex) : 0 ≤ F j := sourceModeFocus_nonneg A j
  have hF : Summable F := Summable.of_nonneg_of_le hF₀ (sourceModeFocus_le A hY)
    ((by simpa only [pow_zero, one_mul] using sourceRadialBudget_summable hY 0 : Summable Q).mul_left C)
  have hT₀ (j : ModeIndex) : 0 ≤ tail j := by dsimp [tail]; split <;> simp [hF₀]
  have hT : Summable tail :=
    Summable.of_nonneg_of_le hT₀ (fun j => by dsimp [tail]; split <;> simp [hF₀]) hF
  have hSum : (∑' j, F j) = (∑ j ∈ s, F j) + ∑' j, tail j := by
    have hI : Summable (fun j => if j ∈ s then F j else 0) :=
      Summable.of_nonneg_of_le (fun j => by split <;> simp [hF₀])
        (fun j => by split <;> simp [hF₀]) hF
    calc
      _ = ∑' j, ((if j ∈ s then F j else 0) + tail j) := by
        apply tsum_congr
        intro j
        dsimp [tail]
        split <;> simp
      _ = _ := by
        rw [hI.tsum_add hT, tsum_eq_sum (s := s) (fun j hj => by simp [hj])]
        exact congrArg (fun v : ℝ => v + ∑' j, tail j) (Finset.sum_congr rfl fun j hj => by simp [hj])
  have he : (∑' j, F j) - ∑ j ∈ s, F j = ∑' j, tail j := by rw [hSum]; ring
  change 0 ≤ (∑' j, F j) - ∑ j ∈ s, F j ∧ _
  rw [he]
  refine ⟨tsum_nonneg hT₀, ?_⟩
  have hd : 0 < 1 + (J : ℝ) := by positivity
  have hD (j : ModeIndex) : tail j ≤ (C * (1 + (J : ℝ))^(-(m:ℤ))) * (W j * Q j) := by
    by_cases hj : j ∈ s
    · rw [show tail j = 0 from ite_eq_left hj]
      exact mul_nonneg (mul_nonneg hC (zpow_nonneg hd.le _)) (mul_nonneg (hW j) (hQ j))
    · rw [show tail j = F j from ite_eq_right hj]
      by_cases htype : j.type ∈ S
      · have hdeg : J < j.degree := lt_of_not_ge fun h => hj (mem_areaSourceLines.mpr ⟨htype,h⟩)
        have hle : (1 + (J : ℝ))^m ≤ W j := by
          unfold W
          apply pow_le_pow_left₀ hd.le
          have hc : (J : ℝ) ≤ j.degree := by exact_mod_cast hdeg.le
          linarith
        calc
          F j ≤ C * Q j := sourceModeFocus_le A hY j
          _ = (C * (1 + (J : ℝ))^(-(m:ℤ))) * (((1 + (J : ℝ))^m) * Q j) := by
            rw [zpow_neg, zpow_natCast]
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (hQ j))
            (mul_nonneg hC (zpow_nonneg hd.le _))
      · have hz := hS j htype
        unfold F sourceModeFocus unmollifiedSlope
        simp only [hz, Pi.zero_apply, zero_div, deriv_const', zero_pow (by decide : (2 : ℕ) ≠ 0),
          mul_zero, intervalIntegral.integral_zero]
        exact mul_nonneg (mul_nonneg hC (zpow_nonneg hd.le _)) (mul_nonneg (hW j) (hQ j))
  have hWQ : Summable (fun j => W j * Q j) := sourceRadialBudget_summable hY m
  calc
    _ ≤ ∑' j, (C * (1 + (J : ℝ))^(-(m:ℤ))) * (W j * Q j) :=
      hT.tsum_le_tsum hD (hWQ.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

/-- Both estimates hold on one physical window, uniformly in width and angular degree. -/
theorem areaSourceResolved_error (c : Constants) {S : Set Species}
    (hY : smoothList Y I.range) (hS : ∀ j, j.type ∉ S → Y j = 0) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ J,
      |resolved c A δ (areaSourceLines S J) - coefficient c I Y| ≤
        C * (δ^2 + (1+(J:ℝ))^(-(m:ℤ))) := by
  let R := sourceBudgetConst A
  let Q := sourceRadialBudget Y
  let a := 8*Real.pi*c.G
  let C₁ := R * ∑' j, Q j
  let C₂ := R * ∑' j : ModeIndex, ((j.degree : ℝ)+1)^m * Q j
  have hR : 0 ≤ R := sourceBudgetConst_nonneg A
  have hQ (j : ModeIndex) : 0 ≤ Q j := sourceRadialBudget_nonneg Y j
  have hQsum : Summable Q := by simpa only [pow_zero, one_mul] using sourceRadialBudget_summable hY 0
  have hC₁ : 0 ≤ C₁ := mul_nonneg hR (tsum_nonneg hQ)
  have hC₂ : 0 ≤ C₂ := mul_nonneg hR (tsum_nonneg fun j =>
    mul_nonneg (by positivity) (hQ j))
  have hConst : 0 ≤ ‖a‖ * (C₁ + C₂) := mul_nonneg (norm_nonneg _) (add_nonneg hC₁ hC₂)
  refine ⟨1 + ‖a‖ * (C₁+C₂), by linarith, ?_⟩
  intro δ hδ J
  let s := areaSourceLines S J
  let F := sourceModeFocus A
  let G := sourceModeResolved A δ
  let x := (1+(J:ℝ))^(-(m:ℤ))
  have hx : 0 ≤ x := zpow_nonneg (by positivity) _
  have hFocus : focus I Y = ∑' j, F j := by
    unfold focus
    exact tsum_congr (fun j => (sourceModeFocus_eq_full A j).symm)
  have hRadial : ‖(∑ j ∈ s, G j) - ∑ j ∈ s, F j‖ ≤ C₁ * δ^2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ s, ‖G j - F j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ s, (R * δ^2) * Q j := Finset.sum_le_sum (fun j _ => sourceModeResolved_error A hY hδ j)
      _ ≤ C₁ * δ^2 := by
        rw [← Finset.mul_sum, show C₁ * δ^2 = (R * δ^2) * ∑' j, Q j by dsimp [C₁]; ring]
        exact mul_le_mul_of_nonneg_left (hQsum.sum_le_tsum s (fun j _ => hQ j)) (mul_nonneg hR (sq_nonneg _))
  obtain ⟨hT₀,hT⟩ := sourceFocus_tail A hY hS m J
  change |a * (∑ j ∈ s, G j) - a * focus I Y| ≤ _
  rw [hFocus, ← mul_sub, ← Real.norm_eq_abs, norm_mul]
  have hDiff : ‖(∑ j ∈ s, G j) - ∑' j, F j‖ ≤ C₁ * δ^2 + C₂ * x := by
    rw [show (∑ j ∈ s, G j) - ∑' j, F j =
      ((∑ j ∈ s, G j) - (∑ j ∈ s, F j)) - ((∑' j, F j) - ∑ j ∈ s, F j) by ring]
    apply (norm_sub_le _ _).trans (add_le_add hRadial ?_)
    rwa [Real.norm_of_nonneg hT₀]
  calc
    _ ≤ ‖a‖ * (C₁ * δ^2 + C₂ * x) := mul_le_mul_of_nonneg_left hDiff (norm_nonneg _)
    _ ≤ _ := by
      change _ ≤ (1 + ‖a‖ * (C₁+C₂)) * (δ^2 + x)
      have u := mul_nonneg hC₁ hx
      have v := mul_nonneg hC₂ (sq_nonneg δ)
      have hx' := add_nonneg (sq_nonneg δ) hx
      nlinarith [mul_nonneg (norm_nonneg a) u, mul_nonneg (norm_nonneg a) v]


end QG.Scalar.Laboratory
