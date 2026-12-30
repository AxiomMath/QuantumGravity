import QG.Scalar.Measurements.Stations.Rays.StationCapSum
import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialHardy

/-! Modal cap energy at the physical and shifted angular orders. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff ENNReal Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationCap_hardy {d : ℝ} (hd : 0 < d) {F : ℝ → ℝ}
    (hF : ∀ s ∈ Icc 0 d, ContDiffAt ℝ 1 F s) (h0 : F 0 = 0) :
    IntervalIntegrable (fun s => (deriv F s)^2) volume 0 d ∧
    IntervalIntegrable (fun s => (F s/s)^2) volume 0 d ∧
    (∫ s in (0:ℝ)..d, (F s/s)^2) ≤ 4 * ∫ s in (0:ℝ)..d, (deriv F s)^2 := by
  classical
  let f := (Icc (0:ℝ) d).indicator F
  have hFOn : ContDiffOn ℝ 1 F (Icc 0 d) := fun s hs => (hF s hs).contDiffWithinAt
  have hEq : EqOn f F (Icc 0 d) := fun _ hs => indicator_of_mem hs _
  have hfm : Measurable f := by
    simpa only [f,piecewise_eq_indicator] using hFOn.continuousOn.measurable_piecewise
      (g := (0 : ℝ → ℝ)) continuousOn_const measurableSet_Icc
  have hfAC : AbsolutelyContinuousOnInterval f 0 d := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hd.le]
    exact hFOn.congr hEq
  have hfZero : f 0 = 0 := (hEq (left_mem_Icc.mpr hd.le)).trans h0
  have hContinuousDeriv : ContinuousOn (deriv F) (Icc 0 d) :=
    fun s hs => ((hF s hs).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hDInt : IntervalIntegrable (fun s => (deriv F s)^2) volume 0 d :=
    (hContinuousDeriv.pow 2).intervalIntegrable_of_Icc hd.le
  have hDOn := (intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).mp hDInt
  have hNear (s : ℝ) (hs : s ∈ Ioo 0 d) : f =ᶠ[𝓝 s] F :=
    (isOpen_Ioo.eventually_mem hs).mono fun _ ht => hEq (Ioo_subset_Icc_self ht)
  have hDLin : (∫⁻ s in Ioo 0 d, ENNReal.ofReal ((deriv f s)^2)) =
      ∫⁻ s in Ioo 0 d, ENNReal.ofReal ((deriv F s)^2) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [(hNear s hs).deriv_eq]
  have hQLin : (∫⁻ s in Ioo 0 d, ENNReal.ofReal ((f s/s)^2)) =
      ∫⁻ s in Ioo 0 d, ENNReal.ofReal ((F s/s)^2) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [hEq (Ioo_subset_Icc_self hs)]
  have hHardy := faceRadial_hardy hd hfAC hfZero hfm
  rw [hDLin,hQLin] at hHardy
  have hDFinite : (∫⁻ s in Ioo 0 d, ENNReal.ofReal ((deriv F s)^2)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp
      hDOn.hasFiniteIntegral
  have hQCont : ContinuousOn (fun s => (F s/s)^2) (Ioo 0 d) :=
    (((hFOn.continuousOn.mono Ioo_subset_Icc_self).div continuousOn_id
      (fun _ hs => hs.1.ne')).pow 2)
  have hQOn : IntegrableOn (fun s => (F s/s)^2) (Ioo 0 d) :=
    ⟨hQCont.aestronglyMeasurable measurableSet_Ioo,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
        (hHardy.trans_lt (ENNReal.mul_lt_top (by norm_num) hDFinite))⟩
  refine ⟨hDInt,(intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).mpr hQOn,?_⟩
  simp only [intervalIntegral.integral_of_le hd.le,integral_Ioc_eq_integral_Ioo]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _))).mp
  rw [ENNReal.ofReal_mul (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hQOn (Eventually.of_forall fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hDOn (Eventually.of_forall fun _ => sq_nonneg _),
    show ENNReal.ofReal 4 = 4 by norm_num]
  exact hHardy

/-- The positive-cone order changes the radial cap energy by at most a factor of nine. -/
theorem stationCapOrders {d : ℝ} (hd : 0 < d) (j : ModeIndex) {F : ℝ → ℝ}
    (hF : ∀ s ∈ Icc 0 d, ContDiffAt ℝ 1 F s) (h0 : F 0 = 0) :
    0 ≤ stationCapMode d j.degree F ∧
    stationCapMode d j.degree F ≤ stationCapMode d (order true j) F ∧
    stationCapMode d (order true j) F ≤ 9 * stationCapMode d j.degree F := by
  obtain ⟨hDInt,hQInt,hHardy⟩ := stationCap_hardy hd hF h0
  let D := ∫ s in (0:ℝ)..d, (deriv F s)^2
  let Q := ∫ s in (0:ℝ)..d, (F s/s)^2
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg_of_forall hd.le fun _ => sq_nonneg _
  have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg_of_forall hd.le fun _ => sq_nonneg _
  have hRead (n : ℕ) : stationCapMode d n F = D + (n:ℝ)*(n+1)*Q := by
    unfold stationCapMode D Q
    rw [intervalIntegral.integral_add hDInt (hQInt.const_mul _),intervalIntegral.integral_const_mul]
  have hOrder : j.degree ≤ order true j := by
    by_cases h₀ : j.degree = 0
    · simp [order,h₀]
    · by_cases h₁ : j.degree = 1 <;> simp [order,h₀,h₁]
  have hRealOrder : (j.degree:ℝ) ≤ (order true j:ℝ) := by exact_mod_cast hOrder
  simp only [hRead]
  refine ⟨by positivity, by gcongr, ?_⟩
  by_cases h₀ : j.degree = 0
  · have hShift : order true j = 1 := by simp [order,h₀]
    rw [hShift,h₀]
    norm_num
    have hQle : Q ≤ 4 * D := hHardy
    linarith only [hQle]
  · by_cases h₁ : j.degree = 1
    · have hShift : order true j = 3 := by simp [order,h₁]
      rw [hShift,h₁]
      norm_num
      linarith only [hD,hQ]
    · have hSame : order true j = j.degree := by simp [order,h₀,h₁]
      rw [hSame]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- The open cap determines its modal energy. -/
theorem stationCapMode_congr {d : ℝ} (hd : 0 < d) (n : ℕ) {F G : ℝ → ℝ}
    (h : EqOn F G (Ioo 0 d)) : stationCapMode d n F = stationCapMode d n G := by
  unfold stationCapMode
  simp only [intervalIntegral.integral_of_le hd.le,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have he := h.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
  simp only [h hs, he.deriv_eq]

end QG.Scalar.Measurements.Stations
