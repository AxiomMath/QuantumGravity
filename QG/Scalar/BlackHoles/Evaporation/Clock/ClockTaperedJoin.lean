import QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperConvolution
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOpeningContinuation

/-! The packing taper commutator on the actual dated merge carrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.ScalarModel.BH.Driven
open QG.Scalar.Microscopic (openingWaveCombine packingTaper)
open private kernel_norm_le scale taper from QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperConvolution
open private lifted_action op_le_apply from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open scoped Convolution

namespace QG.Scalar.Evaporation.ClockTaperedJoin

open ClockTaperConvolution ClockDelayConvolution

variable {c : Constants} (x : Realized c) (H : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x H s

/-- The applied difference is evaluated on the same input at the
delayed date, including its full state in the physical merge carrier. -/
def shiftDifference (u : ℝ → (J).total.E) (q : ℝ × ℝ) : x.H.E :=
  let b := q.1 - opens s
  (J).mix (b - q.2) (u (q.1 - q.2)) - (J).mix b (u (q.1 - q.2))

private theorem shiftDifference_bound (u : ℝ → (J).total.E) (q : ℝ × ℝ) :
    ‖shiftDifference x H s u q‖ ≤ 2 * ‖u (q.1 - q.2)‖ := by
  refine (norm_sub_le _ _).trans ?_
  change ‖(J).mix (q.1 - opens s - q.2) (u (q.1 - q.2))‖ +
    ‖(J).mix (q.1 - opens s) (u (q.1 - q.2))‖ ≤ _
  rw [two_mul]
  exact add_le_add (op_le_apply _ ((J).Γ _).1 _) (op_le_apply _ ((J).Γ _).1 _)

private theorem shiftDifference_memLp (hs : 0 < reserve s) {u : ℝ → (J).total.E}
    (hm : StronglyMeasurable u) (hu : MemLp u 2 volume) :
    MemLp (shiftDifference x H s u) 2 (volume.prod (delayMeasure (kernel s))) := by
  let κ := delayMeasure (kernel s)
  let : IsFiniteMeasure κ := delayMeasure_finite (kernel s) (kernel_integrable hs)
  let d := shiftDifference x H s u
  have hM : AEStronglyMeasurable d ((volume : Measure ℝ).prod κ) := by
    have hT : ∀ v, StronglyMeasurable (fun b => (J).mix b v) :=
      fun v => (QG.Scalar.Microscopic.PhysicalOpeningContinuation.join_continuous x H s v).stronglyMeasurable
    have hU : AEStronglyMeasurable (fun q : ℝ × ℝ => u (q.1 - q.2))
        ((volume : Measure ℝ).prod κ) :=
      (hm.comp_measurable (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    exact (lifted_action (T := fun v b => (J).mix b v)
      (fun _ => ContinuousLinearMap.continuous _) hT
      ((measurable_fst.sub measurable_const).sub measurable_snd) hU).sub
      (lifted_action (T := fun v b => (J).mix b v)
        (fun _ => ContinuousLinearMap.continuous _) hT
        (measurable_fst.sub measurable_const) hU)
  have hControl : Integrable (fun q : ℝ × ℝ => 4 * ‖u (q.1 - q.2)‖ ^ 2)
      ((volume : Measure ℝ).prod κ) := by
    have hU := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hS (δ : ℝ) : Integrable (fun t : ℝ => 4 * ‖u (t - δ)‖ ^ 2) :=
      (hU.comp_sub_right δ).const_mul 4
    have hC : AEStronglyMeasurable (fun q : ℝ × ℝ => 4 * ‖u (q.1 - q.2)‖ ^ 2)
        ((volume : Measure ℝ).prod κ) :=
      (((hm.comp_measurable (measurable_fst.sub measurable_snd)).norm.pow 2).const_mul 4).aestronglyMeasurable
    refine (integrable_prod_iff' hC).2 ⟨ae_of_all _ hS, ?_⟩
    have he (δ : ℝ) : (∫ t : ℝ, ‖4 * ‖u (t - δ)‖ ^ 2‖) = 4 * ∫ t : ℝ, ‖u t‖ ^ 2 := by
      have h (t : ℝ) : ‖4 * ‖u (t - δ)‖ ^ 2‖ = 4 * ‖u (t - δ)‖ ^ 2 :=
        Real.norm_of_nonneg (by positivity)
      simp_rw [h, integral_const_mul, integral_sub_right_eq_self (fun t => ‖u t‖ ^ 2)]
    simp_rw [he]
    exact integrable_const _
  refine (memLp_two_iff_integrable_sq_norm hM).2
    (hControl.mono' (hM.norm.pow 2) ?_)
  exact ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (shiftDifference_bound x H s u q) 2
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

private theorem shiftDifference_far {u : ℝ → (J).total.E}
    (hm : StronglyMeasurable u) (hu : MemLp u 2 volume) (δ : ℝ) :
    (∫ t, ‖shiftDifference x H s u (t,δ)‖ ^ 2) ≤ 4 * ∫ t, ‖u t‖ ^ 2 := by
  have hU := (hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).comp_sub_right δ
  have hT : ∀ v, StronglyMeasurable (fun b => (J).mix b v) :=
    fun v => (QG.Scalar.Microscopic.PhysicalOpeningContinuation.join_continuous x H s v).stronglyMeasurable
  have hM : AEStronglyMeasurable (fun t => shiftDifference x H s u (t,δ)) volume := by
    have hU' : AEStronglyMeasurable (fun t : ℝ => u (t - δ)) volume :=
      (hm.comp_measurable (measurable_id.sub measurable_const)).aestronglyMeasurable
    exact (lifted_action (T := fun v b => (J).mix b v)
      (fun _ => ContinuousLinearMap.continuous _) hT
      ((measurable_id.sub measurable_const).sub measurable_const) hU').sub
      (lifted_action (T := fun v b => (J).mix b v)
        (fun _ => ContinuousLinearMap.continuous _) hT
        (measurable_id.sub measurable_const) hU')
  have hP (t : ℝ) : ‖shiftDifference x H s u (t,δ)‖ ^ 2 ≤ 4 * ‖u (t - δ)‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (shiftDifference_bound x H s u (t,δ)) 2
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  have hI : Integrable (fun t => ‖shiftDifference x H s u (t,δ)‖ ^ 2) :=
    (hU.const_mul 4).mono' (hM.norm.pow 2) (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hP t)
  refine (integral_mono hI (hU.const_mul 4) hP).trans_eq ?_
  rw [integral_const_mul]
  exact congrArg (4 * ·) (integral_sub_right_eq_self (μ := volume) (fun t => ‖u t‖ ^ 2) δ)


/-- The two ways of applying the packing taper differ by the integral
of the delayed physical join difference. -/
theorem convolution_sub_join (hs : 0 < reserve s) {u : ℝ → (J).total.E}
    (hu : Integrable u) (t : ℝ) :
    (∫ δ, kernel s δ • (J).mix (t - δ - opens s) (u (t - δ))) -
      (J).mix (t - opens s) (∫ δ, kernel s δ • u (t - δ)) =
      ∫ δ, kernel s δ • shiftDifference x H s u (t,δ) := by
  let L := (J).mix (t - opens s)
  let K := (∫ ξ, ‖taper s ξ‖) / scale
  have hT : ∀ v, StronglyMeasurable (fun b => (J).mix b v) :=
    fun v => (QG.Scalar.Microscopic.PhysicalOpeningContinuation.join_continuous x H s v).stronglyMeasurable
  have hU := hu.comp_sub_left t
  have hK (δ : ℝ) : ‖kernel s δ‖ ≤ K := kernel_norm_le s δ
  have hk := (kernel_continuous hs).aestronglyMeasurable (μ := (volume : Measure ℝ))
  have hDirect : Integrable (fun δ => kernel s δ • u (t - δ)) := by
    refine (hU.norm.const_mul K).mono' (hk.smul hU.aestronglyMeasurable) ?_
    exact ae_of_all _ fun δ => by
      change ‖kernel s δ • u (t - δ)‖ ≤ K * ‖u (t - δ)‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hK δ) (norm_nonneg _)
  have hL := L.integrable_comp hDirect
  have hJoin : AEStronglyMeasurable (fun δ : ℝ => (J).mix (t - δ - opens s) (u (t - δ))) volume :=
    lifted_action (T := fun v b => (J).mix b v)
      (fun _ => ContinuousLinearMap.continuous _) hT
      ((measurable_const.sub measurable_id).sub measurable_const) hU.aestronglyMeasurable
  have hLeft : Integrable (fun δ => kernel s δ • (J).mix (t - δ - opens s) (u (t - δ))) := by
    refine (hU.norm.const_mul K).mono' (hk.smul hJoin) ?_
    exact ae_of_all _ fun δ => by
      change ‖kernel s δ • (J).mix (t - δ - opens s) (u (t - δ))‖ ≤ K * ‖u (t - δ)‖
      rw [norm_smul]
      exact mul_le_mul (hK δ) (op_le_apply _ ((J).Γ _).1 _) (norm_nonneg _)
        ((norm_nonneg _).trans (hK δ))
  rw [← L.integral_comp_comm hDirect, ← integral_sub hLeft hL]
  apply integral_congr_ae
  filter_upwards with δ
  change _ - L (kernel s δ • u (t - δ)) = kernel s δ • shiftDifference x H s u (t,δ)
  rw [map_smul, shiftDifference, smul_sub]
  rw [sub_right_comm t δ (opens s)]

/-- A short-delay comparison on the original travelling field controls
the actual taper commutator. Contractivity of the installed join gives
the global squared error; no separate far-delay comparison is needed. -/
theorem taper_join_sq_le (hs : 0 < reserve s) {u : ℝ → (J).total.E}
    (hm : StronglyMeasurable u) (hu1 : Integrable u) (hu2 : MemLp u 2 volume)
    {d : ℝ} (hd : 0 < d) (n : ℕ) {ε : ℝ}
    (hShort : ∀ᵐ δ ∂(volume.restrict {δ : ℝ | |δ| ≤ d}),
      (∫ t, ‖shiftDifference x H s u (t,δ)‖ ^ 2) ≤ ε) :
    let A := (Real.sqrt scale)⁻¹ * ∫ t, ‖Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖
    let B := (Real.sqrt scale)⁻¹ * ((d * reserve s)⁻¹ ^ n *
      ∫ t, |t| ^ n * ‖Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖)
    (∫ t, ‖(∫ δ, kernel s δ • (J).mix (t - δ - opens s) (u (t - δ))) -
      (J).mix (t - opens s) (∫ δ, kernel s δ • u (t - δ))‖ ^ 2) ≤
        A * (A * max 0 ε + B * (4 * ∫ t, ‖u t‖ ^ 2)) := by
  simp_rw [convolution_sub_join x H s hs hu1]
  exact applied_taper_error hs (shiftDifference x H s u)
    (shiftDifference_memLp x H s hs hm hu2) hd n
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)) hShort
    (ae_of_all _ (shiftDifference_far x H s hm hu2))

end QG.Scalar.Evaporation.ClockTaperedJoin
