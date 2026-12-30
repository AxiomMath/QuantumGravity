import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLaw
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDominated
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The Jacobian correction restores exact Fourier inversion for a
variable carrier width. The resolution holds at every frequency. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem flight_frame_time_weight : Integrable (fun ξ : Space3 => ((1+‖ξ‖)^4)⁻¹) := by
  have h := integrable_one_add_norm (E := Space3) (μ := volume) (r := 4)
    (by norm_num [Space3])
  refine h.congr (.of_forall fun ξ => ?_)
  simp only [Real.rpow_neg (by positivity : 0 ≤ 1+‖ξ‖), Real.rpow_ofNat]

private theorem time_flux_zero {u v : Space3 → ℝ} (i : Axis)
    (hu : Integrable u) (hv : Integrable v)
    (hd : ∀ ξ, DifferentiableAt ℝ u ξ ∧ partialD u i ξ = v ξ) :
    (∫ ξ, v ξ) = 0 := by
  rw [show v = partialD u i from funext fun ξ => (hd ξ).2.symm] at hv ⊢
  change Integrable (fun x => fderiv ℝ u x (axis i)) at hv
  change (∫ x, fderiv ℝ u x (axis i)) = 0
  simpa using
    (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure Space3)) (v := axis i) (f := fun _ => (1:ℝ)) (g := u)
      (by simp) (by simpa only [one_mul] using hv)
      (by simpa only [one_mul] using hu)
      (fun _ _ => differentiableAt_const _) (fun ξ _ => (hd ξ).1))

private theorem time_mass_balance (k : Space3)
    (law : ∀ {t : ℝ}, 0 ≤ t → ∀ ξ : Space3,
      HasDerivAt (fun r => flightFrameTimeMass k r ξ)
        (∑ i : Axis, flightFrameTimeSlope k t i ξ) t ∧
      ∀ i : Axis, DifferentiableAt ℝ (flightFrameTimeFlux k t i) ξ ∧
        partialD (flightFrameTimeFlux k t i) i ξ = flightFrameTimeSlope k t i ξ)
    {L : Space3 → ℝ} (hL : Integrable L)
    (dom : ∀ t ∈ Icc (0:ℝ) 1, ∀ ξ, |flightFrameTimeMass k t ξ| ≤ L ξ ∧
      ∀ i, |flightFrameTimeFlux k t i ξ| ≤ L ξ ∧ |flightFrameTimeSlope k t i ξ| ≤ L ξ) :
    (∫ ξ, flightFrameTimeMass k 1 ξ) = ∫ ξ, flightFrameTimeMass k 0 ξ := by
  let J := Ioc (0:ℝ) 1
  let D := fun t ξ => ∑ i : Axis, flightFrameTimeSlope k t i ξ
  have meas (i : Axis) : Measurable (fun a : ℝ × Space3 =>
      flightFrameTimeSlope k a.1 i a.2) := by
    unfold flightFrameTimeSlope flightFrameTimeBell flightFrameTimeScale
      flightFrameTimeGrad flightFrameTimeWidth
    fun_prop
  have hMass (t) (ht : t ∈ Icc (0:ℝ) 1) : Integrable (flightFrameTimeMass k t) := by
    refine hL.mono' ?_ (.of_forall fun ξ => (dom t ht ξ).1)
    apply Measurable.aestronglyMeasurable
    unfold flightFrameTimeMass flightFrameTimeBell flightFrameTimeScale
      flightFrameTimeGrad flightFrameTimeWidth
    fun_prop
  have hD (t) (ht : t ∈ Icc (0:ℝ) 1) : (∫ ξ, D t ξ) = 0 := by
    have hSlope (i : Axis) : Integrable (flightFrameTimeSlope k t i) :=
      hL.mono' ((meas i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun ξ => ((dom t ht ξ).2 i).2)
    unfold D
    rw [integral_finsetSum _ (fun i _ => hSlope i)]
    refine Finset.sum_eq_zero fun i _ => time_flux_zero i (u := flightFrameTimeFlux k t i)
      (hL.mono' ?_ (.of_forall fun ξ => ((dom t ht ξ).2 i).1)) (hSlope i)
      (fun ξ => (law ht.1 ξ).2 i)
    exact (continuous_iff_continuousAt.mpr fun ξ =>
      ((law ht.1 ξ).2 i).1.continuousAt).aestronglyMeasurable
  have hJ : ∀ᵐ t ∂volume.restrict J, t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hProd : Integrable (Function.uncurry D) ((volume.restrict J).prod volume) := by
    refine integrable_finsetSum _ fun i _ =>
      (hL.comp_snd (volume.restrict J)).mono' (meas i).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hJ] with p hp
    exact ((dom p.1 hp p.2).2 i).2
  have hTime (ξ) : IntervalIntegrable (fun t => D t ξ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine integrable_finsetSum _ fun i _ => ?_
    refine (integrable_const (L ξ)).mono'
      ((meas i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    exact hJ.mono fun t ht => ((dom t ht ξ).2 i).2
  have hFTC (ξ) : (∫ t in J, D t ξ) = flightFrameTimeMass k 1 ξ - flightFrameTimeMass k 0 ξ := by
    rw [show J = Ioc (0:ℝ) 1 from rfl, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => flightFrameTimeMass k r ξ) ?_ (hTime ξ)
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (law ht.1 ξ).1
  apply sub_eq_zero.mp
  rw [← integral_sub (hMass _ (right_mem_Icc.mpr zero_le_one))
    (hMass _ (left_mem_Icc.mpr zero_le_one)), ← integral_congr_ae (.of_forall hFTC),
    ← integral_integral_swap hProd, integral_congr_ae (hJ.mono hD)]
  exact integral_zero _ _

def flightFrameTimeVolume : ℝ := ∫ ξ : Space3, Real.exp (-‖ξ‖^2/2)

private theorem time_mass_zero (k : Space3) :
    (∫ ξ, flightFrameTimeMass k 0 ξ) = flightFrameTimeVolume := by
  simp only [flightFrameTimeMass,flightFrameTimeBell,flightFrameTimeScale,zero_mul,
    add_zero,one_pow,mul_one,div_one]
  exact integral_sub_left_eq_self (fun ξ : Space3 => Real.exp (-‖ξ‖^2/2)) volume k

private theorem time_volume_pos (h : Integrable (flightFrameTimeMass 0 0)) :
    0 < flightFrameTimeVolume := by
  rw [← time_mass_zero 0]
  change Integrable (fun ξ => flightFrameTimeMass 0 0 ξ) at h
  simp only [flightFrameTimeMass,flightFrameTimeBell,flightFrameTimeScale,zero_mul,
    add_zero,one_pow,mul_one,div_one] at h ⊢
  exact integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop) h
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'

theorem flight_frame_time_balance :
    0 < flightFrameTimeVolume ∧
    ∀ k, (∫ ξ, flightFrameTimeMass k 1 ξ) = flightFrameTimeVolume := by
  obtain ⟨C,_,bound⟩ := flight_frame_time_dominated
  have hi (k : Space3) : Integrable (fun ξ : Space3 => C * (1+‖k‖)^10 / (1+‖ξ‖)^4) := by
    simp only [div_eq_mul_inv]
    exact flight_frame_time_weight.const_mul _
  constructor
  · apply time_volume_pos
    refine (hi 0).mono' ?_ (.of_forall fun ξ =>
      (bound 0 0 (left_mem_Icc.mpr zero_le_one) ξ).1)
    apply Measurable.aestronglyMeasurable
    unfold flightFrameTimeMass flightFrameTimeBell flightFrameTimeScale
      flightFrameTimeGrad flightFrameTimeWidth
    fun_prop
  intro k
  exact (time_mass_balance k (fun ht => flight_frame_time_law k ht)
    (hi k) (bound k)).trans (time_mass_zero k)

end QG.Scalar.Fields
