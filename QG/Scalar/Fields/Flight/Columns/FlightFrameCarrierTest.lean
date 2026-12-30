import QG.Scalar.Fields.Flight.Columns.FlightFrameMoment
import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open scoped SchwartzMap Topology

theorem flight_frame_carrier_moment (T : Space3 → FourierLp →ₗᵢ[ℂ] FourierLp)
    (hT : ∀ q u, ⇑(T q u) =ᵐ[volume] fun k => u (k-q))
    (f : 𝓢(Space3, ℂ)) (m : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ (p : Space3) (l : ℝ), 1 ≤ l →
      FlightFrameMoment l p m (T (l^2 • p) (f.toLp 2 volume)) B := by
  let W (z : Space3) : ℝ := (2 + ‖z‖^2)^m
  have hW : (fun z => (W z : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (((Function.HasTemperateGrowth.const (2 : ℝ)).fun_add
        (Function.hasTemperateGrowth_norm_sq Space3)).pow m)
  let g : 𝓢(Space3, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun z => (W z : ℂ)) f
  refine ⟨lpNorm g 2 volume, lpNorm_nonneg, ?_⟩
  intro p l hl
  let q := l^2 • p
  have hShift := measurePreserving_sub_right (volume : Measure Space3) q
  have hRep : ⇑(T q (f.toLp 2 volume)) =ᵐ[volume] fun k => f (k-q) :=
    (hT q _).trans (hShift.quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2 volume))
  apply (FlightFrameMoment.coe_iff hRep).2
  let v (k : Space3) := (flightFrameOffset l p k)^m • f (k-q)
  have hTranslate : Continuous (fun k : Space3 => k-q) := continuous_id.sub continuous_const
  have hv : Continuous v :=
    ((continuous_const.add (hTranslate.const_smul l⁻¹).norm).pow m).smul
      (f.continuous.comp hTranslate)
  have hLp : MemLp (fun k => g (k-q)) 2 volume := (g.memLp 2 volume).comp_measurePreserving hShift
  have hPoint (k : Space3) : ‖v k‖ ≤ ‖g (k-q)‖ := by
    have hg : g (k-q) = (W (k-q) : ℂ) * f (k-q) :=
      SchwartzMap.smulLeftCLM_apply_apply hW f _
    have hWeight : 0 ≤ flightFrameOffset l p k := by unfold flightFrameOffset; positivity
    have hW₀ : 0 ≤ W (k-q) := by dsimp only [W]; positivity
    rw [show v k = (flightFrameOffset l p k)^m • f (k-q) from rfl, hg, norm_smul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hWeight _), Real.norm_of_nonneg hW₀]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hWeight ?_ m) (norm_nonneg _)
    change 1 + ‖l⁻¹ • (k-q)‖ ≤ 2 + ‖k-q‖^2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hl))]
    have hInv := mul_le_of_le_one_left (norm_nonneg (k-q)) (inv_le_one_of_one_le₀ hl)
    nlinarith [sq_nonneg (‖k-q‖ - 1/2)]
  refine ⟨hLp.norm.mono' hv.aestronglyMeasurable (.of_forall hPoint), ?_⟩
  calc
    _ ≤ lpNorm (fun k => ‖g (k-q)‖) 2 volume := lpNorm_mono_real hLp.norm hPoint
    _ = lpNorm (fun k => g (k-q)) 2 volume := lpNorm_norm hLp.aestronglyMeasurable _
    _ = _ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact congrArg ENNReal.toReal
        (eLpNorm_comp_measurePreserving (g.memLp 2 volume).aestronglyMeasurable hShift)

theorem flight_frame_carrier_test (T : Space3 → FourierLp →ₗᵢ[ℂ] FourierLp)
    (hT : ∀ q u, ⇑(T q u) =ᵐ[volume] fun k => u (k-q))
    {a : Space3 → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (p : Space3) (u : FourierLp) :
    Tendsto (fun l : ℝ =>
      ‖flightFrameMomentumOp (fun k => a ((l^2)⁻¹ • k)) (T (l^2 • p) u) -
        a p • T (l^2 • p) u‖) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous ha.continuous
  let q (l : ℝ) := l^2 • p
  let V (l : ℝ) := T (q l) u
  let A (l : ℝ) (k : Space3) := a ((l^2)⁻¹ • k)
  let w (l : ℝ) := flightFrameMomentumOp (A l) (V l) - a p • V l
  let F (l : ℝ) (k : Space3) := ‖(a (p + (l^2)⁻¹ • k) - a p) * u k‖^2
  have hRep (l : ℝ) : ⇑(w l) =ᵐ[volume] fun k => (A l k - a p) * u (k-q l) := by
    have hA : Measurable (A l) := by
      exact ha.continuous.measurable.comp
        ((continuous_id : Continuous (fun k : Space3 => k)).const_smul (l^2)⁻¹).measurable
    have hOp := (flight_frame_momentum_op hA (fun k => hM ((l^2)⁻¹ • k))).2 (V l)
    filter_upwards [hOp, Lp.coeFn_sub (flightFrameMomentumOp (A l) (V l)) (a p • V l),
      Lp.coeFn_smul (a p) (V l), hT (q l) u] with k hOpAt hSub hSmul hShift
    change V l k = u (k-q l) at hShift
    rw [hSub, Pi.sub_apply, hOpAt, hSmul, Pi.smul_apply, smul_eq_mul, hShift, sub_mul]
  have hNorm (l : ℝ) (hl : l ≠ 0) : ‖w l‖ = Real.sqrt (∫ k, F l k) := by
    let H (k : Space3) := ‖(A l k - a p) * u (k-q l)‖^2
    have hShift (k : Space3) : (l^2)⁻¹ • (k + q l) = p + (l^2)⁻¹ • k := by
      change (l^2)⁻¹ • (k + l^2 • p) = _
      rw [smul_add, inv_smul_smul₀ (pow_ne_zero _ hl), add_comm]
    calc
      _ = Real.sqrt (∫ k, ‖w l k‖^2) := by
        rw [Lp.norm_def, toReal_eLpNorm,
          lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) (Lp.aestronglyMeasurable (w l)),
          Real.sqrt_eq_rpow]
        norm_num [Real.rpow_two]
      _ = Real.sqrt (∫ k, H k) := congrArg Real.sqrt (integral_congr_ae
        ((hRep l).mono fun k hk => by dsimp only [H]; rw [hk]))
      _ = _ := by
        rw [← integral_add_right_eq_self H (q l)]
        simp only [H, A, hShift, add_sub_cancel_right, F]
  have hRate : Tendsto (fun l : ℝ => (l^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have hIntegral : Tendsto (fun l => ∫ k, F l k) atTop (𝓝 0) := by
    rw [← integral_zero (α := Space3) (μ := volume) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun k => (M+M)^2 * ‖u k‖^2)
      (.of_forall fun l => ?_) (.of_forall fun l => .of_forall fun k => ?_)
      (((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _) (.of_forall fun k => ?_)
    · have hArg : Continuous (fun k : Space3 => p + (l^2)⁻¹ • k) :=
        continuous_const.add (continuous_id.const_smul (l^2)⁻¹)
      have hCont : Continuous (fun k : Space3 => a (p + (l^2)⁻¹ • k) - a p) :=
        (ha.continuous.comp hArg).sub continuous_const
      exact (hCont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)).norm.pow 2
    · dsimp only [F]
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))) _)
        (sq_nonneg _)
    · have hArg : Tendsto (fun l : ℝ => p + (l^2)⁻¹ • k) atTop (𝓝 p) := by
        simpa only [zero_smul, add_zero] using tendsto_const_nhds.add
          (hRate.smul (tendsto_const_nhds (x := k)))
      have hValue := ((ha.continuous.continuousAt.tendsto.comp hArg).sub_const (a p)).mul_const (u k)
      simpa only [F, Function.comp_def, sub_self, zero_mul, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using hValue.norm.pow 2
  have hSqrt : Tendsto (fun l => Real.sqrt (∫ k, F l k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hIntegral
  refine hSqrt.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with l hl
  exact (hNorm l (zero_lt_one.trans_le hl).ne').symm

end QG.Scalar.Fields
