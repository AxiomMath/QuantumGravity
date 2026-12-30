import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftAction
import QG.Scalar.Fields.Flight.Columns.FlightFramePlancherel

import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLeftRow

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

open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped SchwartzMap

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Phase" => Space3 × Space3

theorem flight_frame_row_action {l : ℝ} {y p : Space3} {R : Component → Phase → ℂ}
    {f : Component → Env} {D : Env}
    (hD : ∀ x, D x = pilotGrazingLeftRow l y p R f x)
    (hR : ∀ i, Function.HasTemperateGrowth (R i))
    {A : Component → Op}
    (hA : ∀ i, FlightFrameLeftAction (fun x k => R i (x-y,(l^2)⁻¹ • k-p)) (A i)) :
    (faceFlatComplexFourier D).toLp 2 volume =
      ∑ i, A i ((faceFlatComplexFourier (f i)).toLp 2 volume) := by
  let U (i : Component) : FourierLp := (faceFlatComplexFourier (f i)).toLp 2 volume
  let V (i : Component) : FourierLp := 𝓕⁻ (A i (U i))
  let G := faceFlatComplexFourier D
  let X (x : Space3) := (2 * Real.pi) • x
  let T (i : Component) (z k : Space3) := R i (z-y,(l^2)⁻¹ • k-p)
  let B (i : Component) (z : Space3) : Env :=
    SchwartzMap.smulLeftCLM ℂ (T i z) (faceFlatComplexFourier (f i))
  have hScale : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hFactor : (radialAngularFactor : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hScale _).ne'
  have hGrowth (i : Component) (z : Space3) : (T i z).HasTemperateGrowth := by
    let K : Space3 →L[ℝ] Phase := (l^2)⁻¹ • ContinuousLinearMap.inr ℝ Space3 Space3
    have hAffine := K.hasTemperateGrowth.add (Function.HasTemperateGrowth.const (z-y,-p))
    change (fun k : Space3 => K k + (z-y,-p)).HasTemperateGrowth at hAffine
    apply (hR i).comp
    simpa only [K, smul_apply, ContinuousLinearMap.inr_apply, Prod.smul_mk, smul_zero,
      Prod.mk_add_mk, zero_add, sub_eq_add_neg] using hAffine
  have hReflect (b : Env) (z : Space3) :
      faceFlatComplexFourier b (-z) = radialAngularInverse b z := by
    change (radialAngularFactor : ℂ) * (𝓕 b) ((2 * Real.pi)⁻¹ • -z) =
      (radialAngularFactor : ℂ) * 𝓕⁻ (b : Space3 → ℂ) ((2 * Real.pi)⁻¹ • z)
    rw [smul_neg, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
  have hEntry (i : Component) (x : Space3) :
      faceFlatComplexFourier (B i (X x)) (-(X x)) =
        (radialAngularFactor : ℂ) * ∫ k, T i (X x) k * (cis (inner ℝ k (X x)) * U i k) := by
    rw [hReflect, radialAngularInverse, show (2 * Real.pi)⁻¹ • X x = x from
      inv_smul_smul₀ hScale.ne' x, Real.fourierInv_eq']
    congr 1
    apply integral_congr_ae
    filter_upwards [(faceFlatComplexFourier (f i)).coeFn_toLp 2 volume] with k hk
    have hPoint : B i (X x) k = T i (X x) k * faceFlatComplexFourier (f i) k :=
      SchwartzMap.smulLeftCLM_apply_apply (hGrowth i (X x)) _ _
    rw [hPoint, show U i k = faceFlatComplexFourier (f i) k from hk]
    simp only [X, real_inner_smul_right, cis, mul_comm Complex.I, smul_eq_mul]
    ring
  have hRows : ∀ᵐ x ∂volume, ∀ i,
      faceFlatComplexFourier (B i (X x)) (-(X x)) = (radialAngularFactor : ℂ) * V i x := by
    apply ae_all_iff.2
    intro i
    have hU : Integrable (⇑(U i)) :=
      (faceFlatComplexFourier (f i)).integrable.congr
        ((faceFlatComplexFourier (f i)).coeFn_toLp 2 volume).symm
    filter_upwards [hA i (U i) hU] with x hx
    exact (hEntry i x).trans (congrArg ((radialAngularFactor : ℂ) * ·) hx.2.symm)
  apply (Lp.fourierTransformₗᵢ Space3 ℂ).symm.injective
  change (𝓕⁻ (G.toLp 2 volume) : FourierLp) =
    (Lp.fourierTransformₗᵢ Space3 ℂ).symm (∑ i, A i (U i))
  rw [map_sum]
  change (𝓕⁻ (G.toLp 2 volume) : FourierLp) = ∑ i, V i
  apply Lp.ext
  filter_upwards [QG.Geometry.fourierInv_ae_eq_Lp G.integrable (G.memLp 2 volume),
    Lp.coeFn_fun_finsetSum Finset.univ V, hRows] with x hx hSum hRow
  have hDX : (radialAngularFactor : ℂ) * (𝓕⁻ (G.toLp 2 volume) : FourierLp) x = D (X x) := by
    have hValue := (flight_frame_fourier D (X x)).1
    change (radialAngularFactor : ℂ) * 𝓕⁻ (G : Space3 → ℂ) ((2 * Real.pi)⁻¹ • X x) = _ at hValue
    rw [show (2 * Real.pi)⁻¹ • X x = x from inv_smul_smul₀ hScale.ne' x, hx] at hValue
    exact hValue
  apply mul_left_cancel₀ hFactor
  rw [hDX, hSum, Finset.mul_sum, hD]
  exact Finset.sum_congr rfl (fun i _ => hRow i)

end QG.Scalar.Fields
