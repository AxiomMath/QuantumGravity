import QG.Scalar.Fields.Flight.Columns.FlightFrameWeightMultiplier
import QG.Scalar.Geometry.Dirichlet.Plancherel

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

open scoped FourierTransform

def flightFrameMomentumOp (a : Space3 → ℂ) : FourierLp →L[ℂ] FourierLp := by
  classical
  exact if h : MemLp a ∞ volume then
    ((ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure Space3) ∞ 2 2) (h.toLp a)
  else 0

def flightFramePositionOp (f : Space3 → ℂ) : FourierLp →L[ℂ] FourierLp :=
  let U := Lp.fourierTransformₗᵢ Space3 ℂ
  U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    flightFrameMomentumOp (fun x => f ((2*Real.pi) • x)) ∘L U.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem flight_frame_momentum_op {a : Space3 → ℂ} (ha : Measurable a)
    {M : ℝ} (h : ∀ k, ‖a k‖ ≤ M) :
    ‖flightFrameMomentumOp a‖ ≤ M ∧
    ∀ u : FourierLp, ⇑(flightFrameMomentumOp a u) =ᵐ[volume] fun k => a k * u k := by
  have hM : 0 ≤ M := (norm_nonneg (a 0)).trans (h 0)
  have haLp : MemLp a ∞ volume :=
    memLp_top_of_bound ha.aestronglyMeasurable M (Eventually.of_forall h)
  have hRep (u : FourierLp) :
      ⇑(flightFrameMomentumOp a u) =ᵐ[volume] fun k => a k * u k := by
    rw [flightFrameMomentumOp, dite_eq_left haLp]
    exact ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (haLp.toLp a) u).trans
      (haLp.coeFn_toLp.mono fun k hk => by
        change haLp.toLp a k * u k = a k * u k
        rw [hk])
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hM ?_, hRep⟩
  intro u
  calc
    ‖flightFrameMomentumOp a u‖ ≤ ‖M • u‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hRep u, Lp.coeFn_smul M u] with k hk hsmul
      rw [hk, hsmul, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)
    _ = M * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hM]

theorem flight_frame_position_op {f : Space3 → ℂ} (hf : Measurable f)
    {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) :
    ‖flightFramePositionOp f‖ ≤ M ∧
    ∀ u : FourierLp, ∀ᵐ x ∂volume, (𝓕⁻ (flightFramePositionOp f u)) x =
      f ((2*Real.pi) • x) * (𝓕⁻ u) x := by
  let g : Space3 → ℂ := fun x => f ((2 * Real.pi) • x)
  let U := Lp.fourierTransformₗᵢ Space3 ℂ
  have hg : Measurable g := hf.comp (continuous_id.const_smul (2 * Real.pi)).measurable
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (h 0)
  obtain ⟨hNorm, hRep⟩ := flight_frame_momentum_op hg (fun x => h ((2 * Real.pi) • x))
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro u
    change ‖U (flightFrameMomentumOp g (U.symm u))‖ ≤ M * ‖u‖
    rw [U.norm_map, ← U.symm.norm_map u]
    exact ((flightFrameMomentumOp g).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  · intro u
    change ⇑(U.symm (U (flightFrameMomentumOp g (U.symm u)))) =ᵐ[volume]
      fun x => g x * (U.symm u) x
    rw [U.symm_apply_apply]
    exact hRep (U.symm u)

end QG.Scalar.Fields
