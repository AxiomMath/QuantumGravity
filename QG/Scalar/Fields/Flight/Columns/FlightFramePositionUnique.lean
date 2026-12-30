import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps
import QG.Scalar.Fields.Flight.Columns.FlightFrameMapAlgebra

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

open scoped SchwartzMap

theorem flight_frame_position_unique {ι : Type} [Fintype ι]
    {f : ι → Space3 → ℂ} {c : ι → ℂ} (hf : ∀ i, Continuous (f i))
    (hB : ∀ i, ∃ M : ℝ, ∀ x, ‖f i x‖ ≤ M)
    (h : ∀ u : 𝓢(Space3, ℂ),
      ∑ i, c i • flightFramePositionOp (f i) (u.toLp 2 volume) = 0) :
    ∀ x, ∑ i, c i * f i x = 0 := by
  let A : Op := ∑ i, c i • flightFramePositionOp (f i)
  have hA (u : FourierLp) : ∑ i, c i • flightFramePositionOp (f i) u = 0 := by
    have hAu : A u = 0 := by
      apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := volume)
        (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun v => A v = 0) u
      · exact isClosed_eq A.continuous continuous_const
      intro s
      change A (s.toLp 2 volume) = 0
      simpa only [A, sum_apply, smul_apply] using h s
    simpa only [A, sum_apply, smul_apply] using hAu
  let g (z : Space3) : ℂ := ∑ i, c i * f i ((2 * Real.pi) • z)
  have hg : Continuous g :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul ((hf i).comp (continuous_id.const_smul (2 * Real.pi)))
  intro x
  let y : Space3 := (2 * Real.pi)⁻¹ • x
  let B : Set Space3 := Metric.ball y 1
  have hOpen : IsOpen B := Metric.isOpen_ball
  let v : FourierLp := indicatorConstLp 2 hOpen.measurableSet measure_ball_ne_top (1 : ℂ)
  let U := Lp.fourierTransformₗᵢ Space3 ℂ
  let u : FourierLp := U v
  have hInv : U.symm u = v := U.symm_apply_apply v
  let d (i : ι) : FourierLp := c i • U.symm (flightFramePositionOp (f i) u)
  have hZero : ∑ i, d i = 0 := by
    simpa only [d, map_sum, map_smul, map_zero] using congrArg U.symm (hA u)
  have hTerm (i : ι) : ∀ᵐ z ∂volume, d i z = c i * (f i ((2 * Real.pi) • z) * v z) := by
    obtain ⟨M, hM⟩ := hB i
    have hPos := (flight_frame_position_op (hf i).measurable hM).2 u
    change ∀ᵐ z ∂volume, U.symm (flightFramePositionOp (f i) u) z =
      f i ((2 * Real.pi) • z) * U.symm u z at hPos
    rw [hInv] at hPos
    filter_upwards [Lp.coeFn_smul (c i) (U.symm (flightFramePositionOp (f i) u)), hPos]
      with z hz hpz
    change d i z = c i * U.symm (flightFramePositionOp (f i) u) z at hz
    rw [hz, hpz]
  have hSum := Lp.coeFn_fun_finsetSum Finset.univ d
  rw [hZero] at hSum
  have hSumZero : ∀ᵐ z ∂volume, ∑ i, d i z = 0 :=
    hSum.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  have hOne : ∀ᵐ z ∂volume, z ∈ B → v z = 1 := indicatorConstLp_coeFn_mem
  have hAe : g =ᵐ[volume.restrict B] (fun _ => 0) := by
    apply (ae_restrict_iff' hOpen.measurableSet).2
    filter_upwards [hSumZero, ae_all_iff.2 hTerm, hOne] with z hz hTerms hOn hzB
    calc
      g z = ∑ i, d i z := Finset.sum_congr rfl fun i _ => by
        rw [hTerms i, hOn hzB, mul_one]
      _ = 0 := hz
  have hy : g y = 0 :=
    Measure.eqOn_open_of_ae_eq hAe hOpen hg.continuousOn continuous_const.continuousOn
      (Metric.mem_ball_self zero_lt_one)
  have hScale : (2 * Real.pi) • y = x :=
    smul_inv_smul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) x
  simpa only [g, hScale] using hy

end QG.Scalar.Fields
