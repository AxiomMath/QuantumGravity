import QG.Scalar.Fields.Flight.Columns.FlightFramePositionSpectrum
import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps
import QG.Scalar.Fields.Flight.Columns.FlightFrameInfinityDerivative

/-! Read products on arbitrary Fourier representatives, including the
flat term. The spatial variable in the left symbol uses angular units. -/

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

theorem flight_frame_position_action {f d : Space3 → ℂ} {c : ℂ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ B)
    (hd : Measurable d) (hi : Integrable d) (he : ∀ x, c + radialAngularInverse d x = f x)
    {u : FourierLp} {g : Space3 → ℂ} (hu : ⇑u =ᵐ[volume] g) :
    ⇑(flightFramePositionOp f u) =ᵐ[volume] flightFrameSpatialProduct c d g := by
  have hP := (flight_frame_position_op hf hB).2
  have h := flight_frame_position_spectrum (c := c) hd hi (P := flightFramePositionOp f)
    (fun v => by simp_rw [he]; exact hP v) u
  refine h.trans (hu.mono fun k hk => ?_)
  have hconv : (d ⋆[ContinuousLinearMap.mul ℂ ℂ] ⇑u) =
      d ⋆[ContinuousLinearMap.mul ℂ ℂ] g :=
    convolution_congr _ EventuallyEq.rfl hu
  change c * u k + _ = c * g k + _
  rw [hk]
  exact congrArg (fun h : Space3 → ℂ => c * g k + (radialAngularFactor : ℂ) * h k) hconv

theorem flight_frame_scaled_multiplier {a : Space3 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ C ≥ (0:ℝ), ∀ s : ℝ,
      let m := fun k => a (s • k)
      Measurable m ∧ (∀ k, ‖m k‖ ≤ C) ∧ ‖flightFrameMomentumOp m‖ ≤ C ∧
      ∀ u : FourierLp, ⇑(flightFrameMomentumOp m u) =ᵐ[volume] (fun k => m k * u k) := by
  obtain ⟨C,hC⟩ := ha.continuous.bounded_above_of_compact_support hc
  refine ⟨C,(norm_nonneg _).trans (hC 0),?_⟩
  intro s m
  have hm : Measurable m :=
    ha.continuous.measurable.comp (continuous_id.const_smul s).measurable
  exact ⟨hm,fun k => hC _,flight_frame_momentum_op hm (fun k => hC _)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {f : E → Function3} {c : ℝ}

theorem FlightFrameAtInfinity.multiplier (hf : FlightFrameAtInfinity I f c)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ K,
      let F := fun x => (f t x : ℂ)
      ContDiff ℝ ∞ (f t) ∧ Measurable F ∧ (∀ x, ‖F x‖ ≤ C) ∧
      ‖flightFramePositionOp F‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hf.bounds hI hK hKI []
  refine ⟨C,hC,?_⟩
  intro t ht F
  have hs : ContDiff ℝ ∞ (f t) :=
    contDiffOn_univ.mp (hf.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => show (t,x) ∈ I ×ˢ univ from ⟨hKI ht,hx⟩))
  have hm : Measurable F := Complex.continuous_ofReal.measurable.comp hs.continuous.measurable
  have hb (x) : ‖F x‖ ≤ C := by
    rw [show F x = (f t x : ℂ) from rfl,Complex.norm_real]
    exact h t ht x
  exact ⟨hs,hm,hb,(flight_frame_position_op hm hb).1⟩

theorem flight_frame_op_sum {ι : Type*} (s : Finset ι)
    {A : ι → Op} {u : FourierLp} {g : ι → Space3 → ℂ}
    (h : ∀ i ∈ s, ⇑(A i u) =ᵐ[volume] g i) :
    ⇑((∑ i ∈ s, A i) u) =ᵐ[volume] fun k => ∑ i ∈ s, g i k := by
  rw [sum_apply]
  have hall := (ae_ball_iff s.countable_toSet).mpr h
  filter_upwards [Lp.coeFn_finsetSum s (fun i => A i u),hall] with k hk hAll
  rw [hk,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i hi => hAll i hi)

end QG.Scalar.Fields
