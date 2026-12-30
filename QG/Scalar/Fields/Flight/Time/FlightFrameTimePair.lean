import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFubini

/-! The two real probes enter the time average as w + i u
before angular projection. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Fields

open Barriers (modes)
open private timeCurl_continuous from QG.Scalar.Fields.Flight.Time.FlightFrameTimeFubini

set_option autoImplicit false

theorem flight_frame_time_pair (m : ModeIndex)
    {v w : Axis → Function3} (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i))
    (D : ℝ) (a b : ℂ) :
    let Z := fun (n : Angle) i => oddCurl (modes.atMode m) n.val i
    let K := fun (V : Axis → Function3) => ∫ n : Angle, ∑ i : Axis, V i n.val * Z n i ∂solid
    ((↑(D * K v) : ℂ) + Complex.I * ↑(D * K w)) * a * b =
      (D:ℂ) * ∫ n : Angle, ∑ i : Axis,
        (((v i n.val : ℂ) + Complex.I * (w i n.val : ℂ)) * a * b) * (Z n i : ℂ) ∂solid := by
  intro Z K
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let P (V : Axis → Function3) (n : Angle) := ∑ i : Axis, (V i n.val : ℂ) * (Z n i : ℂ)
  have hK (V : Axis → Function3) : (K V : ℂ) = ∫ n, P V n ∂solid := by
    simp only [K, P, integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hi (V : Axis → Function3) (hV : ∀ i, Continuous (V i)) : Integrable (P V) solid := by
    have h : Continuous (P V) := continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp ((hV i).comp continuous_subtype_val)).mul
        (Complex.continuous_ofReal.comp (timeCurl_continuous m i))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Complex.ofReal_mul,Complex.ofReal_mul,hK,hK]
  have hEq : (∫ n : Angle, ∑ i : Axis,
        (((v i n.val : ℂ) + Complex.I * (w i n.val : ℂ)) * a * b) * (Z n i : ℂ) ∂solid) =
      ((∫ n, P v n ∂solid) + Complex.I * ∫ n, P w n ∂solid) * a * b := by
    rw [← integral_const_mul,← integral_add (hi v hv) ((hi w hw).const_mul Complex.I),
        ← integral_mul_const,← integral_mul_const]
    apply integral_congr_ae
    refine .of_forall fun n => ?_
    simp only [P, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hEq]
  ring

end QG.Scalar.Fields
