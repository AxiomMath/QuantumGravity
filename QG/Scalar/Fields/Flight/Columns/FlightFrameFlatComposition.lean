import QG.Scalar.Fields.Flight.Columns.FlightFrameOperatorComposition
import QG.Scalar.Fields.Flight.Columns.FlightFrameMapAlgebra
import QG.Scalar.Fields.Flight.Columns.FlightFrameInfinityDerivative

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


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {f : E → Function3} {c : ℝ} {a : Space3 → ℂ}

theorem FlightFrameAtInfinity.word (hf : FlightFrameAtInfinity I f c) (hI : IsOpen I)
    (w : List Axis) :
    FlightFrameAtInfinity I (fun t => spatialDerivative (f t) w) (if w = [] then c else 0) := by
  cases w with
  | nil =>
    rw [ite_eq_left rfl]
    exact hf
  | cons i w =>
    rw [ite_eq_right (List.cons_ne_nil _ _)]
    apply FlightFrameAtInfinity.vanishing
    induction w generalizing i with
    | nil => exact hf.diff hI i
    | cons j w ih => exact (ih j).diff hI i

theorem FlightFrameAtInfinity.composition (hf : FlightFrameAtInfinity I f c)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (N : ℕ) :
    ∃ M ≥ (0:ℝ), ∀ t ∈ K, ∀ s : ℝ, 0 ≤ s →
      ‖(flightFrameMomentumOp (fun k => a (s • k)) ∘L
          flightFramePositionOp (fun x => (f t x : ℂ))) -
        flightFrameOperatorComposition a (f t) N s‖ ≤ M*s^(N+1) := by
  let g (t : E) (x : Space3) := f t x - c
  have hg : FlightFrameCoefficient I g := hf
  obtain ⟨M, hM, hEstimate⟩ := hg.composition hI hK hKI ha hc N
  obtain ⟨_, _, hBound⟩ := (FlightFrameAtInfinity.vanishing hg).multiplier hI hK hKI
  refine ⟨M, hM, ?_⟩
  intro t ht s hs
  let A : Op := flightFrameMomentumOp (fun k => a (s • k))
  let P (b : Function3) : Op := flightFramePositionOp (fun x => (b x : ℂ))
  let C : Op := (c : ℂ) • A
  obtain ⟨_, hMeas, hNorm, _⟩ := hBound t ht
  have hFlat : (fun x => (f t x : ℂ)) = (fun x => (g t x : ℂ)) + (fun _ => (c : ℂ)) := by
    funext x
    change (f t x : ℂ) = ((f t x - c : ℝ) : ℂ) + (c : ℂ)
    rw [← Complex.ofReal_add, sub_add_cancel]
  have hPosition : P (f t) = P (g t) + (c : ℂ) • ContinuousLinearMap.id ℂ FourierLp := by
    change flightFramePositionOp (fun x => (f t x : ℂ)) = _
    rw [hFlat, flight_frame_position_add hMeas hNorm measurable_const (fun _ => le_rfl),
      flight_frame_position_const]
  have hWord (i : Axis) (w : List Axis) :
      spatialDerivative (f t) (i :: w) = spatialDerivative (g t) (i :: w) := by
    induction w generalizing i with
    | nil =>
      funext x
      simp only [g, spatialDerivative, List.foldr_cons, List.foldr_nil, partialD, fderiv_sub_const]
    | cons j w ih =>
      change partialD (spatialDerivative (f t) (j :: w)) i =
        partialD (spatialDerivative (g t) (j :: w)) i
      rw [ih j]
  have hPositive (j : ℕ) (v : Fin (j+1) → Axis) :
      spatialDerivative (f t) (List.ofFn v) = spatialDerivative (g t) (List.ofFn v) := by
    rw [List.ofFn_succ, hWord]
  have hJetZero (v : Fin 0 → Axis) : flightFrameMomentumJet a 0 v = a := by
    funext y
    simp [flightFrameMomentumJet]
  have hSum : flightFrameOperatorComposition a (f t) N s =
      flightFrameOperatorComposition a (g t) N s + C := by
    unfold flightFrameOperatorComposition
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [hPositive, Fintype.sum_unique, List.ofFn_zero, pow_zero, one_smul, hJetZero]
    change _ + (P (f t) ∘L A) = (_ + (P (g t) ∘L A)) + C
    rw [hPosition, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp, ← add_assoc]
  have hProduct : A ∘L P (f t) = (A ∘L P (g t)) + C := by
    rw [hPosition, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id]
  change ‖A ∘L P (f t) - flightFrameOperatorComposition a (f t) N s‖ ≤ _
  rw [hProduct, hSum, add_sub_add_right_eq_sub]
  exact hEstimate t ht s hs

end QG.Scalar.Fields
