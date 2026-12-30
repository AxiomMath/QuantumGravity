import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionRowChart
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionCoefficientBounds

/-! The centre-local five columns between the two exterior Fourier factors. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition
open private countOneMode from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

variable {k l : ℕ} (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (g : Space3 → ℝ) (r t : ℝ) (s : Fin 3 → ℝ) (ω : Fin l ⊕ Fin k ≃ Fin 5)

/-- The two inner pair columns and three oriented cubic columns,
each keeping its own incident energy multiplier. -/
def responseCalibrationPositionMiddleKernel (mark : Fin 5 → Option Bool)
    (b : Space3) (u : Modes l) (v : Modes k) : ℂ :=
  let d (i : Fin 5) := Sum.elim (fun z => (u.1 z,u.2 z)) (fun z => (v.1 z,v.2 z)) (ω.symm i)
  let f (i : Fin 5) := responseCalibrationLocalColumn c g r (responseCalibrationFiveScales t s i)
    (decide (i.val < 2)) (mark i) b (d i).2 (d i).1
  let y (i : Fin 5) := responseCalibrationCommutingBranch (responseCalibrationRowSigns ω (.inr i)) (f i)
  pairAmp (f 0) (f 1) * responseCalibrationCubicValue c j ρ μ s (y 2) (y 3) (y 4)

theorem responseCalibration_polarizedPositionKernel_split (a : ℝ) (B : Set Space3)
    (mark : ResponseCalibrationSevenSlots → Option Bool) (b : Space3)
    (u : Modes l) (v : Modes k) (x y : ResponseCalibrationOutsideMode) :
    responseCalibrationPolarizedPositionKernel c j ρ μ g r a t B s ω mark b
      (responseCalibrationJoinOuter l (x,u)) (responseCalibrationJoinOuter k (y,v)) =
    (if x.2 0 = y.2 0 then
      conj (responseCalibrationOutsideColumn c r a B (mark (.inl 0)) b x.1) *
        responseCalibrationOutsideColumn c r a B (mark (.inl 1)) b y.1 else 0) *
      responseCalibrationPositionMiddleKernel c j ρ μ g r t s ω (fun i => mark (.inr i)) b u v := by
  have joinOuter (n : ℕ) (q : ResponseCalibrationOutsideMode) (z : Modes n) :
      responseCalibrationJoinOuter n (q,z) = Removal.join ((fun _ => q.1),q.2) z := by
    unfold responseCalibrationJoinOuter
    rw [MeasurableEquiv.trans_apply, joinEquiv_apply]
    rfl
  have h (i : Fin 5) :
      responseCalibrationMiddleMode ω (responseCalibrationJoinOuter l (x,u))
        (responseCalibrationJoinOuter k (y,v)) i =
      Sum.elim (fun z => (u.1 z,u.2 z)) (fun z => (v.1 z,v.2 z)) (ω.symm i) := by
    unfold responseCalibrationMiddleMode
    rw [joinOuter, joinOuter]
    cases ω.symm i <;> simp [Removal.join]
  unfold responseCalibrationPolarizedPositionKernel responseCalibrationPositionMiddleKernel
  dsimp only
  simp_rw [h]
  rw [joinOuter, joinOuter]
  have hq (n : ℕ) (q : ResponseCalibrationOutsideMode) (z : Modes n) :
      (Removal.join ((fun _ : Fin 1 => q.1),q.2) z).1 0 = q.1 ∧
        (Removal.join ((fun _ : Fin 1 => q.1),q.2) z).2 0 = q.2 0 := by
    change Fin.append (fun _ : Fin 1 => q.1) z.1 (Fin.castAdd n 0) = q.1 ∧
      Fin.append q.2 z.2 (Fin.castAdd n 0) = q.2 0
    simp only [Fin.append_left, and_self]
  rw [(hq l x u).1, (hq l x u).2, (hq k y v).1, (hq k y v).2]
  ring

end QG.Scalar.Fields
