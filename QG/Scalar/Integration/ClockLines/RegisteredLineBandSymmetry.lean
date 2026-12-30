import QG.Scalar.Integration.ClockLines.RegisteredLineBand
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineKeyAnalysis
import QG.Scalar.BlackHoles.Binding.Occupation.NativeHats
import QG.Oscillator.Dynamics

/-! Operators reducing the installed spectra commute with the native line analysis. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH ScalarModel.Null Recognition
open Scalar.Fields (bounded_commutes_of_events)
open Scalar.Binding.NativeHats (tent_affine_boundedBorel folded_boundedBorel)
open private forward_star from QG.Oscillator.Dynamics

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

theorem linePhase_commute (d : Canonical.BH.Compression x J s) (U : Op x.H)
    (hC : ∀ E, MeasurableSet E → Commute U (d.C.P E)) (t : ℝ) :
    Commute U (d.C.bounded (forward 1 (-t))) :=
  bounded_commutes_of_events d.C U hC (forwardBB 1 (-t))

/-- The orthogonal complement of the compression lies at zero, away
from the positive band. -/
theorem lineBand_event (d : Canonical.BH.Compression x J s) (j : ℕ) :
    Canonical.BH.bandProject d j = d.C.P (Icc (r j / 2) (2 * r j)) := by
  let E := Icc (r j / 2) (2 * r j)
  have hdis : E ∩ {0} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨he, rfl⟩
    have h : 0 < r j / 2 := by unfold r; positivity
    exact h.not_ge he.1
  have hz : d.C.P E * d.C.P {0} = 0 := by
    rw [← d.C.inter _ _ measurableSet_Icc (measurableSet_singleton _), hdis]
    exact ContinuousLinearMap.ext fun v => (lawZero d.C MeasurableSet.empty v).mp measure_empty
  have h : d.C.P E * (1 - d.P) = 0 := by
    calc
      _ = d.C.P E * (d.C.P {0} * (1 - d.P)) := congrArg (d.C.P E * ·) d.form.2.1.symm
      _ = 0 := by rw [← mul_assoc, hz, zero_mul]
  rw [mul_sub, mul_one] at h
  exact (sub_eq_zero.mp h).symm

/-- Commutation with measurable events of the two spectra and the compression
propagates through the wait, both multipliers, and the return. -/
theorem lineAnalyse_commute_of_band (d : Canonical.BH.Compression x J s) (j : ℕ)
    (Z : ℝ → Spectrum x.H) (U : Op x.H) (b z : ℝ)
    (hBand : Commute U (Canonical.BH.bandProject d j))
    (hC : ∀ E, MeasurableSet E → Commute U (d.C.P E))
    (hZ : ∀ E, MeasurableSet E → Commute U ((Z b).P E)) :
    Commute U (lineAnalyse s j d.C (Canonical.BH.bandProject d j) Z b z) := by
  let W := d.C.bounded (forward 1 (uStar s b))
  have hWait : Commute U W :=
    bounded_commutes_of_events d.C U hC (forwardBB 1 (uStar s b))
  have hReturn : Commute U W.adjoint := by
    dsimp only [W]
    rw [boundedAdj d.C (forwardBB _ _), forward_star]
    exact linePhase_commute d U hC (uStar s b)
  have hFraction : Commute U ((Z b).bounded (fun e => (folded (s.ζ j) e z : ℂ))) :=
    bounded_commutes_of_events (Z b) U hZ (folded_boundedBorel (s.ζ j) z)
  have hMass : Commute U (d.C.bounded (fun e => (tent ((e - b) / BH.weight s j) : ℂ))) :=
    bounded_commutes_of_events d.C U hC (tent_affine_boundedBorel b (BH.weight s j))
  exact (((hReturn.mul_right hFraction).mul_right hWait).mul_right hMass).mul_right hBand

theorem lineAnalyse_commute (d : Canonical.BH.Compression x J s) (j : ℕ)
    (Z : ℝ → Spectrum x.H) (U : Op x.H) (b z : ℝ)
    (hP : Commute U d.P)
    (hC : ∀ E, MeasurableSet E → Commute U (d.C.P E))
    (hZ : ∀ E, MeasurableSet E → Commute U ((Z b).P E)) :
    Commute U (lineAnalyse s j d.C (Canonical.BH.bandProject d j) Z b z) :=
  lineAnalyse_commute_of_band d j Z U b z
    ((hC _ measurableSet_Icc).mul_right hP) hC hZ

end QG.Scalar.Integration.RegisteredClockBlocks
