import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOrdered
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeModePoint

/-! Original momentum-plane identification for cube rows below the occupation cap. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator

open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private wickVertexCubeEnumeration from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOccupation

private theorem wickVertexCubeFamily_modeSup {N : ℕ} (C : WickVertexCubeFamily N)
    (l : WickVertexCubeLabel N) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k a, ‖C.mode l k a‖ ≤ M := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  obtain ⟨M, hM, h⟩ := wickVertexCubeMode_uniform (C.patch l.cell)
    (by positivity : 0 < (2 : ℝ) ^ l.ring * (1 / (N : ℝ))) l.cell.val l.spin
  exact ⟨M, hM, h l.cosine⟩

private theorem wickVertexCubeFamily_modeMeasurable {N : ℕ} (C : WickVertexCubeFamily N)
    (l : WickVertexCubeLabel N) (a : Component) : Measurable (fun k => C.mode l k a) :=
  wickVertexCubeMode_measurable _ _ _ _ _ _ a

/-- A unit-profile translated row below the cap is exactly the original
spin-summed Cartesian contact with all spectator modes integrated. -/
theorem wickVertexCubeUncutPlane {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) (m cap : ℕ) (hm : m ≤ cap) (u v : H.E) :
    (∫ x, ⟪relativeEntry_countAnnihilation S (m+1)
        (relativeEntry_countProbe_memLp (C.amplitude (l 0)) x) u,
      countMiddleTranslate S hbar
        (relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1)
          (fun _ => 1)) x
        (relativeEntry_countAnnihilation S m
          (relativeEntry_countProbe_memLp (C.amplitude (l 2)) x) v)⟫_ℂ) / ((2 * Real.pi)^3 : ℝ) =
      ∫ p, relativeEntry_wickShellKernel (C.mode (l 0)) (C.mode (l 1)) (C.mode (l 2))
        (S.wave (2+m) u) (S.wave (1+m) v) p ∂relativeEntry_wickShellMeasure m := by
  let e := wickVertexCubeModes C l
  let l' (a : Fin (wickVertexCubeDimension l)) := ((wickVertexCubeEnumeration l).symm a).val
  have he (a) : Amplitude (e a) := C.amplitude (l' a)
  have hMeas (a c) : Measurable (fun k => e a k c) := wickVertexCubeFamily_modeMeasurable C (l' a) c
  choose M hM hBound using fun a => wickVertexCubeFamily_modeSup C (l' a)
  let K := ∑ a, M a
  have hK (a k c) : ‖e a k c‖ ≤ K :=
    (hBound a k c).trans (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ a))
  have hPlane := relativeEntry_wickOccupation_physicalPlane S hh e he
    (wickVertexCubeModes_pair C l) hMeas hK m cap hm
    (wickVertexCubeSlot l 0) (wickVertexCubeSlot l 1) (wickVertexCubeSlot l 2) u v
  have hSlot (j : Fin 3) : e (wickVertexCubeSlot l j) = C.mode (l j) := wickVertexCubeModes_slot C l j
  have hI := relativeEntry_wickShellKernel_integrable S m
    (he (wickVertexCubeSlot l 0)) (he (wickVertexCubeSlot l 1)) (he (wickVertexCubeSlot l 2))
    (hMeas (wickVertexCubeSlot l 0)) (hMeas (wickVertexCubeSlot l 1))
    (hK (wickVertexCubeSlot l 0)) (hK (wickVertexCubeSlot l 2)) u v
  have hCart := integral_prod _ hI
  rw [hSlot 0, hSlot 1, hSlot 2] at hCart
  rw [relativeEntry_wickShellMeasure, hCart]
  simpa only [wickVertexCubeColumns, hSlot, relativeEntry_wickShellKernel] using hPlane

end QG.Scalar.Fields
