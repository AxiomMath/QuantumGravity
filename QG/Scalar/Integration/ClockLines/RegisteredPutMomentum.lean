import QG.Scalar.Integration.Placement.RegisteredClockBlockActions
import QG.Scalar.Integration.ClockLines.RegisteredLineCharacters
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFirstCopies

/-! Translation invariance of the full placed clock cut implies invariance
under all physical momentum events. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Recognition Witness Boson
open private momentumSpectral from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Invariance of the placed cut range under physical translations implies
invariance under every measurable spatial charge projection. -/
theorem putMomentum_of_translate (Z : RegisteredClockBlocks) (c : Constants) (j : ℕ)
    (hj : Z.s.floor ≤ j)
    (ht : ∀ Y, MapsTo (Canonical.SpatialInput.translate (elementaryInputs c).witness Y)
      (Z.cutRange j) (Z.cutRange j))
    (U : Set Space3) (hU : MeasurableSet U) :
    MapsTo ((elementaryInputs c).witness.F.charge.P (Prod.snd ⁻¹' U))
      (Z.cutRange j) (Z.cutRange j) := by
  let x := (elementaryInputs c).witness
  let E := momentumSpectral x
  let V : Unitary completedHilbert completedHilbert :=
    LinearIsometryEquiv.refl ℂ completedHilbert.E
  let Q := Z.Q V j
  have hRange : Set.range Q = Z.cutRange j := Z.range_Q V hj
  have hFix {w : completedHilbert.E} (hw : w ∈ Z.cutRange j) : Q w = w := by
    have hw' : w ∈ Set.range Q := hRange.symm ▸ hw
    obtain ⟨a, rfl⟩ := hw'
    exact DFunLike.congr_fun (Z.project V j).2 a
  let W := (fun k : Space3 => (c.hbar / c.length) • k) ⁻¹' U
  have hW : MeasurableSet W := ((measurable_const (a := c.hbar / c.length)).smul measurable_id) hU
  change MapsTo (x.F.charge.P (Prod.snd ⁻¹' U)) (Z.cutRange j) (Z.cutRange j)
  rw [← QG.Scalar.Binding.BindingFirstCopies.momentum_cut_eq x U]
  change MapsTo (E.P W) (Z.cutRange j) (Z.cutRange j)
  intro v hv
  let := E.finite v
  let J : Lp ℂ 2 (E.law v) →L[ℂ] completedHilbert.E :=
    ((fromSpectral E).repr v).iso.toContinuousLinearMap
  have hEval (f : Space3 → ℂ) (hf : IsBoundedBorel f) :
      J (sqRep (E.law v) f) = E.bounded f v :=
    (boundedEval E hf v).symm
  have hQJ : Q.comp J = J := by
    apply onTotal (lineCharacters.total (E.law v))
    intro Y
    have hY : J (sqRep (E.law v) (lineCharacters.val Y)) =
        Canonical.SpatialInput.translate x Y v :=
      (hEval _ (lineCharacters.bb Y)).trans (DFunLike.congr_fun (lineCharacters_translate x Y) v)
    rw [ContinuousLinearMap.comp_apply, hY]
    exact hFix (ht Y hv)
  have hInd : J (sqRep (E.law v) (ind W)) = E.P W v :=
    (hEval _ (indBB hW)).trans (DFunLike.congr_fun (boundedInd E hW) v)
  have hFixed : Q (E.P W v) = E.P W v := by
    rw [← hInd]
    exact DFunLike.congr_fun hQJ (sqRep (E.law v) (ind W))
  exact hRange ▸ (show E.P W v ∈ Set.range Q from ⟨E.P W v, hFixed⟩)

end QG.Scalar.Integration.RegisteredClockBlocks
