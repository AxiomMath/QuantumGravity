import QG.Scalar.Scattering.PairComparison.PairUpperPowers
import QG.Scalar.Scattering.PairComparison.PairFieldGroup
import QG.Scalar.Scattering.UpperClock.Operators.UpperDelayProtection
import QG.Scalar.Scattering.UpperClock.Operators.FieldUpperInsertion

/-! The original pair prescription, with the fitted physical reserve,
the two protected frame ranges and the signed delays. -/

noncomputable section
open Filter Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialDelay UpperClock LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
    {p : Packets x} {A : CollisionData} {d : Design c M} {V : CellReserve.Data x M ϑ}

def pairUpperData (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    (R : Fit d V) (F : CellFrame.Data x M R.X) (hC : 1 ≤ V.blocks.Eres) :
    UpperClock.Data d V := by
  let T := occupationRadialCarrier x ϑ (fun n => some (d.d n)) (fun n => by
    exact ⟨(d.d_bounds n).1, (d.d_bounds n).2.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg n)))⟩)
  have hc : CompressionCount d V F := upperCompression_count F
  refine {
    fit := R
    frame := F
    total := T
    insert := pairUpperFlow p A hA g F hc T
    compression := pairUpperFlow_entries p A hA g F hc T
    fixed := fun j => pairUpperGroup_fixes_protected p A hA F hc T j
      (protectedSpace_projection (V := V) F j).2 1
    cells := ?_
    below := fun v => ⟨pairUpperGroup_fixes_below p A hA F hc T 1 v,
      frame_swap_fixes_below F v, R.fixes_below v⟩
    delay := ?_ }
  · intro j
    refine ⟨protectedSpace_projection F j, (delayLI_bounds x d j).1, (delayLI_bounds x d j).2,
      delayLI_protected_zero F hC j, hc j, protectedSpace_decays F j, fun out v => ?_⟩
    exact (delayLI_free_tendsto x d j v).mono_left
      (by cases out; exacts [atBot_le_cocompact, atTop_le_cocompact])
  · intro j
    exact ContinuousLinearMap.ext fun v => (pairUpperGroup_on_cell p A hA F hc T j 1 v).trans
      (pairUpperGroup_projection p A hA F hc T j 1 v).symm

/-- All cells act on the split families at both time ends, at any
signed group parameter, including the inverse comparison. -/
theorem fieldPairUpperInsertion (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    (U : UpperClock.Data d V) (out : Bool) (s : ℝ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (U.insert.run s)) := by
  have hc : CompressionCount d V U.frame := fun j => (U.delay j).2.2.2.2.1
  rw [pairUpper_run g hA U]
  let G := pairUpperGroup p A hA U.frame hc U.total
  apply fieldAction_of_cells x M (unitaryOp (G.U s))
  · rw [show unitaryOp (G.U s) * x.F.energy.P (Iio (c.mass * M.B)) =
        x.F.energy.P (Iio (c.mass * M.B)) from ContinuousLinearMap.ext
          (pairUpperGroup_fixes_below p A hA U.frame hc U.total s)]
    exact fieldFamilies_energy x measurableSet_Iio out
  intro j
  obtain ⟨hD,hDa⟩ := fieldCompress U j out
  have hC := fieldPairUpperCell p A hA U.frame hc U.total j out hD hDa s
  rw [show unitaryOp (G.U s) * cellProjection x M j =
      unitaryOp ((pairUpperCellGroup p A hA U.frame hc U.total j).U s) * cellProjection x M j
      from ContinuousLinearMap.ext (pairUpperGroup_on_cell p A hA U.frame hc U.total j s)]
  exact hC.mul (fieldFamilies_energy x (cellEvent_measurable c M j) out)

end QG.Scalar.Scattering
