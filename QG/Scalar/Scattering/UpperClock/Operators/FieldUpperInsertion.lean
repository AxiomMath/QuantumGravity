import QG.Scalar.Scattering.UpperClock.Operators.FieldFrame
import QG.Scalar.Scattering.UpperClock.Operators.FieldUpperCell
import QG.Scalar.Scattering.Delay.FieldDelayClose
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionPowers

/-! The protected compression and the actual upper insertion act
on the positive split families, with no truncation of the output. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass RadialDelay UpperClock
open private flow_run_eq_of_entries from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
open private totalEntry_value_unique from QG.Scalar.Scattering.LowerClock.LowerClockSpliceEntry

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
  {p : Packets x} {A : CollisionData} {d : Design c M}

theorem fieldCompress {V : CellReserve.Data x M ϑ} (U : UpperClock.Data d V)
    (j : ℕ) (out : Bool) :
    let D := compress d V U.frame j
    FieldAction out (fieldFamilies x) (fieldFamilies x) D ∧
      FieldAction out (fieldFamilies x) (fieldFamilies x) D.adjoint := by
  have hL := fieldDelayLI x d j out
  have hP : FieldAction out (fieldFamilies x) (fieldFamilies x) (protectedSpace V U.frame j) :=
    FieldAction.families fun _ e v => fieldClose_zero _ (fieldProtected V U.frame j e v out)
  have h₁ := FieldAction.one out (fieldFamilies x)
  refine ⟨(h₁.sub hL).mul (h₁.sub hP), ?_⟩
  have hl : IsSelfAdjoint (LI x d j) := IsSelfAdjoint.of_nonneg (U.delay j).2.1
  dsimp only [compress]
  rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_sub, star_sub, star_one,
    (U.delay j).1.1.star_eq, hl.star_eq]
  exact (h₁.sub hP).mul (h₁.sub hL)

namespace FullCollisionCoreBounds

attribute [local irreducible] fullSignedRealization

/-- The signed upper flow is determined by its entries. Each mesh cell
uses the physical count evolution and its ordinary perturbation. -/
theorem fieldUpperInsertion (h : FullCollisionCoreBounds p A)
    (hr : OrdinaryBandReserve p A) (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} (U : UpperClock.Data d V)
    (out : Bool) (s : ℝ) :
    let x' := h.fullSignedRealization
    FieldAction out (fieldFamilies x') (fieldFamilies x') (unitaryOp (U.insert.run s)) := by
  let y := h.fullSignedRealization
  have hc : CompressionCount d V U.frame := fun j => (U.delay j).2.2.2.2.1
  have he : U.insert.run = (upperFullFlow (d := d) h (V := V) U.frame hc U.total).run := by
    apply flow_run_eq_of_entries _ _ U.compression
      (upperFullFlow_entries (d := d) h (V := V) U.frame hc U.total)
    rintro N u v a b ⟨f,hf,h₁⟩ ⟨g,hg,h₂⟩
    have e : f = g := funext fun j => totalEntry_value_unique (h₁ j) (h₂ j)
    subst g
    exact hf.unique hg
  rw [he]
  let G := upperFullGroup h U.frame hc U.total
  apply fieldAction_of_cells y M (unitaryOp (G.U s))
  · rw [show unitaryOp (G.U s) * y.F.energy.P (Iio (c.mass * M.B)) =
        y.F.energy.P (Iio (c.mass * M.B)) from ContinuousLinearMap.ext
          (upperFullGroup_fixes_below h U.frame hc U.total s)]
    exact fieldFamilies_energy y measurableSet_Iio out
  intro j
  have hr' : OrdinaryBandReserve h.fullSignedPackets A := by with_unfolding_all exact hr
  obtain ⟨hD,hDa⟩ := fieldCompress U j out
  have hC := h.fieldUpperCell U.frame hc U.total j hr' hrows out hD hDa s
  rw [show unitaryOp (G.U s) * cellProjection y M j =
      unitaryOp ((upperFullCellGroup h U.frame hc U.total j).U s) * cellProjection y M j
      from ContinuousLinearMap.ext (upperFullGroup_on_cell h U.frame hc U.total j s)]
  exact hC.mul (fieldFamilies_energy y (cellEvent_measurable c M j) out)

end FullCollisionCoreBounds
end QG.Scalar.Scattering
