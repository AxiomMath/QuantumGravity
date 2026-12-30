import QG.Scalar.Scattering.UpperClock.Operators.UpperGeneratorClip
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenJump
import QG.Scalar.Scattering.UpperClock.Operators.UpperClipAssembly
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionFlow
import QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

/-! Uniform clipped propagation on the upper tail and individual estimates
on the finite prefix give graph control of the specified upper flow. -/

noncomputable section
open Filter
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass RadialDelay UpperClock
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
open private flow_run_eq_of_entries from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
open private totalEntry_value_unique from QG.Scalar.Scattering.LowerClock.LowerClockSpliceEntry

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {M : UpperMesh} {ϑ : Cutoff} {d : Design c M} {width : ℕ → Option ℝ}
variable (h : FullCollisionCoreBounds p A)

attribute [local irreducible] FullCollisionCoreBounds.fullSignedRealization

variable {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}

theorem upperFullGroup_graphs (hr : OrdinaryBandReserve p A) (hfr : UpperFrozenReserve p A)
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width)
    (s : ℝ) :
    GraphControl h.fullSignedRealization.F.energy
      ((upperFullGroup (d := d) h (V := V) F hc T).U s) ∧
    DS.jointPowers h.fullSignedRealization.F
      ((upperFullGroup (d := d) h (V := V) F hc T).U s) := by
  -- The reserves depend on packet data preserved by the installation.
  have hr' : OrdinaryBandReserve h.fullSignedPackets A := by
    with_unfolding_all exact hr
  have hfr' : UpperFrozenReserve h.fullSignedPackets A := by
    with_unfolding_all exact hfr
  have g := h.fullSignedRealization_generator
  refine upperFullGroup_graphs_of_clips (d := d) h (V := V) F hc T s ?_ ?_
  · intro j r
    have hhigh : 0 < M.edge (j+1) := M.low.trans_le
      (M.first ▸ M.ordered.monotone (Nat.zero_le (j+1)))
    obtain ⟨B,hB,hentry⟩ := radialEntries_number (installedBounds h) g hr'
      (mul_pos (planck_pos c) hhigh).le
    obtain ⟨C,hC,hcomm⟩ := radialEntries_commutator r
    refine ⟨Real.exp (C * B * ‖T.op‖ * |s|), Real.exp_nonneg _,fun L v => ?_⟩
    exact upperFullCellGroup_clip (d := d) h (V := V) F hc T j (radialClip_selfAdjoint _ _ _ _)
      (upperClipCompatible_number d V F T j L r) (mul_nonneg hC hB)
      (hcomm hB hentry L) s v
  · intro r
    obtain ⟨B,hB,hentry⟩ := radialEntries_frozen (installedBounds h) g hfr'
    obtain ⟨C,hC,hcomm⟩ := radialEntries_commutator r
    refine ⟨Real.exp (C * B * ‖T.op‖ * |s|), Real.exp_nonneg _,?_⟩
    filter_upwards [upperFrozenCompression_eventually_cell M,
      (M.unbounded.comp (tendsto_add_atTop_nat 1)).eventually hentry] with j hj he
    intro L v
    exact upperFullCellGroup_clip (d := d) h (V := V) F hc T j (radialClip_selfAdjoint _ _ _ _)
      (upperClipCompatible_frozen d V F T j L r hj.1 hj.2) (mul_nonneg hC hB)
      (hcomm hB he L) s v

/-- The canonical upper entries determine the entire flow. Thus the bounds
apply in particular to the insertion selected by the continuation lists. -/
theorem upperInsertion_graphs (hr : OrdinaryBandReserve p A) (hfr : UpperFrozenReserve p A)
    (U : UpperClock.Data d V) (s : ℝ) :
    GraphControl h.fullSignedRealization.F.energy (U.insert.run s) ∧
      DS.jointPowers h.fullSignedRealization.F (U.insert.run s) := by
  have hc : CompressionCount d V U.frame := fun j => (U.delay j).2.2.2.2.1
  have he : U.insert.run = (upperFullFlow (d := d) h (V := V) U.frame hc U.total).run := by
    apply flow_run_eq_of_entries _ _ U.compression
      (upperFullFlow_entries (d := d) h (V := V) U.frame hc U.total)
    rintro N u v a b ⟨f,hf,h₁⟩ ⟨g,hg,h₂⟩
    have e : f = g := funext fun j => totalEntry_value_unique (h₁ j) (h₂ j)
    subst g
    exact hf.unique hg
  rw [he]
  exact upperFullGroup_graphs (d := d) h (V := V) hr hfr U.frame hc U.total s

end QG.Scalar.Scattering
