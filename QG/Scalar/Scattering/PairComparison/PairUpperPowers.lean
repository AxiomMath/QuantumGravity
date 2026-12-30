import QG.Scalar.Scattering.PairComparison.PairUpperFlow
import QG.Scalar.Scattering.PairComparison.PairRadialEntries
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionPowers

/-! Joint energy and occupation estimates on the actual pair upper flow.
The frozen estimate is needed only above a fixed mesh cell. -/

noncomputable section
open Filter
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass RadialDelay UpperClock
open private upperCellClipEstimate_of_groups from QG.Scalar.Scattering.UpperClock.Operators.UpperClipAssembly
open private flow_run_eq_of_entries from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
open private totalEntry_value_unique from QG.Scalar.Scattering.LowerClock.LowerClockSpliceEntry

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
    {p : Packets x} {A : CollisionData} {width : ℕ → Option ℝ}
    {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    (F : CellFrame.Data x M X) (hc : CompressionCount d V F) (T : Carrier x ϑ width)

include g in
private theorem pairUpperCell_clip (j : ℕ) {W : Op x.H} {C : ℝ}
    (hW : IsSelfAdjoint W) (hcompat : UpperClipCompatible d V F T j W)
    (hC : 0 ≤ C) (hcomm : RadialCommutator x (c.mass * M.edge (j+1)) W C)
    (s : ℝ) (v : x.H.E) :
    ‖W ((pairUpperCellGroup p A hA F hc T j).U s v)‖ ≤
      Real.exp (C * ‖T.op‖ * |s|) * ‖W v‖ := by
  obtain ⟨S,hS,hcore⟩ := pairUpperCellGroup_graphCore p A hA F hc T j
  refine radialCore_norm_le _ hS hcore W (mul_nonneg hC (norm_nonneg _)) ?_ s v
  intro u hu y hy
  rw [hy.unique (pairUpperCellGroup_derivative p A hA g
    (pairClock_lift_graph p A hA g) F hc T j ⟨u,hu⟩)]
  exact upperCellAction_clip g F hc T j hW hcompat hC hcomm ⟨u,hu⟩

include g in
theorem pairUpperGroup_graphs (s : ℝ) :
    GraphControl x.F.energy ((pairUpperGroup p A hA F hc T).U s) ∧
      DS.jointPowers x.F ((pairUpperGroup p A hA F hc T).U s) := by
  let U := (pairUpperGroup p A hA F hc T).U s
  let G (j : ℕ) := (pairUpperCellGroup p A hA F hc T j).U s
  have hagree := fun j => pairUpperGroup_on_cell p A hA F hc T j s
  have hcell (j : ℕ) : Commute (unitaryOp U) (cellProjection x M j) :=
    ContinuousLinearMap.ext fun v =>
      (hagree j v).trans (pairUpperGroup_projection p A hA F hc T j s v).symm
  refine upper_graphs_of_cell_clip (x := x) (M := M) U hcell
    (pairUpperGroup_fixes_below p A hA F hc T s)
    (upperCellClipEstimate_of_groups (x := x) M U G hagree
      (fun j => pairUpperCellGroup_commutes_cell p A hA F hc T j s) ?_ ?_)
  · intro j r
    have hhigh : 0 < M.edge (j+1) := M.low.trans_le
      (M.first ▸ M.ordered.monotone (Nat.zero_le (j+1)))
    obtain ⟨B,hB,hentry⟩ := pairRadialEntries_number g hA (mul_pos (planck_pos c) hhigh).le
    obtain ⟨C,hC,hcomm⟩ := radialEntries_commutator r
    refine ⟨Real.exp (C * B * ‖T.op‖ * |s|), Real.exp_nonneg _,fun L v => ?_⟩
    exact pairUpperCell_clip g hA F hc T j (radialClip_selfAdjoint _ _ _ _)
      (upperClipCompatible_number d V F T j L r) (mul_nonneg hC hB)
      (hcomm hB hentry L) s v
  · intro r
    obtain ⟨B,hB,hentry⟩ := pairRadialEntries_frozen g hA
    obtain ⟨C,hC,hcomm⟩ := radialEntries_commutator r
    refine ⟨Real.exp (C * B * ‖T.op‖ * |s|), Real.exp_nonneg _,?_⟩
    filter_upwards [upperFrozenCompression_eventually_cell M,
      (M.unbounded.comp (tendsto_add_atTop_nat 1)).eventually hentry] with j hj he
    intro L v
    exact pairUpperCell_clip g hA F hc T j (radialClip_selfAdjoint _ _ _ _)
      (upperClipCompatible_frozen d V F T j L r hj.1 hj.2) (mul_nonneg hC hB)
      (hcomm hB he L) s v

/-- Uniqueness on the prescribed core also identifies the insertion
when the delay data are supplied by a continuation construction. -/
theorem pairUpper_run (U : UpperClock.Data d V) :
    U.insert.run = (pairUpperFlow p A hA g U.frame
      (show CompressionCount d V U.frame from fun j => (U.delay j).2.2.2.2.1) U.total).run := by
  apply flow_run_eq_of_entries _ _ U.compression (pairUpperFlow_entries p A hA g U.frame _ U.total)
  rintro N u v a b ⟨f,hf,h₁⟩ ⟨k,hk,h₂⟩
  have e : f = k := funext fun j => totalEntry_value_unique (h₁ j) (h₂ j)
  subst k
  exact hf.unique hk

include g hA in
theorem pairUpperInsertion_graphs (U : UpperClock.Data d V) (s : ℝ) :
    GraphControl x.F.energy (U.insert.run s) ∧ DS.jointPowers x.F (U.insert.run s) := by
  rw [pairUpper_run g hA U]
  exact pairUpperGroup_graphs g hA U.frame (fun j => (U.delay j).2.2.2.2.1) U.total s

end QG.Scalar.Scattering
