import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

/-! The two moving reads of the selected partner walk before installation. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Recognition
open QG.Scalar.Microscopic (openingTurn openingTurn_shape visitFractional_boundedBorel
  visitFractional_entry_norm_le visitLastTurn_boundedBorel visitLastTurn_entry_norm_le)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private op_le_apply symbol_le_apply free_le bounded_continuous forward_continuous
  fractional_continuous lastTurn_continuous lifted_action from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open private projection_norm_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {g : Gates F d} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ} {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}
  (T : PartnerWalk.Data Y P) (exit : Option ℕ → Op x.H)

/-- Read the resident slot or the departed sector of the original partner walk. -/
def rawMoving (z : QG.ScalarModel.BH.IdleLaw.Slot) (t : ℝ) (l : Option D.Index) (v : T.K.E) : x.H.E :=
  match z with
  | .resident i m k =>
      if h : 0 < m ∧ k < dimension d m then
        (T.body m ⟨k, h.2⟩ l).adjoint (T.ongoing openingTurn t i v)
      else 0
  | .departed i outcome =>
      if l.isSome then 0
      else x.F.free (c.length * t) (exit outcome (T.lastSector openingTurn t i v))

private theorem openingTurn_measurable : Measurable openingTurn :=
  (openingTurn_shape.2.1 0).continuous.measurable

private theorem rawTurn_le (t : ℝ) (i : Fin 2) (v : T.K.E) :
    ‖T.turnComponent openingTurn t i v‖ ≤ ‖v‖ :=
  symbol_le_apply T.circle (visitFractional_boundedBorel openingTurn_measurable _ _ _)
    (fun _ => visitFractional_entry_norm_le _ _ _ _ _) v

private theorem rawOngoing_le (t : ℝ) (i : Fin 2) (v : T.K.E) :
    ‖T.ongoing openingTurn t i v‖ ≤ ‖v‖ := by
  unfold PartnerWalk.Data.ongoing
  refine (op_le_apply _ ((QG.Scalar.Records.projector_star T.empty).one_sub.norm_le _) _).trans ?_
  exact (symbol_le_apply _ (forwardBB _ _) (fun _ => (forwardNorm _ _ _).le) _).trans
    (rawTurn_le T t i v)

private theorem rawLast_le (t : ℝ) (i : Fin 3) (v : T.K.E) :
    ‖T.lastSector openingTurn t i v‖ ≤ 2 * ‖v‖ := by
  have hE : ‖T.empty.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact T.empty.norm_toContinuousLinearMap_le
  unfold PartnerWalk.Data.lastSector
  calc
    _ ≤ ∑ j : Fin 2, ‖Y.emitted.bounded (fun u => lastTurn openingTurn (t / period d) u i j)
        (T.empty.toContinuousLinearMap.adjoint (T.turnComponent openingTurn t j v))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin 2, ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (symbol_le_apply _ (visitLastTurn_boundedBorel openingTurn_measurable _ _ _)
        (fun _ => visitLastTurn_entry_norm_le _ _ _ _ _) _).trans
        ((op_le_apply _ hE _).trans (rawTurn_le T t j v))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The resident read is contractive, and the departed read has two last-sector terms. -/
theorem rawMoving_le (h : ∀ i, Body.project (exit i)) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (t : ℝ) (l : Option D.Index) (v : T.K.E) :
    ‖rawMoving T exit z t l v‖ ≤ 2 * ‖v‖ := by
  cases z with
  | resident i m k =>
      by_cases hm : 0 < m ∧ k < dimension d m
      · have hBody : ‖(T.body m ⟨k, hm.2⟩ l).adjoint‖ ≤ 1 := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          by_cases hl : PartnerWalk.legal s m l
          · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            intro u
            rw [T.isometry m ⟨k, hm.2⟩ l hl u, one_mul]
          · rw [T.invalid m ⟨k, hm.2⟩ l hl, norm_zero]
            exact zero_le_one
        simp only [rawMoving, dite_eq_left hm]
        exact ((op_le_apply _ hBody _).trans (rawOngoing_le T t i v)).trans
          (by linarith [norm_nonneg v])
      · simp [rawMoving, hm]
  | departed i outcome =>
      cases l with
      | none =>
          simpa [rawMoving] using (free_le (c.length * t) _).trans
            ((projection_norm_le _ (h outcome) _).trans (rawLast_le T t i v))
      | some l => simp [rawMoving]

/-- Measurable time and an a.e. strongly measurable input give an a.e. strongly
measurable moving read for each slot and carried label. -/
theorem rawMoving_measurable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (l : Option D.Index)
    {t : Z → ℝ} (ht : Measurable t) {u : Z → T.K.E} (hu : AEStronglyMeasurable u ν) :
    AEStronglyMeasurable (fun q => rawMoving T exit z (t q) l (u q)) ν := by
  have hTurn (i : Fin 2) :
      AEStronglyMeasurable (fun q => T.turnComponent openingTurn (t q) i (u q)) ν := by
    refine lifted_action (T := fun v b => T.turnComponent openingTurn b i v)
      (fun _ => ContinuousLinearMap.continuous _) ?_ ht hu
    intro v
    exact (bounded_continuous T.circle
      (fun _ => visitFractional_boundedBorel openingTurn_measurable _ _ _)
      (fun _ _ => visitFractional_entry_norm_le _ _ _ _ _)
      (fun y => (fractional_continuous openingTurn y i 0).comp (continuous_id.div_const _))
      v).stronglyMeasurable
  cases z with
  | resident i m k =>
      by_cases hm : 0 < m ∧ k < dimension d m
      · have hE := lifted_action (T := fun v b => T.energy.bounded (forward 1 b) v)
          (fun _ => ContinuousLinearMap.continuous _)
          (fun v => (bounded_continuous T.energy (forwardBB 1)
            (fun b y => (forwardNorm 1 b y).le)
            (fun y => by unfold forward; fun_prop) v).stronglyMeasurable)
          ht (hTurn i)
        have hQ := ((1 - projector T.empty) : Op T.K).continuous.comp_aestronglyMeasurable hE
        simpa [rawMoving, hm, PartnerWalk.Data.ongoing] using
          (T.body m ⟨k, hm.2⟩ l).adjoint.continuous.comp_aestronglyMeasurable hQ
      · simp [rawMoving, hm, aestronglyMeasurable_const]
  | departed i outcome =>
      cases l with
      | some l => simp [rawMoving, aestronglyMeasurable_const]
      | none =>
          have hLast : AEStronglyMeasurable (fun q => T.lastSector openingTurn (t q) i (u q)) ν := by
            unfold PartnerWalk.Data.lastSector
            apply Finset.aestronglyMeasurable_fun_sum
            intro j _
            refine lifted_action (T := fun v b => Y.emitted.bounded
              (fun y => lastTurn openingTurn (b / period d) y i j) v)
              (fun _ => ContinuousLinearMap.continuous _) ?_ ht
              (T.empty.toContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable (hTurn j))
            intro v
            exact (bounded_continuous Y.emitted
              (fun _ => visitLastTurn_boundedBorel openingTurn_measurable _ _ _)
              (fun _ _ => visitLastTurn_entry_norm_le _ _ _ _ _)
              (fun y => (lastTurn_continuous openingTurn y i j).comp (continuous_id.div_const _))
              v).stronglyMeasurable
          have hFree := lifted_action (T := fun v b => x.F.free b v)
            (fun _ => ContinuousLinearMap.continuous _)
            (fun v => (forward_continuous x.F.energy c.hbar v).stronglyMeasurable)
            ((measurable_const (a := c.length)).mul ht)
            ((exit outcome).continuous.comp_aestronglyMeasurable hLast)
          simpa [rawMoving] using hFree

variable {w : Field x} {f : Factors x} {J : ℝ} {sys : Canonical.BH.System w f J F}

/-- The installed stationary opening uses this same turn and the given exit. -/
theorem rawMoving_installed (A : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family sys)
    (k : Canonical.BH.IdleLaw.Live sys) (E : Canonical.BH.IdleLaw.Exit (A.table.atKey k))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (t : ℝ) (l : Option (A.table.atKey k).partnerFrame.Index)
    (v : (A.table.atKey k).transport.K.E) :
    rawMoving (A.table.atKey k).transport E.Z z t l v =
      Canonical.BH.IdleLaw.moving (A.table.atKey k) E z t l v := rfl

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
