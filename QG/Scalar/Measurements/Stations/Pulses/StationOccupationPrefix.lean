import QG.Scalar.Measurements.Stations.Pulses.StationOccupation
import QG.Scalar.Measurements.Stations.Writing.StationFlagPrefix

/-! The actual writer and reader preserve their bounded bank projections. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record envelope groupAt)
open private stationEvolved_pull_fixed stationEnvelope_commutes
  from QG.Scalar.Measurements.Stations.Writing.StationFlagPrefix

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {C₅ : Encoder} {E : Code k C₅} {θ : P.box}

def stationWriterGroups (k : Scale N) (j : Fin k.s) : Finset k.Ports :=
  groupAt k j none

theorem stationWriterGroups_cover (k : Scale N) (i : k.Ports) :
    ∃ j, i ∈ stationWriterGroups k j :=
  ⟨i.2.1, by simp [stationWriterGroups, groupAt]⟩

private theorem stationWriterGroups_disjoint (k : Scale N) :
    Pairwise fun j l => Disjoint (stationWriterGroups k j) (stationWriterGroups k l) := by
  intro j l h
  refine Finset.disjoint_left.mpr fun i hi hil => h ?_
  simp only [stationWriterGroups, groupAt, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hi hil
  exact hi.symm.trans hil

def stationWriterCaps (k : Scale N) (C : ℝ) (j : Fin k.s) : ℕ :=
  max ⌊C*k.m/k.s⌋₊ (2*k.level*(stationWriterGroups k j).card)

abbrev stationWritingBank (W : Writer w S P A E θ L C) : Submodule ℂ W.lab.equipment.E :=
  stationOccupationSpace W.flagStock (stationWriterGroups k) (stationWriterCaps k C)

theorem stationWritingBank_free (W : Writer w S P A E θ L C) (s : ℝ) :
    let Q := W.lab.split.right.pull (stationWritingBank W).starProjection
    pullOp (W.lab.free s) Q = Q :=
  stationPullOp_of_commutes (stationOccupation_free_commutes W.flagStock _ _ s)

theorem stationWritingBank_prefix (W : Writer w S P A E θ L C) {t : ℝ}
    (ht : t ∈ Icc 0 (3*L*W.σ)) :
    let Q := W.lab.split.right.pull (stationWritingBank W).starProjection
    pullOp (W.U t) Q = Q := by
  let Q := W.lab.split.right.pull (stationWritingBank W).starProjection
  have hp : pulse W.h W.σ := W.length.2.2.1
  have hV : Continuous W.F := by
    rw [W.program]
    exact (stationEnvelope_smooth hp L (2 * W.σ) _).continuous
  apply stationEvolved_pull_fixed W.actual hV.continuousOn Q
    (stationOccupation_free_commutes W.flagStock _ _) _ ht
  intro s _
  rw [W.program]
  apply stationEnvelope_commutes
  exact Commute.sum_right _ _ Q fun j _ =>
    (Commute.one_right Q).add_right
      (stationOccupation_cut_commutes W.flagStock W.T (cap := stationWriterCaps k C)
        (stationWriterGroups_disjoint k)
        (le_max_left _ _) (W.flagExchange j) (W.cuts j).1)

variable {T : PilotPlan w P N L C}

theorem stationReaderGroups_cover (i : A.layout.Ports) :
    ∃ j, i ∈ A.layout.group j :=
  ⟨(i.2.1, i.2.2, i.1.1), by simp⟩

private theorem stationReaderGroups_disjoint (A : Slots P k) :
    Pairwise fun j l => Disjoint (A.layout.group j) (A.layout.group l) := by
  intro j l h
  refine Finset.disjoint_left.mpr fun i hi hil => h ?_
  rw [StationRows.Layout.mem_group] at hi hil
  exact Prod.ext (hi.1.symm.trans hil.1) (Prod.ext (hi.2.1.symm.trans hil.2.1) (hi.2.2.symm.trans hil.2.2))

abbrev stationReadingBank (D : Reader w S A T) (M : Mask) (r : Record) :
    Submodule ℂ D.lab.equipment.E :=
  stationOccupationSpace (D.flagStock M r) A.layout.group (fun _ => ⌊C*k.cols⌋₊)

theorem stationReadingBank_prefix (D : Reader w S A T) (M : Mask) (r : Record)
    (hr : r ∈ T.records) {t : ℝ} (ht : t ∈ Icc (L*T.finish) (L*P.time)) :
    let Q := D.lab.split.right.pull (stationReadingBank D M r).starProjection
    pullOp (D.U M r t) Q = Q := by
  let B := D.flagStock M r
  let Q := D.lab.split.right.pull (stationReadingBank D M r).starProjection
  have hV : Continuous (receiveDrive D M r) := by
    unfold receiveDrive authorizedSwitch
    apply continuous_finsetSum
    intro i _
    split
    · exact (stationEnvelope_smooth D.pulseLaw L (D.date r i) _).continuous
    · exact continuous_const
  apply stationEvolved_pull_fixed (D.evolve M r hr) hV.continuousOn Q
    (stationOccupation_free_commutes B _ _) _ ht
  intro s _
  unfold authorizedSwitch
  apply Commute.sum_right
  intro i _
  split
  · apply stationEnvelope_commutes
    exact (Commute.one_right Q).add_right
      (stationOccupation_cut_commutes B (D.frame r i) (cap := fun _ => ⌊C*k.cols⌋₊)
        (stationReaderGroups_disjoint A)
        le_rfl (D.flagExchange M r hr i)
        (readerRetune_selfAdjoint (D.retune M r i) (D.setup r hr i).2.2.2.1))
  · exact Commute.zero_right _

end QG.Scalar.Measurements.Stations
