import QG.Scalar.Laboratory.Communication.Offers.DatedColumns
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeList
import QG.Scalar.Laboratory.Communication.Offers.TrajectoryRows

/-! Dated column tests of one preset. The dial and the two flags are
read on the same differentiated path at every guarded opening. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Program Ordinary Dials Pilot Opening Compared branch)
open PresetTable (means gates slots)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {n j : ℕ}

structure DatedRun (E : Equipment w (physicalS j) n) (D : Ordinary E.modes)
    (install : Program → State x.H) (s : Preset) (ρ : State x.H) (δ : ℝ) where
  C : Circle D (physicalS j) δ (means E install s) (gates E install s) (slots E install s)
  G : ℝ → Unitary x.H x.H
  J : Unitary x.H x.H
  gauge : QG.Scalar.Laboratory.LabWorkingGauge E.modes J
  drive : uses C (StageParity.drive D (physicalS j))
  derivative : GateDerivative C G
  initial : ∀ v, G (-1) v = v
  before : ∀ a ∈ Icc (-physicalS j) (4 * physicalS j),
    DatedBefore D j (means E install s) J G ρ a δ
  main : ∀ {L : Pilot (StageIndex n)} {W : Dials E.modes L} {o : Opening E.modes}
    {tag : ℤ} {t : ℝ} (M : Compared D o W n (physicalS j) tag t) {enabled : Bool},
    t ∈ Icc (-physicalS j) (4 * physicalS j) →
    (∀ v, G (t / physicalS j) (D.V 0 v) = D.V 0 v) →
    PilotOffer D (means E install s) (physicalS j) t enabled M.write M.row →
    (∀ l f, M.row l f ∈ E.ordinaryRows) →
    ∀ a ∈ Icc t (4 * physicalS j),
      DatedBranches D j (means E install s) J G ρ t a δ enabled M.write (branch o)
  trial : ∀ {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    {L : Pilot (StageIndex n)} {W : Dials E.modes L} {o : Fresh E.modes press}
    {tag : ℤ} {t : ℝ} (M : ComparedTrial D o W n (physicalS j) tag t) {enabled : Bool},
    t ∈ Icc (-physicalS j) (4 * physicalS j) →
    (∀ v, G (t / physicalS j) (D.V 0 v) = D.V 0 v) →
    PilotOffer D (means E install s) (physicalS j) t enabled M.write M.row →
    (∀ l f, M.row l f ∈ E.ordinaryRows) →
    ∀ a ∈ Icc t (4 * physicalS j),
      DatedBranches D j (means E install s) J G ρ t a δ enabled M.write (freshBranch o)

end QG.Scalar.Measurements.Laboratory
