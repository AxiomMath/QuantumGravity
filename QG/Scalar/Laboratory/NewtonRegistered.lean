import QG.Scalar.Fields.Newton.Cubic.NewtonKicks
import QG.Scalar.Laboratory.NewtonDirect
import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Laboratory.Paths.PathRegisteredPrice

/-! Newton calibration and physical entanglement on the common registered
slab, using the two short field comparisons before the full motion law. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Witness QG.Approximation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants}

variable {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)

theorem newton_slab_assigned :
    Assigned (D.final F p o) (D.factors F p o) :=
  (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2

variable (orders : QG.Scalar.Integration.RegisteredCutOrders (D.final F p o))
    (low : Fields.NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (opening : Fields.NewtonPositiveOpening (D.factors F p o) (D.background F p o)
      (lateShear c) completedSectors whiteBasis)
    (fit : NewtonTrialFits (D.background F p o) D.S D.δ
      (Fields.NewtonOneWaitComparison (D.field F p o) (D.background F p o) completedSectors))

include orders low opening fit

/-- The positive opening and seven one-wait comparisons at the sourced slab give the
physical calibration and the very same moving-kick test. -/
theorem newton_registered :
    let w := D.field F p o
    NewtonKicks w (D.background F p o) ∧ MeasuredG w c.G ∧ Canonical.signedTensor w := by
  intro w
  let e := D.background F p o
  have hf := newton_slab_assigned D F p o
  have protect : Canonical.BH.protectedCentres w e
      (Barriers.threshold c (D.e.bound * D.e.small)) := D.centres F p o le_rfl
  have kicks : NewtonKicks w e := Fields.newton_kicks_of_unplaced hf orders w e
    (lateShear c) completedSectors whiteBasis rfl protect low opening
  refine ⟨kicks, newton_calibration_of_kicks_and_terminal_rms w e kicks ?_⟩
  intro b q f E hCal
  have rays := Fields.newton_rays_of_comparison hf orders w e (lateShear c)
    completedSectors whiteBasis rfl (T := D.S) D.linearizes b q f E D.entranceSize
    (fit b q f E hCal)
  have terminal (z h : Label) (hz : Fields.NewtonTrial b q f E z h) : NewtonTerminalRMS w e z h :=
    rays.mono fun _ hy => hy z h hz
  exact ⟨fun i j => terminal _ _ (.inl ⟨i,j,rfl,rfl⟩),
    fun j => terminal _ _ (.inr (.inl ⟨j,rfl,rfl⟩)),
    terminal _ _ (.inr (.inr ⟨rfl,rfl⟩))⟩

/-- The opening supplies the comparison at 1/L and the centred graph
pays the signed wait. All prices are on the same registered final cut. -/
theorem entanglement_registered
    (upper : PathUpperCore (D.final F p o))
    (graph : ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0,
      PathOpeningGraph (D.field F p o) completedSectors l r) :
    Canonical.Entanglement (D.field F p o) c.G := by
  obtain ⟨kicks, cal⟩ := newton_registered D F p o orders low opening fit
  obtain ⟨C, hC, form⟩ := upper.form
  exact entanglement_of_gateLimits cal
    (gateLimits_of_openingGraph (newton_slab_assigned D F p o) (D.field F p o)
      (D.background F p o) kicks completedSectors (lateShear c) whiteBasis rfl rfl hC form
      (orders.inverse (1/2) (by norm_num)) graph)

end QG.Scalar.Laboratory
