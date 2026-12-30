import QG.Scalar.Integration.Placement.RegisteredOccupiedInputs
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalEmissionHeads

/-! Build the physical 8r reserve from the occupied projections, then
build the 16r source from the supplied complete mixed dyad. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.BindingRanges (emissionPrice)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalEmbed
  physicalLevel_reads embedSource_momentum)
open QG.Scalar.Microscopic.PhysicalSecondColumns (dyadLevel dyad)
open private physicalLevel_mem from QG.Scalar.BlackHoles.Microscopic.Emission.RadialPhysicalChains

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

variable (O : RegisteredOccupiedInputs D)

private theorem occupiedBall_subset (i : QG.Scalar.Microscopic.EmissionBanks.Key) :
    Metric.ball (0 : Space3) (QG.Scalar.Binding.MovingVacancyGeometry.recoilRadius i.2) ⊆
      Metric.ball 0 (QG.Scalar.Microscopic.EmissionBanks.radius i) := by
  rcases i with ⟨out, j⟩
  apply Metric.ball_subset_ball
  have hj : 0 < r j := by unfold r; positivity
  cases out <;> simp [QG.Scalar.Binding.MovingVacancyGeometry.recoilRadius, QG.Scalar.Microscopic.EmissionBanks.radius, emissionPrice] <;>
    linarith

/-- The exact occupied range fits both bank radii. Use its false levels
to supply the 8r branch before choosing the full mixed chain. -/
def registeredEmissionInitialSources : PhysicalSources X where
  source i :=
    { space := (O.Q i.2).range
      positiveNumber := O.heads.positiveNumber i.2
      recoil := fun v => QG.Scalar.Microscopic.momentumCut_of_subset Metric.isOpen_ball.measurableSet
        Metric.isOpen_ball.measurableSet (occupiedBall_subset i) (O.heads.recoil i.2 v)
      momentum := O.heads.momentum i.2
      sign := O.heads.sign i.2
      mate := O.heads.mate i.2
      rotation := O.heads.rotation i.2 }
  closed i := ContinuousLinearMap.IsIdempotentElem.isClosed_range (O.heads.project i.2).2

section Mixed

variable {x : Realized c} (S₀ : PhysicalSources x)

private theorem reserve_number (j : ℕ) (v : x.H.E) :
    (physicalLevels S₀ false).level 0 j v ∈ QG.Scalar.Binding.BindingFixedSource.source x := by
  apply (QG.Scalar.Binding.BindingFixedSource.mem_source_iff x _).mpr
  intro m hm
  exact (physicalLevel_reads S₀ false 0 j v).1 m (by omega) (by omega)

private theorem reserve_recoil (j : ℕ) (v : x.H.E) :
    QG.Scalar.Binding.RowMomentum.cut x (Metric.ball 0 (QG.Scalar.Microscopic.EmissionBanks.radius (true, j)))
      ((physicalLevels S₀ false).level 0 j v) = (physicalLevels S₀ false).level 0 j v := by
  let U : Set Space3 := Metric.ball 0 (QG.Scalar.Microscopic.EmissionBanks.radius (false, j))
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hBall : U ⊆ Metric.ball 0 (QG.Scalar.Microscopic.EmissionBanks.radius (true, j)) := by
    apply Metric.ball_subset_ball
    have hj : 0 < r j := by unfold r; positivity
    simp [QG.Scalar.Microscopic.EmissionBanks.radius, emissionPrice]
    linarith
  let e := physicalEmbed S₀ false 0 j
  obtain ⟨u, hu⟩ := physicalLevel_mem S₀ false 0 j v
  have h := embedSource_momentum x (false, j) 0 (S₀.source (false, j)) hU u
  have hSource := (S₀.source (false, j)).recoil u
  rw [hu]
  exact QG.Scalar.Microscopic.momentumCut_of_subset hU Metric.isOpen_ball.measurableSet hBall
    (h.trans (congrArg e (Subtype.ext hSource)))

variable (A : QG.Scalar.Binding.ShiftLevels x.H (ℕ × Bool))
    (acts : A.PhysicalIntertwining)
    (hDef : ∀ d j, A.level d (j, false) = (physicalLevels S₀ false).level d j)
    (hNumber : ∀ j, (A.level 0 (j, true)).range ≤ QG.Scalar.Binding.BindingFixedSource.source x)
    (hRecoil : ∀ j (v : (A.level 0 (j, true)).range),
      QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 50)) v.val = v.val)

include hDef hNumber in
private theorem dyad_number (j : ℕ) : (dyadLevel A 0 j).range ≤ QG.Scalar.Binding.BindingFixedSource.source x := by
  rintro _ ⟨v, rfl⟩
  change A.level 0 (j, true) v + A.level 0 (j, false) v ∈ QG.Scalar.Binding.BindingFixedSource.source x
  rw [hDef]
  exact Submodule.add_mem _ (hNumber j ⟨v, rfl⟩) (reserve_number S₀ j v)

include hDef hRecoil in
private theorem dyad_recoil (j : ℕ) (v : (dyadLevel A 0 j).range) :
    QG.Scalar.Binding.RowMomentum.cut x (Metric.ball 0 (QG.Scalar.Microscopic.EmissionBanks.radius (true, j))) v.val = v.val := by
  obtain ⟨_, w, rfl⟩ := v
  let U := Metric.ball (0 : Space3) (QG.Scalar.Microscopic.EmissionBanks.radius (true, j))
  have hTrue : QG.Scalar.Binding.RowMomentum.cut x U (A.level 0 (j, true) w) = A.level 0 (j, true) w :=
    QG.Scalar.Microscopic.momentumCut_of_subset Metric.isClosed_closedBall.measurableSet Metric.isOpen_ball.measurableSet
      (QG.Scalar.Microscopic.EmissionBanks.closedClockBall_subset (true, j)) (hRecoil j ⟨_, w, rfl⟩)
  change QG.Scalar.Binding.RowMomentum.cut x U (A.level 0 (j, true) w + A.level 0 (j, false) w) =
    A.level 0 (j, true) w + A.level 0 (j, false) w
  rw [map_add, hTrue, hDef, reserve_recoil S₀ j w]

/-- Keep the supplied 8r levels and mixed shift. Form the 16r bank on
the entire admitted-plus-reserve dyad range. -/
def registeredEmissionSources : Σ S : PhysicalSources x, FactorInputs S :=
  let S := QG.Scalar.Microscopic.PhysicalEmissionHeads.physicalSources A acts
    (fun j => S₀.source (false, j)) (fun j => S₀.closed (false, j))
    (dyad_number S₀ A hDef hNumber) (dyad_recoil S₀ A hDef hRecoil)
  ⟨S, QG.Scalar.Microscopic.PhysicalEmissionHeads.factorInputs A S (fun _ => rfl) acts hDef⟩

/-- The two source spaces and the full dyad identity give the bank
inputs for the registered opening columns. -/
theorem registeredEmissionSources_spec :
    let R := registeredEmissionSources S₀ A acts hDef hNumber hRecoil
    (∀ j, (R.1.source (false, j)).space = (S₀.source (false, j)).space) ∧
      (∀ j, (R.1.source (true, j)).space = (dyadLevel A 0 j).range) ∧
      R.2.source = A ∧
      ∀ j, (physicalLevels R.1 true).level 0 j * R.2.head = R.2.head * dyad R.2 j := by
  intro R
  refine ⟨fun _ => rfl, fun _ => rfl, rfl, fun j => ?_⟩
  exact QG.Scalar.Microscopic.PhysicalEmissionHeads.factorInputs_head_on_dyad A R.1 (fun _ => rfl) acts hDef j

end Mixed

end QG.Scalar.Integration
