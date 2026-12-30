import QG.Scalar.Integration.Placement.RegisteredOccupiedInputs

/-! Construct the occupied input record on the elementary witness from
the shell support and covariance of the preselected projections. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open Canonical
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.MovingVacancyGeometry (defectReference)
open private lowNumber_eq_zero_of_waves from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private range_invariant from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedLate
open private wave_zero_of_count from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedHard
open private mass_pos energyProjection_of_shell freeTotal_eq_mass_mul
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {C τ : ℝ}
local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- The reserve-independent coefficient analysis and the full two-sided cut. In particular,
the very same Q enters the head, the defect and the angular resolution. -/
structure RegisteredReserveInputs
    (D : QG.Scalar.Binding.OccupiedReserve (elementaryInputs c).witness radiusCalibration n C τ) where
  analyse : ∀ a : Cell, Between completedHilbert (QG.Scalar.Binding.OccupiedSynthesis.E c n a)
  budget : ∀ (j : ℕ) (v : completedHilbert.E) (s : Finset Cell),
    ∑ a ∈ s, ‖if a.dyad = j then analyse a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2
  actions : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := (elementaryInputs c).witness) (n := n) analyse
  Q : ℕ → Op completedHilbert
  heads : QG.Scalar.Binding.MovingPhysicalLevels.Heads (elementaryInputs c).witness Q
  covariance : ∀ j, Canonical.EmissionCovariance.Data (x := (elementaryInputs c).witness) (Q j)
  band : QG.Scalar.Binding.MovingShiftGraph.HeadBand (elementaryInputs c).witness (fun j v => Q j v) r
  fixed : ∀ j v, D.fixed.fixed (Q j v) = 0
  scalar : ∀ j v, QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves (elementaryInputs c).witness (Q j v)

namespace RegisteredReserveInputs

variable {D : QG.Scalar.Binding.OccupiedReserve (elementaryInputs c).witness radiusCalibration n C τ}
    (O : RegisteredReserveInputs D)

theorem project (j : ℕ) : IsStarProjection (O.Q j) :=
  ⟨(O.heads.project j).2, (O.heads.project j).1⟩

theorem lateApart : QG.Scalar.Binding.MovingPhysicalLevels.HeadVacancyOrthogonal (x := (elementaryInputs c).witness)
    radiusCalibration .late (defectReference radiusCalibration) O.Q := by
  rintro i j d _ _ ⟨v, rfl⟩ hw
  exact inner_eq_zero_symm.mp
    (QG.Scalar.Binding.MovingCompatibility.inner_eq_zero_of_noScalarVacancy _ hw (O.scalar i v))

theorem low (j : ℕ) (v : completedHilbert.E) :
    QG.Scalar.Binding.BindingChainAssembly.lowNumber (elementaryInputs c).witness (O.Q j v) = 0 := by
  have h := (QG.Scalar.Binding.BindingFixedSource.mem_source_iff (elementaryInputs c).witness _).mp
    (O.heads.positiveNumber j (show O.Q j v ∈ (O.Q j).range from ⟨v, rfl⟩))
  exact lowNumber_eq_zero_of_waves fun k hk => h k (by omega)

def occupied : FactorMap (elementaryBoundary c) :=
  QG.Scalar.Binding.PhysicalBindingFactor.reserveOccupied D O.analyse O.budget O.heads O.actions
    O.covariance O.lateApart O.band

theorem occupied_low (v : completedHilbert.E) :
    let w := QG.Scalar.Binding.BindingChainAssembly.lowNumber (elementaryInputs c).witness v
    O.occupied.map w = w ∧ O.occupied.map.symm w = w :=
  QG.Scalar.Binding.OccupiedColumn.Reserve.low D O.analyse O.budget O.heads O.actions O.covariance O.lateApart v

theorem occupied_fixed (v : completedHilbert.E) :
    O.occupied.map (D.fixed.fixed v) = D.fixed.fixed v ∧
    O.occupied.map.symm (D.fixed.fixed v) = D.fixed.fixed v :=
  QG.Scalar.Binding.OccupiedColumn.Reserve.fixes_fixed D O.analyse O.budget O.heads O.actions O.covariance
    O.lateApart O.fixed v

theorem momentum (U : Set Space3) (hU : MeasurableSet U) :
    Function.Commute O.occupied.map ((elementaryInputs c).witness.F.charge.P (Prod.snd ⁻¹' U)) :=
  QG.Scalar.Binding.MovingEquivariance.momentum _
    (QG.Scalar.Binding.OccupiedColumn.Reserve.actions D O.analyse O.budget O.heads O.actions O.covariance O.lateApart)
    U hU

end RegisteredReserveInputs

/-- Use the original analysis and shell projections on the elementary
Fock space. The count cutoff supplies source and scalar exclusion, and
the shared hard-leg threshold supplies fixed-space exclusion. -/
def registeredReserveOfShell
    (D : QG.Scalar.Binding.OccupiedReserve X radiusCalibration n C τ)
    (hFixed : ∀ {v : completedHilbert.E},
      QG.Scalar.Binding.OccupiedHard.HardFraction X (1/20) v → D.fixed.fixed v = 0)
    (analyse : ∀ a : Cell, Between completedHilbert (QG.Scalar.Binding.OccupiedSynthesis.E c n a))
    (budget : ∀ (j : ℕ) (v : completedHilbert.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then analyse a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    (actions : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := X) (n := n) analyse)
    (Q : ℕ → Op completedHilbert)
    (hProject : ∀ j, Body.project (Q j))
    (hApart : Pairwise fun i j => Q i * Q j = 0)
    (covariance : ∀ j, EmissionCovariance.Data (x := X) (Q j))
    (hRecoil : ∀ j v, QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50)) (Q j v) = Q j v)
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hEnergy : ∀ j v, BodyPlacement.Supported X (Q j v)
      (fun _ k _ => lo * r j ≤ Body.energy c k ∧ Body.energy c k ≤ hi * r j))
    (hCount : ∀ j v, BodyPlacement.Supported X (Q j v) (fun m _ _ => 8 ≤ m))
    (hHard : ∀ j v, QG.Scalar.Binding.OccupiedHard.HardFraction X (1/20) (Q j v)) :
    RegisteredReserveInputs D where
  analyse := analyse
  budget := budget
  actions := actions
  Q := Q
  heads :=
    { project := hProject
      apart := hApart
      positiveNumber := by
        rintro j _ ⟨v, rfl⟩
        apply (QG.Scalar.Binding.BindingFixedSource.mem_source_iff X (Q j v)).mpr
        intro m hm
        exact wave_zero_of_count (hCount j v) (by omega)
      recoil := by
        rintro j ⟨_, v, rfl⟩
        refine QG.Scalar.Microscopic.momentumCut_of_subset Metric.isClosed_closedBall.measurableSet
          Metric.isOpen_ball.measurableSet ?_ (hRecoil j v)
        intro q hq
        apply QG.Scalar.Binding.MovingVacancyGeometry.closedMomentum_subset_ball j
        change ‖q‖ ≤ r j / 50
        simpa only [Metric.mem_closedBall, dist_zero_right] using hq
      momentum := by
        intro j U hU
        let V := (fun q : Space3 => (c.length / c.hbar) • q) ⁻¹' U
        have hV : MeasurableSet V :=
          ((measurable_const (a := c.length / c.hbar)).smul measurable_id) hU
        apply range_invariant (x := X) (Q j)
        intro v
        exact DFunLike.congr_fun ((covariance j).momentum V hV).eq v
      sign := fun j => range_invariant (x := X) (Q j) (covariance j).scalar
      mate := fun j => range_invariant (x := X) (Q j) (covariance j).mate
      rotation := fun j A hA => range_invariant (x := X) (Q j) ((covariance j).rotation A hA) }
  covariance := covariance
  band :=
    { lower := lo
      upper := hi
      lower_pos := hlo
      lower_le_upper := hhi
      fixes := by
        intro j v
        apply energyProjection_of_shell X measurableSet_Icc
        intro m
        filter_upwards [hEnergy j v m] with k hk σ hσ
        obtain ⟨hL, hU⟩ := hk σ hσ
        rw [freeTotal_eq_mass_mul]
        change (c.mass * lo) * r j ≤ c.mass * Body.energy c k ∧
          c.mass * Body.energy c k ≤ (c.mass * hi) * r j
        rw [mul_assoc, mul_assoc]
        exact ⟨mul_le_mul_of_nonneg_left hL mass_pos.le, mul_le_mul_of_nonneg_left hU mass_pos.le⟩ }
  fixed := fun j v => hFixed (hHard j v)
  scalar := by
    intro j v m hm
    have hm₈ : m < 8 := by omega
    filter_upwards [wave_zero_of_count (hCount j v) hm₈] with k hk
    exact congrFun hk _

/-- Use the original analysis and shell projections on the elementary
Fock space. The count cutoff supplies source and scalar exclusion, and
the shared hard-leg threshold supplies fixed-space exclusion. -/
def registeredOccupiedOfShell
    (D : QG.Scalar.Binding.BindingReserveInputs.Data X radiusCalibration n C τ)
    (hFixed : RegisteredFixedExclusion c n)
    (analyse : ∀ a : Cell, Between completedHilbert (QG.Scalar.Binding.OccupiedSynthesis.E c n a))
    (budget : ∀ (j : ℕ) (v : completedHilbert.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then analyse a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    (actions : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := X) (n := n) analyse)
    (Q : ℕ → Op completedHilbert)
    (hProject : ∀ j, Body.project (Q j))
    (hApart : Pairwise fun i j => Q i * Q j = 0)
    (covariance : ∀ j, EmissionCovariance.Data (x := X) (Q j))
    (hRecoil : ∀ j v, QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50)) (Q j v) = Q j v)
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hEnergy : ∀ j v, BodyPlacement.Supported X (Q j v)
      (fun _ k _ => lo * r j ≤ Body.energy c k ∧ Body.energy c k ≤ hi * r j))
    (hCount : ∀ j v, BodyPlacement.Supported X (Q j v) (fun m _ _ => 8 ≤ m))
    (hHard : ∀ j v, QG.Scalar.Binding.OccupiedHard.HardFraction X (1/20) (Q j v)) :
    RegisteredOccupiedInputs D :=
  let O := registeredReserveOfShell (.original D) (hFixed D) analyse budget actions Q
    hProject hApart covariance hRecoil hlo hhi hEnergy hCount hHard
  ⟨O.analyse, O.budget, O.actions, O.Q, O.heads, O.covariance, O.band, O.fixed, O.scalar⟩

end QG.Scalar.Integration
