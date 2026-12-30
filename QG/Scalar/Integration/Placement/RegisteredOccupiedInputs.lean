import QG.Scalar.Integration.Placement.Principal
import QG.Scalar.Integration.Placement.RegisteredFixedExclusion
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedUnitary

/-! Choose the physical moving and binding maps on a single reserve
before selecting the two omitted maps of the stopped prescription. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.MovingVacancyGeometry (defectReference)
open QG.Scalar.Binding.PhysicalBindingFactor (bind)
open private lowNumber_eq_zero_of_waves from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {C τ : ℝ}

/-- The original cell analysis and the full two-sided cut. In particular, the very same Q
enters the head, the defect and the angular resolution. -/
structure RegisteredOccupiedInputs
    (D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness radiusCalibration n C τ) where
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

namespace RegisteredOccupiedInputs

variable {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness radiusCalibration n C τ}
    (O : RegisteredOccupiedInputs D)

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
  QG.Scalar.Binding.PhysicalBindingFactor.occupied D O.analyse O.budget O.heads O.actions
    O.covariance O.lateApart O.band

theorem occupied_low (v : completedHilbert.E) :
    let w := QG.Scalar.Binding.BindingChainAssembly.lowNumber (elementaryInputs c).witness v
    O.occupied.map w = w ∧ O.occupied.map.symm w = w :=
  QG.Scalar.Binding.OccupiedColumn.low D O.analyse O.budget O.heads O.actions O.covariance O.lateApart v

theorem occupied_fixed (v : completedHilbert.E) :
    O.occupied.map (D.fixed.fixed v) = D.fixed.fixed v ∧
    O.occupied.map.symm (D.fixed.fixed v) = D.fixed.fixed v :=
  QG.Scalar.Binding.OccupiedColumn.fixes_fixed D O.analyse O.budget O.heads O.actions O.covariance
    O.lateApart O.fixed v

theorem momentum (U : Set Space3) (hU : MeasurableSet U) :
    Function.Commute O.occupied.map ((elementaryInputs c).witness.F.charge.P (Prod.snd ⁻¹' U)) :=
  QG.Scalar.Binding.MovingEquivariance.momentum _
    (QG.Scalar.Binding.OccupiedColumn.actions D O.analyse O.budget O.heads O.actions O.covariance O.lateApart)
    U hU

/-- The stopped word contains neither the clock rotation nor emission. Use this
prescription to index the two columns, which only inspect the occupied unitary. Its exact
field is identified below for *every* subsequent choice of the two missing maps. -/
def stopped (P : PrincipalFactors c) : Factors (elementaryInputs c).witness where
  particle := P.particle.map
  radial := P.radial.map
  regular := P.regular.map
  placement := P.placement.map
  binding := (bind D).map
  clockRotation := LinearIsometryEquiv.refl ℂ _
  occupied := O.occupied.map
  emission := LinearIsometryEquiv.refl ℂ _
  symmetries := by
    have h : (elementaryInputs c).witness.θ.boundary.symmetry.equivariant (LinearIsometryEquiv.refl ℂ _) :=
      ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    let off : FactorMap (elementaryBoundary c) :=
      ⟨LinearIsometryEquiv.refl ℂ _, h, identityControl _, identityControl _⟩
    exact (P.extend (bind D) off O.occupied off).symmetries

theorem stopped_field (P : PrincipalFactors c) (clock emission : FactorMap (elementaryBoundary c)) :
    let F := P.extend (bind D) clock O.occupied emission
    (O.stopped P).finalMap = F.stopped.map ∧ (O.stopped P).stopped = F.stopped.map ∧
      (O.stopped P).particle.symm.trans (O.stopped P).radial = F.spectral.map := by
  refine ⟨?_, rfl, rfl⟩
  ext v
  rfl

end RegisteredOccupiedInputs
end QG.Scalar.Integration
