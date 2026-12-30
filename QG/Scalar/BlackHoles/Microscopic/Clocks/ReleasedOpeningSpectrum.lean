import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockInitialRead
import QG.Scalar.BlackHoles.Microscopic.Clocks.AgeMultipliers

/-! The original completed coefficient law on the physical released
summands, with one same-dyad inactive setting for the rest. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.OpeningInactiveStore

open ClockAnalysisDilation (ClockLabel PhysicalCoordinates)
open ReleasedClockResolution
open QG.Canonical.BH.IdleLaw (Table activeKey activated)
open QG.Canonical.OpeningAngle (half)
open QG.Scalar.Binding.RowMate (mateOp)
open private lateIso lateIso_adjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private cut from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private apply_signedPositive from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveStore
open private N V from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPhysicalReserveCuts
open private positiveReleasedProject_supported positiveReleasedProject_absorbed
  negativeReleasedProject_supported negativeReleasedProject_absorbed
  negativeReleasedProject signed_apart signed_apart' from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

private abbrev M := mateOp x.θ.boundary.symmetry
local notation "Cblock" => QG.Canonical.OpeningAngle.block B j

/-- The spectral identities on the entered dyad. -/
structure ReleasedRead (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) where
  spectral : Spectral x.H ClockLabel
  masks : ∀ E (hE : MeasurableSet E) (g : LateRange a hj),
    spectral.P E (physicalReleased g) = physicalReleased (lateMask hE g)
  mate : ∀ E, MeasurableSet E → ∀ v, spectral.P E (M v) = M (spectral.P E v)
  positive : ∀ E, MeasurableSet E → Commute (signedLateProjection B true j) (spectral.P E)
  dyad : ∀ v, ∀ᵐ y ∂(spectral.law v), y.1.1 = j

/-- The signed physical chart and whole-range cut identity give precisely the released
input for the opening-angle resolution. -/
def ReleasedRead.ofCoordinates (C : PhysicalCoordinates B j)
    (hC : PhysicalClockResolution.CutMate B C)
    (hCuts : ∀ E (hE : MeasurableSet E) (g : LateRange a hj),
      (ClockAnalysisDilation.resolution B j C).P E (physicalReleased g) =
        physicalReleased (lateMask hE g)) : ReleasedRead a hj where
  spectral := ClockAnalysisDilation.resolution B j C
  masks := hCuts
  mate _ hE := ClockAnalysisDilation.resolution_mate B j C
    (PhysicalClockResolution.mateTransport B C hC) hE
  positive _ := ClockAnalysisDilation.resolution_positive B j C
  dyad := ClockAnalysisDilation.resolution_labels B j C

variable (R : ReleasedRead a hj)

local notation "Qrel" => signedReleasedProject a hj
local notation "Ppos" => signedLateProjection B true j

private theorem Q_commutes_half : Commute Qrel Ppos := by
  unfold Commute SemiconjBy
  change (positiveReleasedProject a hj + negativeReleasedProject a hj) * Ppos =
    Ppos * (positiveReleasedProject a hj + negativeReleasedProject a hj)
  have hright : negativeReleasedProject a hj * Ppos = 0 := by
    calc
      _ = negativeReleasedProject a hj * (signedLateProjection B false j * Ppos) := by
        rw [← mul_assoc, negativeReleasedProject_absorbed]
      _ = 0 := by rw [signed_apart, mul_zero]
  have hleft : Ppos * negativeReleasedProject a hj = 0 := by
    calc
      _ = (Ppos * signedLateProjection B false j) * negativeReleasedProject a hj := by
        rw [mul_assoc, negativeReleasedProject_supported]
      _ = 0 := by rw [signed_apart', zero_mul]
  rw [add_mul, mul_add, positiveReleasedProject_supported, positiveReleasedProject_absorbed, hleft, hright]

/-- Use the original native masks on the signed released range and the
same-dyad inactive atom on its orthogonal complement. -/
def openingSpectrum : Spectral x.H ClockLabel :=
  InactiveOpeningSpectrum.resolution R.spectral Qrel (inactiveLabel j)
    signedReleasedProject_star (signedReleasedProject_commutes R.spectral R.masks R.mate)

theorem openingSpectrum_mate {E : Set ClockLabel} (hE : MeasurableSet E) (v : x.H.E) :
    (openingSpectrum R).P E (M v) = M ((openingSpectrum R).P E v) := by
  let A : x.H.E →+ x.H.E := M.toLinearMap.toAddMonoidHom
  exact InactiveOpeningSpectrum.projection_mate R.spectral Qrel (inactiveLabel j)
    signedReleasedProject_star (signedReleasedProject_commutes R.spectral R.masks R.mate)
    (M := A) signedReleasedProject_mate R.mate hE v

theorem openingSpectrum_positive {E : Set ClockLabel} (hE : MeasurableSet E) :
    Commute Ppos ((openingSpectrum R).P E) :=
  InactiveOpeningSpectrum.preserves_commutation _ _ _ _ _
    (Q_commutes_half (a := a) (hj := hj)).symm (R.positive E hE)

theorem openingSpectrum_labels (v : x.H.E) :
    ∀ᵐ y ∂((openingSpectrum R).law v), y.1.1 = j := by
  let E : Set ClockLabel := {y | y.1.1 ≠ j}
  have hE : MeasurableSet E := (measurableSet_eq_fun
    (measurable_fst.comp measurable_fst) measurable_const).compl
  apply ae_iff.mpr
  apply (lawZero (openingSpectrum R) hE v).mpr
  have hz := (lawZero R.spectral hE (Qrel v)).mp (ae_iff.mp (R.dyad (Qrel v)))
  change (openingSpectrum R).P E v = 0
  rw [openingSpectrum, InactiveOpeningSpectrum.projection_apply, hz]
  simp [E, inactiveLabel]

theorem openingSpectrum_released {E : Set ClockLabel} (hE : MeasurableSet E)
    (g : LateRange a hj) :
    (openingSpectrum R).P E (physicalReleased g) = physicalReleased (lateMask hE g) := by
  rw [openingSpectrum, InactiveOpeningSpectrum.projection_released _ _ _ _ _
    (signedReleasedProject_onReleased g), R.masks E hE]

theorem openingSpectrum_released_mate {E : Set ClockLabel} (hE : MeasurableSet E)
    (g : LateRange a hj) :
    (openingSpectrum R).P E (M (physicalReleased g)) = M (physicalReleased (lateMask hE g)) := by
  rw [openingSpectrum_mate R hE, openingSpectrum_released R hE]

theorem openingSpectrum_law_released (g : LateRange a hj) :
    (openingSpectrum R).law (physicalReleased g) =
      R.spectral.law (physicalReleased g) :=
  InactiveOpeningSpectrum.law_released _ _ _ _ _ (signedReleasedProject_onReleased g)

theorem openingSpectrum_law_released_mate (g : LateRange a hj) :
    (openingSpectrum R).law (M (physicalReleased g)) =
      R.spectral.law (M (physicalReleased g)) := by
  apply InactiveOpeningSpectrum.law_released
  rw [signedReleasedProject_mate, signedReleasedProject_onReleased]

theorem openingSpectrum_law_initial (g : x.H.E) :
    (openingSpectrum R).law (initialLateProjection B j (IdleLaw.lateInput f g)) =
      R.spectral.law (initialLateProjection B j (IdleLaw.lateInput f g)) := by
  rw [← physicalReleased_initialNativeRead (a := a) (hj := hj) g]
  exact openingSpectrum_law_released R _

theorem openingSpectrum_active (v : x.H.E) (hv : Ppos v = v)
    {s : IdleLaw.Setting} (hs : activeKey B s) {I : Set ℝ} (hI : MeasurableSet I) :
    (openingSpectrum R).P ({s} ×ˢ I) v =
      physicalReleased (lateMask ((measurableSet_singleton s).prod hI) (ambientNativeLateRead a hj v)) := by
  rw [openingSpectrum, InactiveOpeningSpectrum.projection_apply,
    ite_eq_right (inactiveLabel_outside_active hs I), add_zero,
    signedReleasedProject_positive hv, R.masks]

include hj in
private theorem block_cut (v : x.H.E) (hv : Ppos v = v) :
    cut (B := B) j (Cblock v) = Cblock v := by
  rw [apply_signedPositive (hj := hj)] at hv
  have he := congrArg (lateIso B.clock j).toContinuousLinearMap.adjoint hv
  have hn := adjointIso (lateIso B.clock j) (cut (B := B) j
    ((lateIso B.clock j).toContinuousLinearMap.adjoint v))
  change (lateIso B.clock j).toContinuousLinearMap.adjoint
    (lateIso B.clock j (cut (B := B) j ((lateIso B.clock j).toContinuousLinearMap.adjoint v))) =
      (lateIso B.clock j).toContinuousLinearMap.adjoint v at he
  rw [hn, lateIso_adjoint] at he
  exact he

theorem positive_coefficient (v : x.H.E) (hv : Ppos v = v) :
    (a.released.completed j hj).positive true (Cblock v) =
      (ambientNativeLateRead a hj v).val := by
  change (a.released.completed j hj).coefficient (Cblock v) =
    (a.released.completed j hj).coefficient (cut (B := B) j ((lateIso B.clock j).toContinuousLinearMap.adjoint v))
  rw [lateIso_adjoint, show
    (B.clock.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v)) =
      Cblock v from rfl, block_cut (hj := hj) v hv]

theorem released_store_zero (g : LateRange a hj) :
    (a.released.completed j hj).store (Cblock (physicalReleased g)) = 0 := by
  have he := physicalReserveProject_released (hj := hj) g
  change V B j (N hj (cut (B := B) j ((V B j).adjoint (physicalReleased g)))) = 0 at he
  rw [lateIso_adjoint] at he
  rw [show
    (B.clock.put j).toContinuousLinearMap.adjoint (f.placement (f.binding (physicalReleased g))) =
      Cblock (physicalReleased g) from rfl, block_cut (hj := hj) _ (physicalReleased_positive g)] at he
  have hz : N hj (Cblock (physicalReleased g)) = 0 := by
    have h : V B j (N hj (Cblock (physicalReleased g))) = V B j 0 :=
      he.trans ((V B j).map_zero).symm
    exact (lateIso B.clock j).injective h
  apply norm_eq_zero.mp
  rw [(a.released.completed j hj).unusedNorm, hz, norm_zero]

/-- Each active rectangle reads the literal completed coefficient and has
zero output on the unused store. -/
theorem openingSpectrum_rectangles (v : x.H.E) (hv : Ppos v = v)
    {s : IdleLaw.Setting} (hs : activeKey B s) {I : Set ℝ} (hI : MeasurableSet I) :
    let C := a.released.completed j hj
    let u := (openingSpectrum R).P ({s} ×ˢ I) v
    C.store (Cblock u) = 0 ∧
      C.positive true (Cblock u) =ᵐ[(a.released.placement (r j)).labelMeasure.prod volume]
        fun p : QG.Canonical.ReleasedColumn.ReleaseIndex =>
          if IdleLaw.key p.1.1 = s ∧ p.2.1 ∈ I then C.positive true (Cblock v) p else 0 := by
  dsimp only
  rw [openingSpectrum_active R v hv hs hI]
  refine ⟨released_store_zero _, ?_⟩
  rw [positive_coefficient _ (physicalReleased_positive _), ambientNativeLateRead_released,
    positive_coefficient _ hv]
  refine (nativeMask_ae a j ((measurableSet_singleton s).prod hI) _).trans ?_
  apply Eventually.of_forall
  intro p
  have he : p ∈ nativeLabel ⁻¹' ({s} ×ˢ I) ↔ IdleLaw.key p.1.1 = s ∧ p.2.1 ∈ I := by
    rw [mem_preimage, mem_prod, mem_singleton_iff]
    rfl
  by_cases h : p ∈ nativeLabel ⁻¹' ({s} ×ˢ I)
  · simp only [indicator_of_mem h, ite_eq_left (he.mp h)]
  · simp only [indicator_of_notMem h, ite_eq_right (fun hu => h (he.mpr hu))]

end QG.Scalar.Microscopic.OpeningInactiveStore
