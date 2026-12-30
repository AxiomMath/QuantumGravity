import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockResolution

/-! The native late range in the installed positive clock and its complement. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.ReleasedColumn (ReleaseIndex)
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel PhysicalCoordinates coefficientMeasure)
open PhysicalClockMateCuts (Coefficients pairedCoordinates pairedFamily)
open PhysicalClockAngularActions (FibreAction PositiveIntertwines PositiveActions positivePlace)
open private positivePlace_fixed event_positivePlace from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

/-- The placement comparison supplies the actual embedding into the coefficient carrier and
a retraction identifying the remaining reserve. -/
structure Placement (C : PhysicalCoordinates B j) where
  coefficients : LateRange a hj →ₗ[ℂ] Coefficients B j
  retract : Coefficients B j →ₗ[ℂ] LateRange a hj
  split : Function.LeftInverse retract coefficients
  isometry : Isometry (fun g => positivePlace B C (coefficients g))

variable {C : PhysicalCoordinates B j} (P : Placement (a := a) (hj := hj) C)

def Placement.placed (g : LateRange a hj) : x.H.E :=
  positivePlace B C (P.coefficients g)

private theorem positivePlace_add (g h : Coefficients B j) :
    positivePlace B C (g + h) = positivePlace B C g + positivePlace B C h := by
  unfold positivePlace
  rw [map_add, map_add, map_add]

private theorem placed_add (g h : LateRange a hj) : P.placed (g+h) = P.placed g + P.placed h := by
  unfold Placement.placed
  rw [map_add, positivePlace_add]

private abbrev installedResolution := ClockAnalysisDilation.resolution B j C

/-- Match all joint event masses on every vector of the native late
range. The native mass integrates out the retained centre and fine
labels before comparison. -/
def Placement.LawAgreement : Prop :=
  ∀ (g : LateRange a hj) (U : Set ClockLabel), MeasurableSet U →
    (installedResolution (C := C)).law (P.placed g) U = nativeLaw g.val U

/-- The actual installed projection restricts to the native mask on the
whole covered range. The proof splits a vector into complementary
native events and uses their zero mass on the opposite events. -/
theorem Placement.installed_event (h : P.LawAgreement) {U : Set ClockLabel} (hU : MeasurableSet U)
    (g : LateRange a hj) :
    (installedResolution (C := C)).P U (P.placed g) = P.placed (lateMask hU g) := by
  let σ := installedResolution (C := C)
  let g₁ := lateMask hU g
  let g₂ := lateMask hU.compl g
  have hs : g₁ + g₂ = g := Subtype.ext (nativeMask_add_compl hU g.val)
  have h₁ : σ.law (P.placed g₁) Uᶜ = 0 := by
    rw [h g₁ Uᶜ hU.compl]
    change nativeLaw (nativeMask a j hU g.val) Uᶜ = 0
    rw [nativeLaw_mask g.val hU, Measure.restrict_apply hU.compl, compl_inter_self, measure_empty]
  have h₂ : σ.law (P.placed g₂) U = 0 := by
    rw [h g₂ U hU]
    change nativeLaw (nativeMask a j hU.compl g.val) U = 0
    rw [nativeLaw_mask g.val hU.compl, Measure.restrict_apply hU, inter_compl_self, measure_empty]
  have hp₁ : σ.P U (P.placed g₁) = P.placed g₁ := projectionFixed σ hU (ae_iff.mpr h₁)
  have hp₂ : σ.P U (P.placed g₂) = 0 := (lawZero σ hU _).mp h₂
  change σ.P U (P.placed g) = P.placed g₁
  conv_lhs => rw [← hs, placed_add P, map_add, hp₁, hp₂, add_zero]

theorem Placement.installedMask_on_released (h : P.LawAgreement)
    {U : Set ClockLabel} (hU : MeasurableSet U) (g : LateRange a hj) :
    positivePlace B C (installedMask B j hU (P.coefficients g)) =
      P.placed (lateMask hU g) :=
  (event_positivePlace B C U hU (P.coefficients g)).symm.trans (P.installed_event h hU g)

theorem Placement.paired_installed_event (h : P.LawAgreement)
    {U : Set ClockLabel} (hU : MeasurableSet U) (g : LateRange a hj) :
    (ClockAnalysisDilation.resolution B j (pairedCoordinates B C)).P U
        (P.placed g) = P.placed (lateMask hU g) := by
  have hp : signedLateProjection B true j (P.placed g) = P.placed g :=
    positivePlace_fixed B C _
  rw [← hp, PhysicalClockMateCuts.pairedCoordinates_positive_resolution B C U hU, hp]
  exact P.installed_event h hU g

/-- An action on the native late range with a pointwise read in the
original released coefficients. -/
structure NativeAction (a : QG.Canonical.BH.Inputs B) {j : ℕ} (hj : B.clock.s.floor ≤ j) where
  act : LateRange a hj → LateRange a hj
  fibre : ReleaseIndex → Op x.H
  read : ∀ g, (act g).val =ᵐ[sectionMeasure a (r j)] fun p => fibre p (g.val p)

theorem NativeAction.commutes_mask (N : NativeAction a hj) {U : Set ClockLabel}
    (hU : MeasurableSet U) (g : LateRange a hj) :
    N.act (lateMask hU g) = lateMask hU (N.act g) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [N.read (lateMask hU g), nativeMask_ae a j hU g.val,
    nativeMask_ae a j hU (N.act g).val, N.read g] with p h₁ h₂ h₃ h₄
  change (N.act (lateMask hU g)).val p = nativeMask a j hU (N.act g).val p
  change (N.act (lateMask hU g)).val p = N.fibre p (nativeMask a j hU g.val p) at h₁
  rw [h₁, h₂, h₃]
  by_cases hp : p ∈ nativeLabel ⁻¹' U
  · rw [indicator_of_mem hp, indicator_of_mem hp, h₄]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, map_zero]

/-- Given its literal native pointwise read and placement comparison,
the physical action commutes with the paired installed key–age event
on every covered positive vector. -/
theorem Placement.paired_commutes_on_released (h : P.LawAgreement) (T : Op x.H)
    (N : NativeAction a hj) (hT : ∀ g, T (P.placed g) = P.placed (N.act g))
    {U : Set ClockLabel} (hU : MeasurableSet U) (g : LateRange a hj) :
    T ((ClockAnalysisDilation.resolution B j (pairedCoordinates B C)).P U (P.placed g)) =
      (ClockAnalysisDilation.resolution B j (pairedCoordinates B C)).P U (T (P.placed g)) := by
  rw [P.paired_installed_event h hU, hT, hT, P.paired_installed_event h hU, N.commutes_mask]

private theorem fibre_add (L : FibreAction B (j := j)) (g h : Coefficients B j) :
    L.apply (g+h) = L.apply g + L.apply h := by
  apply Lp.ext
  filter_upwards [L.read (g+h), L.read g, L.read h, Lp.coeFn_add g h,
    Lp.coeFn_add (L.apply g) (L.apply h)] with p h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, map_add]

/-- The fibre witness for the actual installed action is tested on the
covered native range and separately on the kernel of its retraction. -/
structure Placement.SplitAction (T : Op x.H) where
  fibre : FibreAction B (j := j)
  released : ∀ g : LateRange a hj,
    T (P.placed g) = positivePlace B C (fibre.apply (P.coefficients g))
  reserve : ∀ g, P.retract g = 0 → T (positivePlace B C g) = positivePlace B C (fibre.apply g)

theorem Placement.SplitAction.intertwines {T : Op x.H} (A : P.SplitAction T) : PositiveIntertwines B C T := by
  refine ⟨A.fibre, fun g => ?_⟩
  let u := P.coefficients (P.retract g)
  let v := g - u
  have hv : P.retract v = 0 := by
    change P.retract (g - P.coefficients (P.retract g)) = 0
    rw [map_sub, P.split, sub_self]
  have he : u + v = g := by
    dsimp [v]
    abel
  calc
    T (positivePlace B C g) = T (positivePlace B C u) + T (positivePlace B C v) := by
      rw [← he, positivePlace_add, map_add]
    _ = positivePlace B C (A.fibre.apply u) + positivePlace B C (A.fibre.apply v) := by
      exact congrArg₂ (· + ·) (A.released (P.retract g)) (A.reserve v hv)
    _ = positivePlace B C (A.fibre.apply g) := by
      rw [← positivePlace_add, ← fibre_add, he]


/-- Pointwise native covariance supplies the released part of the
installed test once both fibre readings agree in the placement. The
kernel of the retraction carries the remaining test. -/
def Placement.SplitAction.ofNative (T : Op x.H) (N : NativeAction a hj)
    (hT : ∀ g, T (P.placed g) = P.placed (N.act g))
    (L : FibreAction B (j := j))
    (hL : ∀ g, P.placed (N.act g) = positivePlace B C (L.apply (P.coefficients g)))
    (hReserve : ∀ g, P.retract g = 0 →
      T (positivePlace B C g) = positivePlace B C (L.apply g)) : P.SplitAction T where
  fibre := L
  released g := (hT g).trans (hL g)
  reserve := hReserve

/-- Tests for the momentum cuts, scalar sign and all rest rotations.
The existing angular consumer uses the momentum and scalar symmetries
and the inverse rest rotation for the required adjoint tests. -/
structure SplitActions (a : QG.Canonical.BH.Inputs B)
    (D : PhysicalClockResolution.Coordinates B)
    (P : ∀ j hj, Placement (a := a) (hj := hj) (D j hj)) where
  momentum : ∀ j hj (U : Set Space3), MeasurableSet U →
    (P j hj).SplitAction (x.F.charge.P (Prod.snd ⁻¹' U))
  scalar : ∀ j hj, (P j hj).SplitAction (unitaryOp x.θ.boundary.symmetry.sign)
  rotation : ∀ j hj (R : Lorentz), R.L (1, 0) = (1, 0) →
    (P j hj).SplitAction (unitaryOp (x.F.boost R))

theorem SplitActions.positiveActions {D : PhysicalClockResolution.Coordinates B}
    {P : ∀ j hj, Placement (a := a) (hj := hj) (D j hj)}
    (A : SplitActions a D P) : PositiveActions B D where
  momentum j hj U hU := (A.momentum j hj U hU).intertwines
  scalar j hj := (A.scalar j hj).intertwines
  rotation j hj R hR := (A.rotation j hj R hR).intertwines

open RadialEmissionBank (PhysicalSources FactorInputs)
open PhysicalClockFactor (ColumnInputs)

/-- The split tests feed the original paired resolution and the
existing exact rotation consumer. -/
theorem SplitActions.actions {D : PhysicalClockResolution.Coordinates B}
    {P : ∀ j hj, Placement (a := a) (hj := hj) (D j hj)}
    (A : SplitActions a D P) {S : PhysicalSources x} {E : FactorInputs S}
    (col : ColumnInputs E f) (T : QG.Canonical.BH.IdleLaw.Table B)
    (full : PhysicalClockResolution.FullLate B col)
    (second : ∀ j, QG.Canonical.EmissionCovariance.Data (x := x) ((col.defect j).second))
    (occupied : ∀ U : Set Space3, MeasurableSet U →
      Function.Commute f.occupied (x.F.charge.P (Prod.snd ⁻¹' U))) :
    PhysicalClockFactor.Actions (PhysicalClockResolution.inputs B (pairedFamily B D) col T full) :=
  PhysicalClockAngularActions.actions B D col T full A.positiveActions second occupied

end QG.Scalar.Microscopic.ReleasedClockResolution
