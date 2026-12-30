import QG.Scalar.Measurements.Laboratory.ElementaryRun

/-! Fit the full preselected projection once and retain the actual
installed shots for both the canonical and native experiments. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan
open ScalarModel ScalarModel.Lab Boson
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
  (r : Registration c)

/-- The norm error includes leakage orthogonal to the selected cut. -/
def fit : Prop :=
  ∀ᶠ j in atTop, ∀ hj : Y.start ≤ j, (Y.request j hj).PriorFit c r.x.F.energy
    (QG.Scalar.Integration.registeredPrincipalProduct r.factors) (Y.cut j)

/-- The late factors must miss both orientations and every return. -/
def fixed : Prop :=
  ∀ᶠ j in atTop,
    (∀ v, r.factors.emission (Y.cut j v) = Y.cut j v) ∧
    (∀ v, r.factors.occupied (Y.cut j v) = Y.cut j v) ∧
    (∀ v, r.factors.clockRotation (Y.cut j v) = Y.cut j v) ∧
    (∀ v, r.factors.binding (Y.cut j v) = Y.cut j v)

variable (orders : QG.Scalar.Integration.RegisteredCutOrders r.x)
  (prices : ∀ᶠ k in atTop, r.priced (P k) (Q k))
  (hFit : Y.fit r) (hFixed : Y.fixed r)

def placement : (Y.stages r orders prices).Placement where
  first := max (Y.stages r orders prices).start (eventually_atTop.mp (hFit.and hFixed)).choose
  active := le_max_left _ _
  atStage j hj := by
    have ha := (le_max_left _ _).trans hj
    have hStart := (Y.starts r orders prices).trans ha
    obtain ⟨hGraph,hE,hO,hR,hB⟩ :=
      (eventually_atTop.mp (hFit.and hFixed)).choose_spec j ((le_max_right _ _).trans hj)
    have hEq := Y.registered_request r orders prices ha
    have hTests := Y.tests hStart
    refine ⟨r.labels (ordinaryLabels (base c) j), Y.cut j, r.projection _ _ hTests.1,
      late_fixed hE hO hR hB, ?_, ?_⟩
    · rw [hEq]
      exact hGraph hStart
    · rw [hEq]
      exact hTests.2.1

theorem on_band {j : ℕ} (hj : (Y.placement r orders prices hFit hFixed).first ≤ j) :
    let L := Y.placement r orders prices hFit hFixed
    let U := (L.atStage j hj).band
    U.P = Y.cut j ∧ U.labels = r.labels (ordinaryLabels (base c) j) ∧
      U.kernel = (Y.request j ((Y.starts r orders prices).trans (L.active.trans hj))).kernel := by
  refine ⟨rfl, rfl, ?_⟩
  exact congrArg Request.kernel (Y.registered_request r orders prices
    ((Y.placement r orders prices hFit hFixed).active.trans hj))

/-- Every comparison is on the placement whose actual trials are offered
to the native admission rule. -/
theorem conclusions (rows : ∃ B ≥ (0 : ℝ), SplitSupply r.x smoothing B) :
    Canonical.Laboratory r.field ∧
      ∀ rule, (Y.placement r orders prices hFit hFixed).experiment.access rule →
        Canonical.NativeLab.Laboratory r.field rule :=
  (Y.placement r orders prices hFit hFixed).conclusions completedSectors rfl orders rows

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
