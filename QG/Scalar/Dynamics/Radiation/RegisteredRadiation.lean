import QG.Scalar.Dynamics.Radiation.ApertureFar
import QG.Scalar.Dynamics.Radiation.LargeApertureSite
import QG.Scalar.Laboratory.CalibrationData
import QG.Scalar.Laboratory.NewtonEscapeSensor

/-! Volume II, Theorem 4. The same radial selection supplies the lower
prescription, the angular price on both rounded decisions and the
signed comparison at every positive clock crossing. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Witness Boson Fields QG.Scalar.Integration QG.Scalar.Laboratory Scattering
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Choose a single physical word below any prescribed positive ceiling.
Both cuts use the given Einstein slab. All operating choices are made
after the word, including the choices on the stopped cut. -/
theorem exists_registered_radiation (c : Constants) {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) (aCap : ℝ) (ha : 0 < aCap) :
    ∃ (A : CollisionData) (S : RadialRegistration.Selection c A)
      (F : FactorFamily (elementaryBoundary c)),
    S.blocks.a ≤ aCap ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let plans := registeredPlans F m k
      let op := operating S F ps G
      let w := D.field F plans.1 (op .final)
      let e := D.background F plans.1 (op .final)
      let f := D.factors F plans.1 (op .final)
      let x := D.final F plans.1 (op .final)
      RegisteredPair F plans.1 plans.2 (op .final) (op .stopped) ∧
      ScalarContinuum x ∧ Assigned x f ∧ Canonical.FactorBounds f ∧
      Canonical.Linearizes e D.S ∧ Canonical.Radiation w e := by
  obtain ⟨A,ρ,collision,bits,S,trial,U,hU,F,E,cost,rate,old,angular,hr,small,hThin,_,
    slow,onsets,windows,hRate,hPay,applyAt⟩ :=
    exists_aperture_site c D _ (lt_min ha (high_flight_cap c).1)
  obtain ⟨hCap,hFlight⟩ := le_min_iff.mp small
  refine ⟨_,S,F,hCap,?_⟩
  intro m k ps G plans op w e f x
  obtain ⟨pair,assigned,lin,_,_,radiation⟩ := applyAt m k ps G
  obtain ⟨_,_,continuum,_,_,bounds,_⟩ :=
    ChartRestriction.pair D.positive D.chart F plans.1 plans.2 (op .final) (op .stopped)
  refine ⟨pair,continuum,assigned,bounds,lin,radiation ?_⟩
  intro L b hs hClock
  exact Aperture.far S trial D F plans.1 (op .final) (S.bounds U hU) hU hr
    hFlight (.of_forall fun _ => le_rfl) angular windows hRate onsets hPay hThin slow hs
    (by norm_num) hClock

/-- At arbitrary positive measured constants there is a field and
background satisfying all the radiation conclusions on one realization. -/
theorem theorem4 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x), Canonical.Radiation w e := by
  obtain ⟨D⟩ := exists_registeredSlab c one_pos one_pos one_pos
  obtain ⟨A,S,F,_,registered⟩ := exists_registered_radiation c D 1 one_pos
  let plans := registeredPlans F Nat.succ (fun j => j+2)
  let pulse (v : Test) : Probe := fun _ => ⟨momentumPulse v, momentum_shift_zero v⟩
  let ps : CalibrationFit → List Probe := fun _ => [pulse calibrationInner,pulse calibrationOuter]
  let op := operating S F ps (fun _ _ _ => False)
  obtain ⟨_,_,_,_,_,radiation⟩ := registered Nat.succ (fun j => j+2) ps (fun _ _ _ => False)
  exact ⟨D.final F plans.1 (op .final),D.field F plans.1 (op .final),
    D.background F plans.1 (op .final),radiation⟩

end QG.Scalar.Dynamics.Radiation
