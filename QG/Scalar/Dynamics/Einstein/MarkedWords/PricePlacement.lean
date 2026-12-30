import QG.Scalar.Dynamics.Einstein.MarkedWords.PriceWord

/-! Price the two orientations of the registered placement and the actual radial wait. -/

noncomputable section

open Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness QG.Approximation
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c}

/-- In each orientation the marked factors act in placed coordinates, while
the regular factor already acts on the output carrier. -/
theorem PriceWord.placement (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    (hMarked : let f := registeredFactors F p o
      ∀ X ∈ [f.emission, f.occupied, f.clockRotation, f.binding],
        let Y : Unitary completedHilbert completedHilbert :=
          (f.placement.symm.trans X).trans f.placement
        R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1))
    (hRegular : let f := registeredFactors F p o
      R.PricedBlock (fun _ => f.regular) ∧ R.PricedBlock (fun _ => f.regular.symm))
    (hOrder : let f := registeredFactors F p o
      ∀ q : ℝ, 0 < q → PowerOrderOn (base c).F.energy f.regular univ q q ∧
        PowerOrderOn (base c).F.energy f.regular.symm univ q q) :
    let f := registeredFactors F p o
    let W := (f.placement.symm.trans (pulsePrefix f)).trans f.regular
    R.PriceWord (fun _ => W) ∧ R.PriceWord (fun _ => W.symm) := by
  intro f W
  obtain ⟨he, hei⟩ := hMarked f.emission (by simp [f])
  obtain ⟨ho, hoi⟩ := hMarked f.occupied (by simp [f])
  obtain ⟨hc, hci⟩ := hMarked f.clockRotation (by simp [f])
  obtain ⟨hb, hbi⟩ := hMarked f.binding (by simp [f])
  have hReg := PriceWord.const hRegular.1 (fun q hq => (hOrder q hq).1)
  have hRegInv := PriceWord.const hRegular.2 (fun q hq => (hOrder q hq).2)
  have hForward :=
    ((((PriceWord.marked he).trans (.marked ho)).trans (.marked hci)).trans (.marked hb)).trans hReg
  have hInverse :=
    (((hRegInv.trans (.marked hbi)).trans (.marked hc)).trans (.marked hoi)).trans (.marked hei)
  have hAssembly (P E O C B G : Unitary completedHilbert completedHilbert) :
      let placed (X : Unitary completedHilbert completedHilbert) := (P.symm.trans X).trans P
      let W₀ := (P.symm.trans ((((E.trans O).trans C.symm).trans B).trans P)).trans G
      W₀ = ((((placed E).trans (placed O)).trans (placed C).symm).trans (placed B)).trans G ∧
      W₀.symm = ((((G.symm.trans (placed B).symm).trans (placed C)).trans
        (placed O).symm).trans (placed E).symm) := by
    intro placed W₀
    constructor <;> apply LinearIsometryEquiv.ext <;> intro v <;>
      simp only [W₀, placed, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_symm]
  obtain ⟨hForwardEq, hInverseEq⟩ := hAssembly f.placement f.emission f.occupied
    f.clockRotation f.binding f.regular
  exact ⟨(congrArg (fun U => R.PriceWord (fun _ => U)) hForwardEq).mpr hForward,
    (congrArg (fun U => R.PriceWord (fun _ => U)) hInverseEq).mpr hInverse⟩

/-- The signed radial wait is one ordinary block. -/
theorem PriceWord.wait (hr : R.Enclosed) (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {pack : Packets (finalCut F p o)} {collision : CollisionData}
    (D : RadialProduct.Data pack collision (registeredFactors F p o))
    (hOrd : ∀ j : ℝ, 0 < j → PowerOrderOn (base c).F.energy F.radial.map univ j j ∧
      PowerOrderOn (base c).F.energy F.radial.map.symm univ j j) (T : ℝ) :
    R.PriceWord (fun L => pulseRadialWait (registeredFactors F p o) (L*T)) :=
  -- The cut and the base share the radial map and free phase.
  let f : Factors (base c) := { registeredFactors F p o with }
  .ordinary ⟨hr.priced_wait F p o D T,
    fun j hj => uniform_order_wait f hj (hOrd j hj) T⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows
