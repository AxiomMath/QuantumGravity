import QG.Scalar.Laboratory.Communication.Controllers.JointPriceBounds
import QG.Scalar.Integration.Propagation.RegisteredJointSum
import QG.Scalar.Integration.Placement.RegisteredLateGrowth

/-! Joint graph prices on the field-to-spectral map of a later registration. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {c : Constants}

/-- Fixed joint orders give one integer graph price for the map and one for its inverse. -/
theorem JointPrice.exists_of_jointOrders {U : Unitary completedHilbert completedHilbert}
    (h : QG.Scalar.Integration.JointOrders (completedSectors.fock c.hbar) U) :
    ∃ P Q : JointPrice, P.Controls c U ∧ Q.Controls c U.symm := by
  obtain ⟨hForward, hInverse⟩ := h.sum c.quantum
  obtain ⟨P, hP⟩ := JointPrice.exists_of_graphControl hForward
  obtain ⟨Q, hQ⟩ := JointPrice.exists_of_graphControl hInverse
  exact ⟨P, Q, hP, hQ⟩

/-- The field map ends with the particle map and the spectral map begins
with its inverse, leaving the late word, placement, regular and radial maps. -/
private theorem registered_jointWord (r : Registration c) :
    r.x.J.trans r.x.energyMap =
      ((QG.Scalar.Integration.finalLateMap r.F).trans r.F.placement.map).trans (r.F.regular.map.trans r.F.radial.map) := by
  apply LinearIsometryEquiv.ext
  intro v
  change r.F.radial.map (r.F.particle.map.symm (r.F.particle.map
      (r.F.regular.map (r.F.placement.map (QG.Scalar.Integration.finalLateMap r.F v))))) =
    r.F.radial.map (r.F.regular.map (r.F.placement.map (QG.Scalar.Integration.finalLateMap r.F v)))
  rw [r.F.particle.map.symm_apply_apply]

/-- Choose the prices before choosing the final regular and radial product. The product
need only respect the two sequences of prices eventually. The tail may depend on the
product. -/
theorem exists_continuationPrices (V₀ : Unitary completedHilbert completedHilbert)
    (hV₀ : QG.Scalar.Integration.JointOrders (completedSectors.fock c.hbar) V₀)
    (PW QW : ℕ → JointPrice) :
    ∃ P Q : ℕ → JointPrice, ∀ W : Unitary completedHilbert completedHilbert,
      (∀ᶠ k in atTop, (PW k).Controls c W ∧ (QW k).Controls c W.symm) →
      ∀ (r : Registration c) (U : Unitary completedHilbert completedHilbert),
      r.F.placement.map = V₀.trans U → r.F.regular.map.trans r.F.radial.map = W →
      QG.Scalar.Integration.CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp U) 1000 →
      QG.Scalar.Integration.CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp U.symm) 1000 →
      QG.Scalar.Integration.CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp (QG.Scalar.Integration.finalLateMap r.F)) 5 →
      QG.Scalar.Integration.CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp (QG.Scalar.Integration.finalLateMap r.F).symm) (5/3 * 5) →
      ∀ᶠ k : ℕ in atTop, (P k).Controls c (r.x.J.trans r.x.energyMap) ∧
        (Q k).Controls c (r.x.J.trans r.x.energyMap).symm := by
  obtain ⟨PV, QV, hPV, hQV⟩ := JointPrice.exists_of_jointOrders hV₀
  let P (k : ℕ) := ((JointPrice.polynomial k).trans (PV.trans (JointPrice.polynomial k))).trans (PW k)
  let Q (k : ℕ) := (QW k).trans (((JointPrice.polynomial k).trans QV).trans (JointPrice.polynomial k))
  refine ⟨P, Q, ?_⟩
  intro W hW r U hPlace hRegular hU hUInverse hLate hLateInverse
  have hWord : r.x.J.trans r.x.energyMap = ((QG.Scalar.Integration.finalLateMap r.F).trans (V₀.trans U)).trans W := by
    exact (registered_jointWord r).trans (congrArg₂ (fun V T => ((QG.Scalar.Integration.finalLateMap r.F).trans V).trans T)
      hPlace hRegular)
  have hReverse : (((QG.Scalar.Integration.finalLateMap r.F).trans (V₀.trans U)).trans W).symm =
      W.symm.trans ((U.symm.trans V₀.symm).trans (QG.Scalar.Integration.finalLateMap r.F).symm) :=
    LinearIsometryEquiv.ext fun _ => rfl
  have hInverseWord := (congrArg (fun Z : Unitary completedHilbert completedHilbert => Z.symm) hWord).trans hReverse
  filter_upwards [JointPrice.eventually_polynomial (by norm_num) hU,
    JointPrice.eventually_polynomial (by norm_num) hUInverse,
    JointPrice.eventually_polynomial (by norm_num) hLate,
    JointPrice.eventually_polynomial (by norm_num) hLateInverse, hW] with k h₁ h₂ h₃ h₄ hw
  exact ⟨(congrArg ((P k).Controls c) hWord).mpr ((h₃.trans (hPV.trans h₁)).trans hw.1),
    (congrArg ((Q k).Controls c) hInverseWord).mpr (hw.2.trans ((h₂.trans hQV).trans h₄))⟩

/-- Choose the price sequences from the two fixed maps. A later registration
needs only its four polynomial sublevel estimates to select the eventual stage. -/
theorem exists_jointCompositionPrices (V₀ W : Unitary completedHilbert completedHilbert)
    (hV₀ : QG.Scalar.Integration.JointOrders (completedSectors.fock c.hbar) V₀)
    (hW : QG.Scalar.Integration.JointOrders (completedSectors.fock c.hbar) W) :
    ∃ P Q : ℕ → JointPrice, ∀ (r : Registration c) (U : Unitary completedHilbert completedHilbert),
      r.F.placement.map = V₀.trans U → r.F.regular.map.trans r.F.radial.map = W →
      QG.Scalar.Integration.CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp U) 1000 →
      QG.Scalar.Integration.CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp U.symm) 1000 →
      QG.Scalar.Integration.CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp (QG.Scalar.Integration.finalLateMap r.F)) 5 →
      QG.Scalar.Integration.CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp (QG.Scalar.Integration.finalLateMap r.F).symm) (5/3 * 5) →
      ∀ᶠ k : ℕ in atTop, (P k).Controls c (r.x.J.trans r.x.energyMap) ∧
        (Q k).Controls c (r.x.J.trans r.x.energyMap).symm := by
  obtain ⟨PW, QW, hPW, hQW⟩ := JointPrice.exists_of_jointOrders hW
  obtain ⟨P, Q, prices⟩ := exists_continuationPrices V₀ hV₀ (fun _ => PW) (fun _ => QW)
  exact ⟨P, Q, prices W (.of_forall fun _ => ⟨hPW, hQW⟩)⟩

end QG.Scalar.Measurements.Laboratory
