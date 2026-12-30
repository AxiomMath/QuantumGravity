import QG.Scalar.Fields.Returns.Sharp.SharpEmissionEnclosure
import QG.Scalar.Fields.Returns.Sharp.SharpReturnSlack

/-! The spectral comparison for true charge on the unchanged enclosure uses
only the principal factors. Their agreement on the test vector suffices. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Recognition QG.Spectral QG.Canonical.BindingRanges

variable {c : Constants} {x : Realized c} {f : Factors x}
  {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {T : QG.Canonical.BH.IdleLaw.Table B}
  {D : QG.Canonical.BH.IdleLaw.Placement M T} {L : QG.Canonical.BH.IdleLaw.Chart D}

/-- The map into spectral coordinates on the unchanged enclosure has just
the placement, regular and radial factors. -/
theorem sharpSpectator_energyMap_apply (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ : ℝ} (hδ : 0 < δ) {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → sharpSpectator c δ k σ)
    (hsmall : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ∀ j, frequency c (k j) ≤ 1)
    (hLate : ∀ j, D.Q j v = 0) :
    x.energyMap (x.J v) = f.radial (f.regular (f.placement v)) := by
  obtain ⟨h₁, h₂⟩ := sharpSpectator_finalMap_eq_stopped A E hδ hv hsmall hLate
  rw [hAssigned.1, hAssigned.2.1, h₁, h₂, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- An inverse comparison at the principal factors alone gives the negative
true-energy price, even when the full maps have a larger order loss. -/
theorem sharpSpectator_true_inversePower_of_principal (hAssigned : Assigned x f) (A : Binding M)
    (E : QG.Canonical.BH.IdleLaw.Link D L) {δ : ℝ} (hδ : 0 < δ) {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → sharpSpectator c δ k σ)
    (hsmall : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      ∀ j, frequency c (k j) ≤ 1)
    (hLate : ∀ j, D.Q j v = 0) {a d q r C : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hq : 0 ≤ q) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (henergy : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
      d*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1)
    (hCompare : ∀ u z, Graph (x.F.energy.power q) u z →
      x.F.energy.graphBound r (f.placement.symm (f.regular.symm (f.radial.symm u))) (C*‖z‖)) :
    x.D.energy.graphBound (-q) (x.J v) (C*d^(-r)*a^(-(5*r/3))*‖v‖) := by
  have hTransport : Transported x.D.energy x.F.energy x.energyMap := by
    intro S hS u
    rw [x.C.energy S hS, x.F.totalEnergy S hS]
    exact x.Q.charges _ (measurable_fst hS) u
  have he := sharpSpectator_energyMap_apply hAssigned A E hδ hv hsmall hLate
  let U := (f.placement.trans f.regular).trans f.radial
  have hU : U v = x.energyMap (x.J v) := he.symm
  obtain ⟨z, hz, hzn⟩ := sharp_physical_inversePower_price_of_loss
    x.F.energy (QG.Boson.freeOrbit x.F c.quantum).positive U hr hq hC ha hd hCompare henergy
  refine ⟨x.energyMap.symm z, ?_, by simpa only [LinearIsometryEquiv.norm_map] using hzn⟩
  apply (transportPower hTransport (-q) _ _).mpr
  rw [← hU, LinearIsometryEquiv.apply_symm_apply]
  exact hz

end QG.Scalar.Fields
