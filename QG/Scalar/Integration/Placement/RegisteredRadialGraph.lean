import QG.Scalar.Integration.Registered
import QG.Scalar.Integration.Placement.PrincipalInverseOrders
import QG.Scalar.Scattering.Radial.RadialProductEnds

/-! The physical radial product supplies the same-order estimate on the canonical cut. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation QG.Canonical.RadialGroup QG.Spectral
open QG.Scalar.Scattering
open private energy_power_free free_cancel times_neBot from QG.Scalar.Scattering.Radial.RadialTranslateComposition

variable {c : Constants}

/-- A single date with the uniform graph bound suffices for the stationary
operator. Free propagation preserves the source graph and its output norm. -/
theorem powerOrderOn_of_uniformTranslateGraphBound {x : Realized c} {U : Unitary x.H x.H}
    {out : Bool} (hE : x.F.energy.nonnegative) (h : UniformTranslateGraphBound x U out) {p : ℝ} (hp : 0 ≤ p) :
    PowerOrderOn x.F.energy U univ p p := by
  apply powerOrderOn_of_higher hE hp
    (show p ≤ p + 1 by linarith)
  obtain ⟨C, hC, hEventually⟩ := h (p + 1) (by positivity)
  let _ := times_neBot out
  obtain ⟨t, ht⟩ := hEventually.exists
  refine ⟨C, hC, fun v _ w hw => ?_⟩
  obtain ⟨z, hz, hzn⟩ := ht _ _ (energy_power_free x (p+1) (-t) hw)
  have hz' := energy_power_free x (p+1) t hz
  rw [freeTranslate_apply, free_cancel, free_cancel] at hz'
  exact ⟨x.F.free t z, hz', by simpa only [free_norm] using hzn⟩

/-- Both graph bounds of the installed radial factor follow from its six
physical factors, including the low insertion and shift. This only uses
their same-order graph bounds and the exact product identity. -/
theorem registeredRadialProduct_power {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    {B : Packets (finalCut F p o)} {A : CollisionData}
    (R : QG.Canonical.RadialProduct.Data B A (registeredFactors F p o))
    {out : Bool} (h : R.EndGraphBounds out) {e : ℝ} (he : 0 ≤ e) :
    let E := (elementaryBoundary c).boundary.fock.energy
    PowerOrderOn E F.radial.map univ e e ∧ PowerOrderOn E F.radial.map.symm univ e e := by
  let x := finalCut F p o
  let P₀ := R.pulse.apply
  let P₁ := R.upper.fit.map
  let P₂ := R.low.shift.run 1
  let P₃ := R.low.insert.run 1
  let P₄ := R.upper.frame.swap
  let P₅ := R.upper.insert.run 1
  have h₀ := h P₀ (by simp [P₀])
  have h₁ := h P₁ (by simp [P₁])
  have h₂ := h P₂ (by simp [P₂])
  have h₃ := h P₃ (by simp [P₃])
  have h₄ := h P₄ (by simp [P₄])
  have h₅ := h P₅ (by simp [P₅])
  let f := registeredFactors F p o
  have hProduct : f.radial = ((((P₀.trans P₁).trans P₂).trans P₃).trans P₄).trans P₅ := by
    apply LinearIsometryEquiv.ext
    intro v
    exact R.product v
  have hForward : UniformTranslateGraphBound x f.radial out := by
    rw [hProduct]
    exact ((((h₀.1.trans h₁.1).trans h₂.1).trans h₃.1).trans h₄.1).trans h₅.1
  have hReverse : UniformTranslateGraphBound x f.radial.symm out := by
    rw [hProduct]
    simp only [LinearIsometryEquiv.symm_trans]
    exact h₅.2.trans (h₄.2.trans (h₃.2.trans (h₂.2.trans (h₁.2.trans h₀.2))))
  have hE : x.F.energy.nonnegative := (elementaryBoundary c).free.positive
  exact ⟨powerOrderOn_of_uniformTranslateGraphBound hE hForward he,
    powerOrderOn_of_uniformTranslateGraphBound hE hReverse he⟩

end QG.Scalar.Integration
