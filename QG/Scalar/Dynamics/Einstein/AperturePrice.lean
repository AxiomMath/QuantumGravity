import QG.Scalar.Dynamics.Einstein.ApertureBound
import QG.Scalar.Fields.Newton.Angular.HighAngularPrice

/-! Equivalence with the full signed angular test. The seven readings
are independent of the angular tolerance, and physical representatives
exhaust the strong phase. -/

noncomputable section
open scoped Polynomial

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering Fields QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem aperture_bound_iff (c : Constants) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : ℝ[X]) (ε : ℝ) :
    ApertureBound c a hj hb hbj hℓ p ε ↔ HighAngularPrice c a hj hb hbj hℓ p ε := by
  constructor
  · rintro ⟨h₁,h₂,N,hN,price⟩
    refine ⟨h₁,h₂,N,hN,?_⟩
    intro M d F hStep hTurn hLambda i hi L hL hRatio
    rw [high_angular_activation d hStep hTurn hLambda]
    obtain ⟨cut,jets⟩ := price d i hi hL hRatio
    refine ⟨?_,jets⟩
    funext x
    obtain ⟨y,hy,hyx⟩ := freeSpace_realize x.property
    rw [← (Subtype.ext hyx : trialStrongPoint hy = x),Function.comp_apply,newtonCut_apply]
    exact cut hy
  · rintro ⟨h₁,h₂,N,hN,price⟩
    refine ⟨h₁,h₂,N,hN,?_⟩
    intro M d i hi L hL hRatio
    obtain ⟨cut,jets⟩ := price d trialProfiles rfl rfl rfl i hi hL hRatio
    refine ⟨?_,jets⟩
    intro y hy
    have h := congrFun cut (trialStrongPoint hy)
    rw [Function.comp_apply,newtonCut_apply] at h
    exact h

end QG.Scalar.Dynamics.Einstein
