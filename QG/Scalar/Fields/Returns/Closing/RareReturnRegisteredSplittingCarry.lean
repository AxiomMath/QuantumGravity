import QG.Scalar.Fields.Returns.Closing.RareReturnRegisteredScaledCarry
import QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

/-! The uniform comoving carry for the installed two-colour rotation. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering Canonical

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The signed flows on the original splitting windows control the inverse
of their product in the laboratory energy graph. The outer factor inherits
its global graph law from the registered regular factor and this inverse.
The low input still uses the physical floor and homogeneous radial graph. -/
theorem rareReturn_registered_scaled_carry_of_splitting {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hAssigned : Assigned x f)
    (hFactors : FactorBounds f) (Z Q : Unitary x.H x.H) (hZ : w.Rotation C R ρ S Z)
    (hRegular : f.regular = Z.trans Q) {d₁ d₂ p K : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hPrefix : ∀ v, boundedEnergy x d₁ v →
      f.placement (f.binding (f.clockRotation.symm (f.occupied (f.emission v)))) = v)
    (hOuter : ∀ v, boundedEnergy x d₂ v → Q v = v)
    (hLow : ∀ {v z : x.H.E}, boundedEnergy x d₂ v →
      Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) v z →
      ∃ y, Graph (x.F.energy.mult (radialFockEnergySymbol 0 p)) (f.radial v) y ∧ ‖y‖ ≤ K*‖z‖) :
    ∃ m M : ℝ, p ≤ m ∧ 0 ≤ M ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {v y : x.H.E},
      Graph (x.F.energy.power m) ((x.F.scaling L).symm v) y →
      x.F.energy.graphBound p ((x.F.scaling L).symm (x.energyMap (x.J v))) (M*‖y‖) := by
  obtain ⟨V, hProduct, hInv, hFlow⟩ := rareReturn_splittingWindow_scaledFlows C R hρ hρ₀ hρ₁
    w hd hcap S Z hZ
  have hColourInv (i : Fin 2) : GraphControl x.F.energy (V i 1).symm := by
    intro q hq
    obtain ⟨D, hD, hFlow⟩ := hFlow q hq
    have hOne : 1*c.hbar = c.hbar := one_mul _
    have hOrbit := hFlow (L := 1) le_rfl i
    rw [hOne, ← hF] at hOrbit
    refine ⟨q, D, hq, hD, fun u => ?_⟩
    rw [hInv i]
    exact hOrbit (-1) ⟨le_rfl, by norm_num⟩ ⟨u.prop, rfl⟩
  have hZinv : GraphControl x.F.energy Z.symm := by
    rw [hProduct, LinearIsometryEquiv.symm_trans]
    exact graphControl_trans (hColourInv 1) (hColourInv 0)
  have hQ : Q = Z.symm.trans f.regular := by
    rw [hRegular]
    ext v
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  have hControl : GraphControl x.F.energy (Q.trans f.radial) := by
    rw [hQ]
    exact graphControl_trans (graphControl_trans hZinv (hFactors f.regular (by simp)).1)
      (hFactors f.radial (by simp)).1
  exact rareReturn_registered_scaled_carry S hF hAssigned hFactors V Q
    (hRegular.trans (congrArg (fun Z => Z.trans Q) hProduct)) hd₁ hd₂ hp hK
    hPrefix hOuter hLow hControl hFlow

end QG.Scalar.Fields
