import QG.Scalar.Geometry.Radial.Evolution.RadialConformalComparison
import QG.Scalar.Geometry.Radial.Mesh.RadialMomentumOverlap

/-! The positive metric, ADM mass and angular curvature coincide
throughout any overlap of regular radial solves of the same scalar datum. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical.BH.FractionSymbol
open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

/-- The radial constraints determine the physical quantities read by
the six-mass observable on an overlap of regular scalar solves. -/
theorem regularSolve_radial_observables_eq {q : Amp} {a₁ a₂ : Aux} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : regularSolve q a₁ ψ₁) (h₂ : regularSolve q a₂ ψ₂)
    (hS : ScalarOnly (toEnergy units q)) (hq : radialScalar q) :
    EqOn ψ₁ ψ₂ (Ici 0) ∧ mass ψ₁ = mass ψ₂ ∧
      EqOn (angularCurvature q a₁) (angularCurvature q a₂) (Ioi 0) := by
  let y := toEnergy units q
  let u (x : Space3) := ψ₁ ‖x‖
  let v (x : Space3) := ψ₂ ‖x‖
  let P (x : Space3) := u x ^ 4 • spatialMomentum units y a₁ x
  let F (x : Space3) := Real.pi * ∑ i, partialD (position y sc) i x ^ 2
  let G (x : Space3) := Real.pi * velocity y sc x ^ 2 + 32 * Real.pi ^ 2 * dot3 (P x) (P x)
  have hMomentum (x : Space3) : P x = v x ^ 4 • spatialMomentum units y a₂ x :=
    regularSolve_weightedMomentum_eq_everywhere h₁ h₂ hS hq x
  have hG (x : Space3) : 0 ≤ G x := by
    have hP : 0 ≤ dot3 (P x) (P x) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (P x i j)
    exact add_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) (mul_nonneg (by positivity) hP)
  have hU (x : Space3) : -grad2 u x = F x * u x + G x * u x ^ (-7 : ℤ) :=
    (h₁.2.2.1 x).2.2.2.2
  have hV (x : Space3) : -grad2 v x = F x * v x + G x * v x ^ (-7 : ℤ) := by
    unfold G
    rw [hMomentum]
    exact (h₂.2.2.1 x).2.2.2.2
  have hConformal : u = v := conformal_factor_unique (h₁.2.2.2.1 2) (h₂.2.2.2.1 2)
    (fun x => (h₁.2.2.1 x).1) (fun x => (h₂.2.2.1 x).1)
    h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1 hG hU hV
  have hTrace : EqOn ψ₁ ψ₂ (Ici 0) := by
    intro r hr
    have hn : ‖radialPoint r‖ = r := by
      rcases (mem_Ici.mp hr).eq_or_lt with he | hp
      · simp [← he, radialPoint]
      · exact norm_radialPoint_of_pos hp
    simpa only [u, v, hn] using congrFun hConformal (radialPoint r)
  refine ⟨hTrace, congrArg (fun w : Function3 => -(∫ x, grad2 w x) / (2 * Real.pi)) hConformal, ?_⟩
  intro r hr
  have hp : 0 < r := hr
  rw [(regularSolve_positive_radius_ode h₁ hS hq hp).2.2.2,
    (regularSolve_positive_radius_ode h₂ hS hq hp).2.2.2,
    regularSolve_radialAngularMomentum_eq h₁ h₂ hS hq hp, hTrace (mem_Ici.mpr hp.le)]

end QG.Scalar.Geometry
