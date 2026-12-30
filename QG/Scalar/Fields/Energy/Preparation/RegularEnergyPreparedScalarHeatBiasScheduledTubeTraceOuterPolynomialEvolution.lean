import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeTraceOuterPolynomial
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-! Use the polynomial outer price in the physical radial constraint and its evolution recurrence. -/

noncomputable section

open Filter Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open private constraintVelocity velocityDomain open_velocityDomain constraintVelocity_smooth
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeConstraintPrice
open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
open private tubeRatio_subpower_const tubeRatio_subpower_mul tubeRatio_subpower_add
  tubeRatio_subpower_max tubeRatio_subpower_pow
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-- For the actual positive-radius constraint, the derivative price uses the
explicit evolution recurrence with the polynomial outer velocity price. -/
theorem regularHeatScheduledTube_constraint_polynomial_price (n : ℕ) (hn : 1 ≤ n)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ K ≥ (0 : ℝ), ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {O : Set (X × ℝ)}, IsOpen O →
      ∀ {q : X → Amp} {a : X → Aux} {ψ : X → ℝ → ℝ},
      (∀ p ∈ O, 0 < p.2 ∧ regularSolve (q p.1) (a p.1) (ψ p.1) ∧
        ScalarOnly (toEnergy units (q p.1)) ∧ radialScalar (q p.1)) →
      let u := radialConstraintState q a ψ
      let G := fun p : X × ℝ => (p.2, velocity (toEnergy units (q p.1)) sc (radialPoint p.2),
        fun i => partialD (position (toEnergy units (q p.1)) sc) i (radialPoint p.2))
      ContDiffOn ℝ n u O → ContDiffOn ℝ n G O →
      ∀ {M lR lU : ℝ}, 0 < lR → 0 < lU →
      ∀ {z : X × ℝ}, z ∈ O → lR ≤ z.2 → lU ≤ (u z).1 → ‖(G z, u z)‖ ≤ M →
      ∀ {B : ℝ}, 1 ≤ B →
      (∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun x => u (x, z.2)) z.1‖ ≤ A * B ^ m) →
      (∀ m ≤ n, ‖iteratedFDeriv ℝ m G z‖ ≤ A * B ^ m) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m u z‖ ≤
        regularHeatScheduledTubeEvolutionPrice A (K * (1 + M) ^ 3 * (1 + lR⁻¹ + lU⁻¹) ^ (n + 7)) n * B ^ m := by
  obtain ⟨K, hK, hOuter⟩ := regularHeatScheduledTube_constraint_outer_polynomial n
  refine ⟨K, hK, ?_⟩
  intro X _ _ O hO q a ψ hSolve u G hu hG M lR lU hlR hlU z hz hr hFloor hVal B hB hSlice hForcing
  have hMap : MapsTo (fun p => (G p, u p)) O velocityDomain := by
    intro p hp
    obtain ⟨hr, hs, _, _⟩ := hSolve p hp
    have hPos := (hs.2.2.1 (radialPoint p.2)).1
    change 0 < ψ p.1 ‖radialPoint p.2‖ at hPos
    rw [norm_radialPoint_of_pos hr] at hPos
    exact ⟨hr, hPos⟩
  have hEq (p : X × ℝ) (hp : p ∈ O) : fderiv ℝ u p (0, 1) = constraintVelocity (G p, u p) := by
    obtain ⟨hr, hs, hSc, hRad⟩ := hSolve p hp
    obtain ⟨h₁, h₂, h₃, _⟩ := regularSolve_positive_radius_ode hs hSc hRad hr
    have hRadius : HasDerivAt (fun r => u (p.1, r)) (constraintVelocity (G p, u p)) p.2 :=
      h₁.prodMk (h₂.prodMk h₃)
    have hN : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
    have hDiff := ((hu.contDiffAt (hO.mem_nhds hp)).of_le hN).differentiableAt one_ne_zero
    have hJoint : HasDerivAt (fun r => u (p.1, r)) (fderiv ℝ u p (0, 1)) p.2 := by
      have h := (hDiff.hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h
      exact h
    exact hJoint.deriv.symm.trans hRadius.deriv
  have hM := (norm_nonneg _).trans hVal
  have hC : 0 ≤ K * (1 + M) ^ 3 * (1 + lR⁻¹ + lU⁻¹) ^ (n + 7) := by positivity
  exact regularHeatScheduledTube_evolution_price_le n hA hC hO open_velocityDomain hz hu hG
    (constraintVelocity_smooth n) hMap hEq (hOuter hlR hlU (G z, u z) hVal hr hFloor)
    hB hSlice hForcing

/-- The explicit evolution recurrence preserves a subpower price at every fixed order. -/
theorem regularHeatScheduledTube_evolution_price_subpower {A C : ℕ → ℝ}
    (hA : subpower atTop r A 0) (hC : subpower atTop r C 0) (n : ℕ) :
    subpower atTop r (fun j => regularHeatScheduledTubeEvolutionPrice (A j) (C j) n) 0 := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    dsimp only [regularHeatScheduledTubeEvolutionPrice]
    exact tubeRatio_subpower_max ih (tubeRatio_subpower_add hA
      (tubeRatio_subpower_mul (tubeRatio_subpower_const _)
        (tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _) hC)
          (tubeRatio_subpower_pow (tubeRatio_subpower_max hA ih) n))))

/-- The physical constraint price is subpower when the input jet prefactor,
forcing/state cap and both reciprocal floors are subpower at the same dyads. -/
theorem regularHeatScheduledTube_constraint_polynomial_subpower {A M lR lU : ℕ → ℝ}
    (hA : subpower atTop r A 0) (hM : subpower atTop r M 0)
    (hR : subpower atTop r (fun j => (lR j)⁻¹) 0)
    (hU : subpower atTop r (fun j => (lU j)⁻¹) 0) (K : ℝ) (n : ℕ) :
    subpower atTop r (fun j => regularHeatScheduledTubeEvolutionPrice (A j)
      (K * (1 + M j) ^ 3 * (1 + (lR j)⁻¹ + (lU j)⁻¹) ^ (n + 7)) n) 0 :=
  regularHeatScheduledTube_evolution_price_subpower hA
    (tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const K)
      (tubeRatio_subpower_pow (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hM) 3))
      (tubeRatio_subpower_pow (tubeRatio_subpower_add
        (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hR) hU) (n + 7))) n

end QG.Scalar.Fields
