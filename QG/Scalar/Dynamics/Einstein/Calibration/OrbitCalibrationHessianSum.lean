import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationHessianOrder
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRingPhysical

/-! The uniform energy Hessian cost over finite physical dyadic schedules. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

local notation "E" => (screenSpace : Type)

/-- Bounded overlap pays the two open anchor slots. All other terms
are summable by the geometric price. -/
theorem orbit_hessian_cost_dyadic_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ (D : Finset ℕ) (j : ℕ → ℕ) {x w z : Amp},
      X 2 x → Amplitude w → Amplitude z → ∀ (y u v : ℕ → E) (m : ℕ → Space3 → ℝ),
      (∀ d ∈ D, frameRep (y d) =ᵐ[volume] dilate (L / (2 : ℝ)^d) x) →
      (∀ d ∈ D, frameRep (u d) =ᵐ[volume] dilate (L / (2 : ℝ)^d) w) →
      (∀ d ∈ D, frameRep (v d) =ᵐ[volume] weightAmp (m d) (dilate (L / (2 : ℝ)^d) z)) →
      (∀ d ∈ D, ∀ p, |m d p| ≤ ‖p‖) →
      (∑ d ∈ D, Real.sqrt (L / (2 : ℝ)^d) * orbitHessianCost (j d) (y d) (u d) (v d)) ≤
        C * normAmp z * normAmp w * xNorm 2 x := by
  obtain ⟨A, hA, hGeo⟩ := orbit_hessian_geometric
  obtain ⟨G, hG, hPrice⟩ := orbit_geometric_price_nat_sum
  obtain ⟨R, hR, hRings⟩ := orbit_ring_physical_weighted_sum 0
  refine ⟨A * G + R, by positivity, ?_⟩
  intro L hL D j x w z hx hw hz y u v m hy hu hv hm
  let B (d : ℕ) := L / (2 : ℝ)^d
  have hB (d : ℕ) : 0 < B d := by dsimp [B]; positivity
  let first (d : ℕ) := Real.sqrt (B d) *
    (orbitAnchorMass (j d) (frameRep (y d)) * orbitJointWeight (j d) (v d) (u d) +
      orbitJointWeight (j d) (y d) (v d) * ‖u d‖ +
      orbitAnchorMass (j d) (frameRep (y d)) *
        (orbitAnchorMass (j d) (frameRep (v d)) + orbitThirdMass (j d) (frameRep (v d))) * ‖u d‖)
  let last (d : ℕ) := Real.sqrt (B d) *
    (orbitAnchorMass (j d) (weightAmp (m d) (dilate (B d) z)) *
      orbitAnchorMass (j d) (dilate (B d) w) * orbitThirdMass (j d) (dilate (B d) x))
  have hw0 : X 0 w := by
    have hWeight : xWeight 0 w = w := by
      funext p
      simp [xWeight, weightedAmp]
    simpa only [X, hWeight] using hw
  have hW0 : xNorm 0 w = normAmp w := Geometry.Dirichlet.xNorm_zero_eq_normAmp w
  have hMValid (d : ℕ) (hd : d ∈ D) : Amplitude (weightAmp (m d) (dilate (B d) z)) :=
    (amplitude_congr (hv d hd)).mp (screen_valid (v d))
  have hM0 (d : ℕ) (hd : d ∈ D) (p : Space3) :
      |m d p| ≤ ‖p‖ * bracket (B d • p) ^ 0 := by
    simpa only [pow_zero, mul_one] using hm d hd p
  have hLast : (∑ d ∈ D, last d) ≤ R * normAmp z * normAmp w * xNorm 2 x := by
    rw [← hW0]
    exact hRings hL D j hz hw0 hx m hMValid hM0
  let N := normAmp z * normAmp w * xNorm 2 x
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  have hFirst : (∑ d ∈ D, first d) ≤ (A * G) * N := by
    calc
      _ ≤ ∑ d ∈ D, orbitGeometricPrice (B d) * (A * N) := by
        refine Finset.sum_le_sum fun d hd => ?_
        exact (hGeo (j d) (hB d) hx hw hz (y d) (u d) (v d)
          (hy d hd) (hu d hd) (hv d hd) (hm d hd)).trans_eq (by dsimp [N]; ring)
      _ = (∑ d ∈ D, orbitGeometricPrice (B d)) * (A * N) := by rw [Finset.sum_mul]
      _ ≤ G * (A * N) := mul_le_mul_of_nonneg_right (hPrice hL D) (mul_nonneg hA hN)
      _ = _ := by ring
  calc
    _ = ∑ d ∈ D, (first d + last d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      dsimp only [orbitHessianCost, first, last]
      rw [orbit_anchor_mass_congr (j d) (hv d hd), orbit_anchor_mass_congr (j d) (hu d hd),
        orbit_third_mass_congr (j d) (hy d hd)]
      ring
    _ = (∑ d ∈ D, first d) + ∑ d ∈ D, last d := by rw [Finset.sum_add_distrib]
    _ ≤ (A * G) * N + R * normAmp z * normAmp w * xNorm 2 x := add_le_add hFirst hLast
    _ = _ := by dsimp [N]; ring

end QG.Scalar.Dynamics.Einstein
