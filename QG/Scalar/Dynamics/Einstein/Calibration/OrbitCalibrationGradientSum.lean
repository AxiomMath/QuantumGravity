import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGradientOrder

/-! The gradient sum pays all polynomial moments with only one
order-two centre. The estimate at order zero also gives uniform tails. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

theorem orbit_gradient_sum (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {L : ℝ}, 0 < L → ∀ (D : Finset ℕ) (j : ℕ → ℕ)
      {x z : Amp}, X k x → X 2 x → Amplitude z → ∀ (y v : ℕ → E) (m : ℕ → Space3 → ℝ),
      (∀ d ∈ D, frameRep (y d) =ᵐ[volume] dilate (L / (2:ℝ)^d) x) →
      (∀ d ∈ D, frameRep (v d) =ᵐ[volume] weightAmp (m d) (dilate (L / (2:ℝ)^d) z)) →
      (∀ d ∈ D, ∀ p, |m d p| ≤ ‖p‖ * bracket ((L / (2:ℝ)^d) • p)^k) →
      (∑ d ∈ D, Real.sqrt (L / (2:ℝ)^d) * orbitGradientCost (j d) (y d) (v d)) ≤
        C * normAmp z * xNorm k x * xNorm 2 x := by
  obtain ⟨A,hA,h⟩ := orbit_gradient_order k
  obtain ⟨B,hB,hSum⟩ := orbit_geometric_price_nat_sum
  obtain ⟨C,hC,hRing⟩ := orbit_ring_physical_weighted_sum k
  refine ⟨A*B+C,by positivity,?_⟩
  intro L hL D j x z hx hx₂ hz y v m hy hv hm
  have hZ : 0 ≤ normAmp z := Real.sqrt_nonneg _
  have hX : 0 ≤ xNorm k x := Real.sqrt_nonneg _
  have hX₂ : 0 ≤ xNorm 2 x := Real.sqrt_nonneg _
  have hR := hRing hL D j hz hx hx₂ m
    (fun d hd => amplitude_of_ae_eq (screen_valid (v d)) (hv d hd)) hm
  refine (Finset.sum_le_sum (s := D) fun d hd =>
    h (j d) (div_pos hL (by positivity : 0 < (2:ℝ)^d))
      hx hx₂ hz (y d) (v d) (hy d hd) (hv d hd) (hm d hd)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSum hL D) hA) hZ) hX) hX₂
  exact (add_le_add ht hR).trans_eq (by ring)

/-- The compact-scale reduction for convergence uses a summable
majorant even for the two high slots, since one is a fixed centre. -/
theorem orbit_gradient_geometric :
    ∃ C ≥ (0:ℝ), ∀ (j : ℕ) {B : ℝ}, 0 < B → ∀ {x z : Amp} {m : Space3 → ℝ},
      X 2 x → Amplitude z → ∀ y v : E,
      frameRep y =ᵐ[volume] dilate B x →
      frameRep v =ᵐ[volume] weightAmp m (dilate B z) →
      (∀ p, |m p| ≤ ‖p‖) →
      Real.sqrt B * orbitGradientCost j y v ≤
        C * orbitGeometricPrice B * normAmp z * normAmp x * xNorm 2 x := by
  obtain ⟨C,hC,h⟩ := orbit_gradient_order 0
  obtain ⟨A,hA,hRing⟩ := orbit_ring_screen_bound
  obtain ⟨K,hK,hWeight⟩ := orbit_calibration_weighted_ring_bounds 0
  refine ⟨C + 80*K*A^2,by positivity,?_⟩
  intro j B hB x z m hx hz y v hy hv hm
  have hx₀ := (Geometry.lower_X (by decide : 0 ≤ 2) hx).1
  have hx' := (Geometry.Dirichlet.amplitude_norm_of_order hx).1
  have hm₀ (p) : |m p| ≤ ‖p‖ * bracket (B • p)^0 := by simpa only [pow_zero,mul_one] using hm p
  have hp := h j hB hx₀ hx hz y v hy hv hm₀
  rw [Geometry.Dirichlet.xNorm_zero_eq_normAmp] at hp
  have ht := ((hWeight j hB).1 (dilate_valid hB hz)
    (amplitude_of_ae_eq (screen_valid v) hv) hm₀).1
  have ha := (hRing j (dilate_valid hB hz)).1
  have hu := (hRing j (dilate_valid hB hx')).2
  rw [pow_zero,mul_one] at ht
  rw [normAmp_dilate hB] at ha hu
  have ht' := ht.trans (mul_le_mul_of_nonneg_left ha hK)
  have hZ : 0 ≤ normAmp z := Real.sqrt_nonneg _
  have hX : 0 ≤ normAmp x := Real.sqrt_nonneg _
  have hp' := mul_le_mul (orbit_anchor_mass_scaled j hB hx)
    (mul_le_mul ht' hu (orbit_third_mass_nonneg _ _) (by positivity))
    (mul_nonneg (orbit_anchor_mass_nonneg _ _) (orbit_third_mass_nonneg _ _))
    (mul_nonneg (mul_nonneg (by norm_num) (orbit_geometric_price_nonneg _)) (Real.sqrt_nonneg _))
  exact hp.trans ((add_le_add le_rfl
    (show _ ≤ 80*K*A^2*orbitGeometricPrice B*normAmp z*normAmp x*xNorm 2 x by
      linarith only [hp'])).trans_eq (by ring))

end QG.Scalar.Dynamics.Einstein
