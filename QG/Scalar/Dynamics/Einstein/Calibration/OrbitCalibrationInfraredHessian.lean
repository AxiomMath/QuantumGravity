import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGradientOrder
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInfraredScale

/-! The tested Hessian cost with an infrared output multiplier at a fixed scale. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

set_option autoImplicit false

local notation "H" => fun j (v : screenSpace) => orbitAnchorMass j (frameRep v)
local notation "U" => fun j (v : screenSpace) => orbitThirdMass j (frameRep v)

/-- At fixed positive scale the infrared Hessian cost is uniform in the stage
and controlled by the ordinary norm and inverse moment of each input. -/
theorem orbit_hessian_cost_infrared {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ) {x w z : Amp}, Amplitude x → Amplitude w → Amplitude z →
        Amplitude (weightAmp orbitInfraWeight x) → Amplitude (weightAmp orbitInfraWeight w) →
        ∀ (y u v : screenSpace),
        frameRep y =ᵐ[volume] dilate B x →
        frameRep u =ᵐ[volume] dilate B w →
        frameRep v =ᵐ[volume]
          weightAmp (fun p => ‖p‖ * orbitInfraWeight (B • p)) (dilate B z) →
        Real.sqrt B * orbitHessianCost j y u v ≤
          C * normAmp z * (normAmp x + normAmp (weightAmp orbitInfraWeight x)) *
            (normAmp w + normAmp (weightAmp orbitInfraWeight w)) := by
  obtain ⟨K, hK, hRing⟩ := orbit_ring_screen_bound
  obtain ⟨A, hA, hTest⟩ := orbit_infrared_test_ring_bounds
  let J := 4 * (2 : ℝ) ^ (5/4 : ℝ)
  let S := A * B ^ (-5/4 : ℝ)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  refine ⟨Real.sqrt B * (K * J + J + 2 * K * S + S * K ^ 2), by positivity, ?_⟩
  intro j x w z hx hw hz hix hiw y u v hy hu hv
  let Nx := normAmp x + normAmp (weightAmp orbitInfraWeight x)
  let Nw := normAmp w + normAmp (weightAmp orbitInfraWeight w)
  let Z := normAmp z
  have hNx : 0 ≤ Nx := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hNw : 0 ≤ Nw := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hNorm {a : Amp} {q : screenSpace} (he : frameRep q =ᵐ[volume] dilate B a) :
      normAmp (frameRep q) = normAmp a :=
    (normAmp_ae_eq he).trans (normAmp_dilate hB a)
  obtain ⟨hHy, hUy⟩ := hRing j (screen_valid y)
  have hHu := (hRing j (screen_valid u)).1
  rw [hNorm hy] at hHy hUy
  rw [hNorm hu] at hHu
  have hX : normAmp x ≤ Nx := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hW : normAmp w ≤ Nw := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hHy' : H j y ≤ K * Nx := hHy.trans (mul_le_mul_of_nonneg_left hX hK)
  have hUy' : U j y ≤ K * Nx := hUy.trans (mul_le_mul_of_nonneg_left hX hK)
  have hHu' : H j u ≤ K * Nw := hHu.trans (mul_le_mul_of_nonneg_left hW hK)
  have hUnorm : ‖u‖ ≤ Nw := ((orbit_screen_norm u).symm.trans (hNorm hu)).le.trans hW
  have hDom (p : Space3) (_hp : p ≠ 0) :
      |‖p‖ * orbitInfraWeight (B • p)| ≤ ‖p‖ * ‖B • p‖ ^ (-5/4 : ℝ) := by
    unfold orbitInfraWeight
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg p) (Real.rpow_nonneg (norm_nonneg (B • p)) _))]
  have hJoint {a : Amp} {q : screenSpace} (ha : Amplitude a)
      (hi : Amplitude (weightAmp orbitInfraWeight a)) (he : frameRep q =ᵐ[volume] dilate B a) :
      orbitJointWeight j q v ≤ J * Z * (normAmp a + normAmp (weightAmp orbitInfraWeight a)) := by
    have h := orbit_joint_weight_physical_infrared j q v hB ha (dilate_valid hB hz)
      (amplitude_of_ae_eq (screen_valid v) hv) hi he hv hDom
    rw [normAmp_dilate hB] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (mul_nonneg hJ hZ))
  have hJuv : orbitJointWeight j v u ≤ J * Z * Nw := by
    rw [orbit_joint_weight_symm j v u]
    exact hJoint hw hiw hu
  obtain ⟨hHv, hUv⟩ := hTest j hB hz v hv
  have hTerm₁ : H j y * orbitJointWeight j v u ≤ (K * Nx) * (J * Z * Nw) :=
    mul_le_mul hHy' hJuv (orbit_joint_weight_nonneg j v u) (by positivity)
  have hTerm₂ : orbitJointWeight j y v * ‖u‖ ≤ (J * Z * Nx) * Nw :=
    mul_le_mul (hJoint hx hix hy) hUnorm (norm_nonneg _) (by positivity)
  have hTerm₃ : H j y * (H j v + U j v) * ‖u‖ ≤ (K * Nx) * (S * Z + S * Z) * Nw :=
    mul_le_mul (mul_le_mul hHy' (add_le_add hHv hUv)
      (add_nonneg (orbit_anchor_mass_nonneg j _) (orbit_third_mass_nonneg j _)) (by positivity))
      hUnorm (norm_nonneg _) (by positivity)
  have hTerm₄ : H j v * H j u * U j y ≤ (S * Z) * (K * Nw) * (K * Nx) :=
    mul_le_mul (mul_le_mul hHv hHu' (orbit_anchor_mass_nonneg j _) (by positivity))
      hUy' (orbit_third_mass_nonneg j _) (by positivity)
  calc
    Real.sqrt B * orbitHessianCost j y u v ≤ Real.sqrt B *
        ((K * Nx) * (J * Z * Nw) + (J * Z * Nx) * Nw +
          (K * Nx) * (S * Z + S * Z) * Nw + (S * Z) * (K * Nw) * (K * Nx)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add hTerm₁ hTerm₂) hTerm₃) hTerm₄) (Real.sqrt_nonneg _)
    _ = (Real.sqrt B * (K * J + J + 2 * K * S + S * K ^ 2)) * Z * Nx * Nw := by ring

end QG.Scalar.Dynamics.Einstein
