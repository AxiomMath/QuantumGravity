import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationAnchor
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRings
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTripleSum

/-! The localized plane bound on separate inputs, before pairing with
either quadratic. All constants are independent of the stage and width. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open Canonical.BH.RegularFlow
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {j : ℕ} (B : Assignment j) {ℓ : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

def orbitPlaneTriple (c : Constants) (j : ℕ) (ℓ : ℝ) (p : Space3) (z : Fin 3 → Amp) : ℝ :=
  ∑ s : Fin 3 → Index j, (((assignedMask s).term c).form
    (fun t => coordinates 0 (orbitLocalWave (s t) ℓ (z t) p))).re

theorem orbit_plane_triple_bound (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) {ℓ : ℝ}, 0 < ℓ → ∀ p (z : Fin 3 → Amp),
      (∀ t, Amplitude (z t)) →
      |orbitPlaneTriple c j ℓ p z| ≤ C * ∑ σ : Equiv.Perm (Fin 3),
        orbitAnchorMass j (z (σ 0)) * orbitAnchorMass j (z (σ 1)) * orbitThirdMass j (z (σ 2)) := by
  obtain ⟨C,hC,h⟩ := orbit_calibration_triple_sum c
  refine ⟨C,hC,?_⟩
  intro j ℓ hℓ p z hz
  let W (r : Fin 3) (t : Index j) := orbitLocalWave t ℓ (z r) p
  let H (r : Fin 3) := ∑ t : Index j,
    if responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings then normAmp (W r t) else 0
  let U (r : Fin 3) := ∑ t : Index j, if responseCalibrationRingIndex t ∈ responseCalibrationThirdRings j
    then Real.sqrt (radius t) * normAmp (W r t) else 0
  have hW (r : Fin 3) (t : Index j) := orbit_local_wave t hℓ (hz r) p
  have hH (r) : 0 ≤ H r ∧ H r ≤ orbitAnchorMass j (z r) := by
    refine ⟨Finset.sum_nonneg fun _ _ => ite_nonneg (Real.sqrt_nonneg _) le_rfl,
      Finset.sum_le_sum fun t _ => ?_⟩
    split <;> first | exact (hW r t).2 | exact le_rfl
  have hU (r) : 0 ≤ U r ∧ U r ≤ orbitThirdMass j (z r) := by
    refine ⟨Finset.sum_nonneg fun _ _ =>
      ite_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) le_rfl,
      Finset.sum_le_sum fun t _ => ?_⟩
    split
    · exact mul_le_mul_of_nonneg_left (hW r t).2 (Real.sqrt_nonneg _)
    · exact le_rfl
  unfold orbitPlaneTriple
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ => Complex.abs_re_le_norm _).trans
      ((h j W (fun r t => (hW r t).1)).trans (mul_le_mul_of_nonneg_left ?_ hC)))
  exact Finset.sum_le_sum fun σ _ =>
    mul_le_mul (mul_le_mul (hH _).2 (hH _).2 (hH _).1 (orbit_anchor_mass_nonneg _ _))
      (hU _).2 (hU _).1 (mul_nonneg (orbit_anchor_mass_nonneg _ _) (orbit_anchor_mass_nonneg _ _))

theorem orbit_plane_value_bound (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) {ℓ : ℝ}, 0 < ℓ → ∀ (p : Space3) {z : Amp}, Amplitude z →
      |∑ s : Fin 3 → Index j, orbitPlaneValue c s ℓ z p| ≤
        C * orbitAnchorMass j z ^ 2 * orbitThirdMass j z := by
  obtain ⟨C,hC,h⟩ := orbit_plane_triple_bound c
  refine ⟨C * Fintype.card (Equiv.Perm (Fin 3)),by positivity,?_⟩
  intro j ℓ hℓ p z hz
  refine (h j hℓ p (fun _ => z) (fun _ => hz)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end QG.Scalar.Dynamics.Einstein
