import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankPartition
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskRiesz

/-! The physical bank contraction is the sum of its dyadic contractions. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open Canonical.RadialDelay (Windows)
open private shearScale from QG.Scalar.Laboratory.Newton.Shear.NewtonShearRiesz
open private orbitMaskedSymbol orbit_mask_spin_bound from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskRiesz

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The unit-stage mask applied to the inverse-dilated momenta. -/
def OrbitMask.unit (j : ℕ) {B : ℝ} (_hB : 0 < B) : OrbitMask where
  value k := orbitUnitMask j (B⁻¹ • k)
  measurable := (orbit_unit_mask_measurable j).comp (measurable_const_smul B⁻¹)
  bounds k := orbit_unit_mask_bounds j (B⁻¹ • k)

/-- The sum of the physical dyadic masks for one colour. -/
def OrbitMask.bank (W : Windows) (first i : ℕ) {l : ℝ} (hl : 0 < l) : OrbitMask where
  value := orbitBankMask W first i l
  measurable := orbit_bank_mask_measurable W first i l
  bounds := orbit_bank_mask_bounds W first i hl

private theorem orbit_mask_riesz_finset_sum (c : Constants) {ι : Type*} (S : Finset ι)
    (M : OrbitMask) (D : ι → OrbitMask) (hValue : ∀ k, M.value k = ∑ d ∈ S, (D d).value k)
    (u v : realFrameSpace) : orbitMaskRiesz c M u v = ∑ d ∈ S, orbitMaskRiesz c (D d) u v := by
  apply ext_inner_right ℝ
  intro w
  let I (C : OrbitMask) (a : Spins 3) := spinTriple (a 0) (a 1) (a 2)
    (fun k => orbitMaskedSymbol c C k a) (frameRep u) (frameRep v) (frameRep w)
  have hSpin (a : Spins 3) (p : Space3 × Space3) : I M a p = ∑ d ∈ S, I (D d) a p := by
    simp only [I, spinTriple, orbitMaskedSymbol, hValue, Complex.ofReal_sum, Finset.sum_mul]
  have hIntegral (a : Spins 3) : (∫ p, I M a p) = ∑ d ∈ S, ∫ p, I (D d) a p := by
    calc
      _ = ∫ p, ∑ d ∈ S, I (D d) a p := integral_congr_ae (ae_of_all _ (hSpin a))
      _ = _ := integral_finsetSum _ fun d _ => (orbit_mask_spin_bound c (D d) a
        (frameRep_real u).1 (frameRep_real v).1 (frameRep_real w).1).1
  rw [sum_inner]
  simp_rw [orbit_mask_riesz_inner]
  change shearScale * (∑ a, ∫ p, I M a p).re =
    ∑ d ∈ S, shearScale * (∑ a, ∫ p, I (D d) a p).re
  simp_rw [hIntegral]
  rw [Finset.sum_comm]
  simp only [Complex.re_sum, Finset.mul_sum]

theorem orbit_mask_riesz_bank_sum (c : Constants) (W : Windows) (first i : ℕ) {l : ℝ} (hl : 0 < l)
    (u v : realFrameSpace) : orbitMaskRiesz c (OrbitMask.bank W first i hl) u v =
      ∑ d ∈ orbitCalibrationBank W first i l,
        orbitMaskRiesz c (OrbitMask.unit (W.stage (2^d)) (div_pos hl (by positivity : 0 < (2:ℝ)^d))) u v :=
  orbit_mask_riesz_finset_sum c (orbitCalibrationBank W first i l) (OrbitMask.bank W first i hl)
    (fun d => OrbitMask.unit (W.stage (2^d)) (div_pos hl (by positivity : 0 < (2:ℝ)^d))) (fun _ => rfl) u v

end QG.Scalar.Dynamics.Einstein
