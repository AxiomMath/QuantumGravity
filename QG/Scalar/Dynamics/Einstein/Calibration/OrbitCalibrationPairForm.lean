import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuterForm
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInnerForm
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairCost
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneCost

/-! The four pair legs form a real multilinear density on the
screen Hilbert space. Keep together the two norms on each annulus
so an output weight can be moved to its partner. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

def orbitPairs (j : ℕ) (hℓ : 0 < ℓ) (p : Space3) : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ := by
  let O := ∑ t : Index j, orbitOuterForm t p
  let I := ∑ t : Index j, orbitInnerForm t hℓ p
  refine MultilinearMap.mk' (fun z => O (z 0) (z 1) * I (z 2) (z 3)) ?_ ?_
  · intro z t x y
    fin_cases t <;> norm_num [Function.update,add_mul,mul_add]
  · intro z t a x
    fin_cases t <;> norm_num [Function.update] <;> ring

theorem orbit_pairs_apply (j : ℕ) (hℓ : 0 < ℓ) (p : Space3) (z : Fin 4 → E) :
    orbitPairs j hℓ p z =
      (∑ t : Index j, orbitOuterPair t (frameRep (z 0)) (frameRep (z 1)) p) *
      (∑ t : Index j, orbitInnerPair t ℓ (frameRep (z 2)) (frameRep (z 3)) p) := by
  change (∑ t : Index j, orbitOuterForm t p) (z 0) (z 1) *
    (∑ t : Index j, orbitInnerForm t hℓ p) (z 2) (z 3) = _
  simp only [LinearMap.sum_apply,orbit_outer_form_apply,orbitInnerForm_apply]

def orbitPairWeight (j : ℕ) (x y : E) : ℝ :=
  orbitPairCost j (frameRep x) (frameRep y)

theorem orbit_pair_weight_nonneg (j : ℕ) (x y : E) : 0 ≤ orbitPairWeight j x y :=
  orbit_pair_cost_nonneg _ _ _

theorem orbit_pair_weight_le (j : ℕ) (x y : E) :
    orbitPairWeight j x y ≤ orbitTaperNorm j 0 x * orbitTaperNorm j 0 y :=
  orbit_pair_cost_bound j (screen_valid x) (screen_valid y)

theorem orbit_pairs_bound (j : ℕ) (hℓ : 0 < ℓ) (z : Fin 4 → E) :
    Integrable (fun p => orbitPairs j hℓ p z) ∧
    (∫ p, |orbitPairs j hℓ p z|) ≤
      2 * orbitPairWeight j (z 0) (z 1) * orbitPairWeight j (z 2) (z 3) := by
  let O (p : Space3) := ∑ t : Index j, orbitOuterPair t (frameRep (z 0)) (frameRep (z 1)) p
  let I (p : Space3) := ∑ t : Index j, orbitInnerPair t ℓ (frameRep (z 2)) (frameRep (z 3)) p
  have hI : AEStronglyMeasurable I volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun t _ =>
      orbit_inner_pair_measurable t ℓ (screen_valid (z 2)) (screen_valid (z 3))
  obtain ⟨hO,hM⟩ := orbit_outer_pair_sum_bound (j := j) (screen_valid (z 0)) (screen_valid (z 1))
  let K := 2 * orbitPairWeight j (z 2) (z 3)
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (orbit_pair_weight_nonneg _ _ _)
  have hB (p : Space3) : |I p| ≤ K := by
    simp only [K,orbitPairWeight,orbitPairCost,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [← mul_assoc]
    exact orbit_inner_pair_bound _ hℓ (screen_valid (z 2)) (screen_valid (z 3)) p
  have h (p : Space3) : |O p * I p| ≤ |O p| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB p) (abs_nonneg _)
  have hP : Integrable (fun p => O p * I p) :=
    (hO.abs.mul_const K).mono' (hO.aestronglyMeasurable.mul hI)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact h p)
  simp_rw [orbit_pairs_apply]
  refine ⟨hP,(integral_mono hP.abs (hO.abs.mul_const K) h).trans ?_⟩
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hM hK).trans_eq (by dsimp only [K,orbitPairWeight,orbitPairCost]; ring)

end QG.Scalar.Dynamics.Einstein
