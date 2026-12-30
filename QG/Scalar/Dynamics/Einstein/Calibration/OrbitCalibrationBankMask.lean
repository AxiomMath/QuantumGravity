import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationAnnuli
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBank

/-! The sum of the assigned annular masks in unit and physical coordinates. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open Canonical.RadialDelay (Windows)
open Scattering (step)
open Scattering.ParticleCalibration
open private dyadicRho_le_one from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationAnnuli

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The sum over ordered assignments at one unit stage. -/
def orbitUnitMask (j : ℕ) (k : Shell 3) : ℝ :=
  ∑ s : Fin 3 → Index j, (assignedMask s).value k

/-- The mask for one colour of the finite physical bank. -/
def orbitBankMask (W : Windows) (first i : ℕ) (l : ℝ) (k : Shell 3) : ℝ :=
  ∑ d ∈ orbitCalibrationBank W first i l,
    orbitUnitMask (W.stage (2^d)) ((l/(2:ℝ)^d)⁻¹ • k)

private theorem orbit_assignment_mask_formula {j : ℕ} (s : Fin 3 → Index j) (k : Shell 3) :
    (assignedMask s).value k = {q : Shell 3 | ∀ i, q i ∈ annulus (s i)}.indicator
      (fun q => (dyadicCut 0).rho (Real.sqrt (∑ i, ‖q i‖^2)) *
        ∏ i, step ((j:ℝ)^100 * ‖q i‖)) k := rfl

theorem orbit_unit_mask_formula (j : ℕ) (k : Shell 3) :
    orbitUnitMask j k = if ∀ i, k i ∈ unitBand j then
      (dyadicCut 0).rho (Real.sqrt (∑ i, ‖k i‖^2)) * ∏ i, step ((j:ℝ)^100 * ‖k i‖)
      else 0 := by
  unfold orbitUnitMask
  by_cases hk : ∀ i, k i ∈ unitBand j
  · have hAnn (i : Fin 3) : ∃ t : Index j, k i ∈ annulus t := by
      simpa only [unitBand_eq_iUnion_annulus, mem_iUnion] using hk i
    choose s hs using hAnn
    rw [ite_eq_left hk, Finset.sum_eq_single s]
    · rw [orbit_assignment_mask_formula, indicator_of_mem
        (show k ∈ {q : Shell 3 | ∀ i, q i ∈ annulus (s i)} from hs)]
    · intro t _ hts
      rw [orbit_assignment_mask_formula]
      refine indicator_of_notMem (show k ∉ {q : Shell 3 | ∀ i, q i ∈ annulus (t i)} from ?_) _
      intro ht
      apply hts
      funext i
      by_contra hne
      exact (Set.disjoint_left.mp (annulus_pairwise_disjoint j hne)) (ht i) (hs i)
    · simp
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [orbit_assignment_mask_formula]
    exact indicator_of_notMem (show k ∉ {q : Shell 3 | ∀ i, q i ∈ annulus (s i)} from
      fun hs => hk fun i => annulus_subset_unitBand (s i) (hs i)) _

theorem orbit_unit_mask_measurable (j : ℕ) : Measurable (orbitUnitMask j) :=
  Finset.measurable_sum _ fun s _ => (assignedMask s).measurable

theorem orbit_bank_mask_measurable (W : Windows) (first i : ℕ) (l : ℝ) :
    Measurable (orbitBankMask W first i l) :=
  Finset.measurable_sum _ fun d _ =>
    (orbit_unit_mask_measurable (W.stage (2^d))).comp (measurable_const_smul _)

theorem orbit_unit_mask_perm (j : ℕ) (k : Shell 3) (σ : Equiv.Perm (Fin 3)) :
    orbitUnitMask j (k ∘ σ) = orbitUnitMask j k := by
  rw [orbit_unit_mask_formula, orbit_unit_mask_formula]
  simp only [Function.comp_apply, σ.surjective.forall (p := fun i => k i ∈ unitBand j),
    Equiv.sum_comp σ (fun i => ‖k i‖^2), Equiv.prod_comp σ (fun i => step ((j:ℝ)^100 * ‖k i‖))]

theorem orbit_bank_mask_perm (W : Windows) (first i : ℕ) (l : ℝ) (k : Shell 3)
    (σ : Equiv.Perm (Fin 3)) : orbitBankMask W first i l (k ∘ σ) = orbitBankMask W first i l k := by
  unfold orbitBankMask
  exact Finset.sum_congr rfl fun d _ =>
    orbit_unit_mask_perm (W.stage (2^d)) ((l/(2:ℝ)^d)⁻¹ • k) σ

theorem orbit_unit_mask_le_rho (j : ℕ) (k : Shell 3) :
    0 ≤ orbitUnitMask j k ∧ orbitUnitMask j k ≤ (dyadicCut 0).rho (Real.sqrt (∑ i, ‖k i‖^2)) := by
  have hRho := (dyadicCut 0).positive (Real.sqrt (∑ i, ‖k i‖^2))
  rw [orbit_unit_mask_formula]
  split_ifs
  · exact ⟨mul_nonneg hRho (Finset.prod_nonneg fun i _ => Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right hRho (Finset.prod_le_one₀
        (fun i _ => Real.smoothTransition.nonneg _) (fun i _ => Real.smoothTransition.le_one _))⟩
  · exact ⟨le_rfl, hRho⟩

theorem orbit_unit_mask_bounds (j : ℕ) (k : Shell 3) : orbitUnitMask j k ∈ Icc 0 1 :=
  ⟨(orbit_unit_mask_le_rho j k).1, (orbit_unit_mask_le_rho j k).2.trans (dyadicRho_le_one _)⟩

theorem orbit_bank_mask_nonneg (W : Windows) (first i : ℕ) (l : ℝ) (k : Shell 3) :
    0 ≤ orbitBankMask W first i l k :=
  Finset.sum_nonneg fun d _ =>
    (orbit_unit_mask_le_rho (W.stage (2^d)) ((l/(2:ℝ)^d)⁻¹ • k)).1

end QG.Scalar.Dynamics.Einstein
