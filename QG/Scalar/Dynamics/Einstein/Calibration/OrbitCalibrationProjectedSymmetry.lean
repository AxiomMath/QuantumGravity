import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedIntegral
import QG.Boson.WhiteSymbol.Symmetry

/-! Permutation symmetry of the projected plane integral. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Boson.WhiteSymbol Fields Scattering Scattering.ParticleCalibration
open private shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem projected_mask_permute (j : ℕ) (k : Shell 3) (σ : Equiv.Perm (Fin 3)) :
    (∑ s : Fin 3 → Index j, (assignedMask s).value (k ∘ σ)) =
      ∑ s : Fin 3 → Index j, (assignedMask s).value k := by
  let e : (Fin 3 → Index j) ≃ (Fin 3 → Index j) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  calc
    _ = ∑ s : Fin 3 → Index j, (assignedMask (s ∘ σ)).value (k ∘ σ) :=
      (e.sum_comp (fun s => (assignedMask s).value (k ∘ σ))).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [assignedMask, Set.indicator, mem_ofPred_eq, Function.comp_apply,
        σ.surjective.forall (p := fun i => k i ∈ annulus (s i)),
        Equiv.sum_comp σ (fun i => ‖k i‖^2),
        Equiv.prod_comp σ (fun i => step ((j : ℝ)^100 * ‖k i‖))]

private theorem projected_plane_cubic_permute (c : Constants) (k : Shell 3) (a : Spins 3)
    (σ : Equiv.Perm (Fin 3)) : trialEinsteinPlaneCubic c (k ∘ σ) (a ∘ σ) =
      trialEinsteinPlaneCubic c k a := by
  have hSum := Equiv.sum_comp σ k
  simp only [Fin.sum_univ_three] at hSum
  have hs : k ∘ σ ∈ shearShell ↔ k ∈ shearShell := by
    change (k (σ 0) + k (σ 1) + k (σ 2) = 0 ∧ (∀ i, k (σ i) ≠ 0)) ↔
      (k 0 + k 1 + k 2 = 0 ∧ (∀ i, k i ≠ 0))
    rw [hSum, σ.surjective.forall (p := fun i => k i ≠ 0)]
  by_cases hk : k ∈ shearShell
  · simp only [trialEinsteinPlaneCubic, indicator_of_mem hk, indicator_of_mem (hs.mpr hk),
      trialEinsteinCubicCoefficient, average_invariant]
  · simp only [trialEinsteinPlaneCubic, indicator_of_notMem hk, indicator_of_notMem (hs.not.mpr hk)]

/-- Permuting the physical inputs leaves the fixed-stage projected cubic invariant. -/
theorem orbit_projected_symm (c : Constants) (j : ℕ) (z : Fin 3 → ↥screenSpace)
    (σ : Equiv.Perm (Fin 3)) : orbitProjected c j (z ∘ σ) = orbitProjected c j z := by
  let F (t : Fin 3) := frameRep (shift (frameRep (z t)))
  let K (k : Shell 3) (a : Spins 3) :=
    ((∑ s : Fin 3 → Index j, (assignedMask s).value k : ℝ) : ℂ) * trialEinsteinPlaneCubic c k a
  have hF (t : Fin 3) : Amplitude (F t) := (frameRep_real (shift (frameRep (z t)))).1
  have hInv : rotate K σ.symm = K := by
    funext k a
    simp only [rotate, K, projected_mask_permute, projected_plane_cubic_permute]
  have hSpin := integral_spinSum_rotate K F
    (fun a => orbit_projected_spinTriple_integrable c j a (hF 0) (hF 1) (hF 2)) σ.symm
  rw [hInv, Equiv.symm_symm] at hSpin
  rw [orbit_projected_integral, orbit_projected_integral]
  exact congrArg (fun w : ℂ => (1 / (2 * Real.sqrt 2)) * w.re) hSpin

end QG.Scalar.Dynamics.Einstein
