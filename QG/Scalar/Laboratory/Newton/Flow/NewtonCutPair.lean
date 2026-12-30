import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationTruncation

/-! The physical pairing and the free energy under a spectral cutoff. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private strongFree weakPair_symmetric
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakPair_self from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- Cutting the same band twice has the effect of a single cutoff. -/
theorem newtonCut_idem (N : ℕ) (z : E) : newtonCut N (newtonCut N z) = newtonCut N z := by
  obtain ⟨y, hy, hyz⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext hyz : trialStrongPoint hy = z),
    newtonCut_apply, newtonCut_apply]
  exact Subtype.ext (congrArg (coordinates 2) (energyCutoff_idem N y))

/-- The spectral cutoff can be moved between the slots of the physical pairing. -/
theorem newtonCut_pair (N : ℕ) (z w : E) :
    trialWeakPhasePair (newtonCut N z) w = trialWeakPhasePair z (newtonCut N w) := by
  obtain ⟨y, hy, hyz⟩ := freeSpace_realize z.property
  obtain ⟨u, hu, huw⟩ := freeSpace_realize w.property
  rw [← (Subtype.ext hyz : trialStrongPoint hy = z), ← (Subtype.ext huw : trialStrongPoint hu = w),
    newtonCut_apply, newtonCut_apply, trialWeakPhasePair_physical, trialWeakPhasePair_physical]
  apply congrArg (fun p : ℂ => 2 * p.re)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => by
    by_cases hk : k ∈ Metric.ball (0 : Space3) (N : ℝ) <;> simp [energyCutoff, hk]

private theorem strongFree_eq_half_pair (z : E) :
    strongFree z = (2 : ℝ)⁻¹ * trialWeakPhasePair z z := by
  rw [strongFree_weakNorm, weakPair_self]
  ring

/-- States with equal free energy and equal cutoff parts still have equal
free energy after adding the same vector in the cutoff range. -/
theorem newton_strongFree_add_cut_eq (N : ℕ) {z w : E} (v : E)
    (hMass : strongFree z = strongFree w) (hCut : newtonCut N z = newtonCut N w) :
    strongFree (z + newtonCut N v) = strongFree (w + newtonCut N v) := by
  have hSelf : trialWeakPhasePair z z = trialWeakPhasePair w w := by
    rw [strongFree_eq_half_pair, strongFree_eq_half_pair] at hMass
    linarith only [hMass]
  have hCross : trialWeakPhasePair z (newtonCut N v) =
      trialWeakPhasePair w (newtonCut N v) := by
    rw [← newtonCut_pair, hCut, newtonCut_pair]
  rw [strongFree_eq_half_pair, strongFree_eq_half_pair]
  simp only [map_add, add_apply, hSelf, hCross,
    weakPair_symmetric (newtonCut N v) z, weakPair_symmetric (newtonCut N v) w]

end QG.Scalar.Laboratory
