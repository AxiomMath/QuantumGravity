import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientSum
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

/-! Weak error in the physical gradient of a fixed finite sum. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- The total weak gradient error is bounded by five times the individual
error when the finite sum has at most five locally active terms. -/
theorem newton_gradient_error {I J : Finset ℕ} {f : ℕ → E → ℝ} {g : ℕ → E}
    {x : E} {ε : ℝ}
    (h : ∀ i ∈ I, HasFDerivAt (f i) (trialWeakPhasePair (newtonGradient (f i) x)) x)
    (hJI : J ⊆ I) (hJ : J.card ≤ 5)
    (hOff : ∀ i ∈ I, i ∉ J → f i =ᶠ[𝓝 x] fun _ => 0)
    (hε : 0 ≤ ε) (hError : ∀ i ∈ J, weakNorm (newtonGradient (f i) x - g i) ≤ ε) :
    weakNorm (newtonGradient (fun z => strongFree z + ∑ i ∈ I, f i z) x -
      (x + ∑ i ∈ J, g i)) ≤ 5 * ε := by
  obtain ⟨hSum, hGradient⟩ := newton_gradient_sum h
  have hTotal : HasFDerivAt (fun z => strongFree z + ∑ i ∈ I, f i z)
      (trialWeakPhasePair (x + newtonGradient (fun z => ∑ i ∈ I, f i z) x)) x := by
    rw [map_add]
    exact (strongFree_hasFDerivAt x).fun_add hSum
  have hSupport : (∑ i ∈ J, newtonGradient (f i) x) = ∑ i ∈ I, newtonGradient (f i) x := by
    refine Finset.sum_subset hJI fun i hi hNot => ?_
    have hZero : HasFDerivAt (f i) (trialWeakPhasePair (0 : E)) x := by
      rw [map_zero]
      exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (hOff i hi hNot)
    exact newton_gradient_eq hZero
  rw [newton_gradient_eq hTotal, hGradient, ← hSupport, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  unfold weakNorm
  rw [map_sum]
  calc
    _ ≤ ∑ i ∈ J, weakNorm (newtonGradient (f i) x - g i) := norm_sum_le _ _
    _ ≤ ∑ _ ∈ J, ε := Finset.sum_le_sum hError
    _ = (J.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) hε

end QG.Scalar.Laboratory
