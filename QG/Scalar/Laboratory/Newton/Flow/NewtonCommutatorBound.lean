import QG.Scalar.Laboratory.Newton.Flow.NewtonCommutatorTerms
import QG.Scalar.Laboratory.Newton.Flow.NewtonSpatialRemainder

/-! The physical spatial commutator after the single-block term is removed. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering QG.Scalar.Geometry Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The derivative of the translated gradient minus its linearization on
the full spatial word satisfies the tame bound in the physical weak norm. -/
theorem newton_word_remainder_bound {m n : ℕ} {y : Amp} (hy : SmoothEnergy y)
    {f : E → ℝ} {A B C : ℝ} (hf : NewtonKernelPair f)
    (h : NewtonKernelJets m (trialStrongPoint (hy 2)) f A B C)
    (hInvariant : ∀ b z, f (newtonTranslate b z) = f z)
    (hm : 6 ≤ m) (hn : 0 < n) (hnm : n ≤ m + 1) (a : Fin n → Axis) :
    let x := trialStrongPoint (hy 2)
    weakNorm (iteratedFDeriv ℝ n (fun b => newtonTranslate b (newtonGradient f x)) 0 (axis ∘ a) -
      fderiv ℝ (newtonGradient f) x (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1)) ≤
      (Fintype.card (OrderedFinpartition n) : ℝ) *
        (C * (max 1 (xNorm (m - 1) y)) ^ (m + 1) * xNorm (m - 1) y * xNorm m y) := by
  let s := Finset.univ.erase (singleBlock hn)
  let term (p : OrderedFinpartition n) : E :=
    iteratedFDeriv ℝ p.length (newtonGradient f) (trialStrongPoint (hy 2))
      (fun i => trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).1)
  let V := C * (max 1 (xNorm (m - 1) y)) ^ (m + 1) * xNorm (m - 1) y * xNorm m y
  have hV : 0 ≤ V := by
    have := h.nonneg
    have := xNorm_nonneg (m - 1) y
    have := xNorm_nonneg m y
    dsimp only [V]
    positivity
  dsimp only
  rw [newton_gradient_spatial_remainder hf h.gradient.smooth hInvariant hy hn a]
  change ‖weakHilbert (∑ p ∈ s, term p)‖ ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ p ∈ s, weakNorm (term p) := norm_sum_le _ _
    _ ≤ ∑ _p ∈ s, V := Finset.sum_le_sum fun p hp =>
      newton_nonlinear_term_bound hy hf h hm hn hnm a p (Finset.mem_erase.mp hp).1
    _ = (s.card : ℝ) * V := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hV

end QG.Scalar.Laboratory
