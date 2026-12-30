import QG.Scalar.Laboratory.Newton.Flow.NewtonCommutatorBound
import QG.Scalar.Laboratory.Newton.Flow.NewtonLinearizedWord

/-! The tame Hamiltonian remainder at every spatial order up to the energy order. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open _root_.QG.Scalar.Geometry (xNorm_nonneg)
open private weakHilbert weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The gradient remainder after its linearization costs one spatial
derivative measured in the physical unweighted norm. -/
theorem newton_tame_remainder {m : ℕ} (hm : 6 ≤ m) :
    ∃ D > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f →
      (∀ b z, f (newtonTranslate b z) = f z) →
      ∀ {y g l : Amp} (hy : SmoothEnergy y) {A B C : ℝ},
      NewtonKernelJets m (trialStrongPoint (hy 2)) f A B C →
      ∀ (hg : SmoothEnergy g) (hl : SmoothEnergy l),
      trialStrongPoint (hg 2) = newtonGradient f (trialStrongPoint (hy 2)) →
      ∀ {n : ℕ}, n ≤ m → ∀ a : Fin n → Axis,
      trialStrongPoint (hl 2) = fderiv ℝ (newtonGradient f) (trialStrongPoint (hy 2))
        (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1) →
      normAmp (vectorField (spatialWord a g - l)) ≤
        D * C * (max 1 (xNorm (m - 1) y)) ^ (m + 1) * xNorm (m - 1) y * xNorm m y := by
  let P (i : ℕ) := (Fintype.card (OrderedFinpartition (i + 1)) : ℝ)
  let D := (∑ i ∈ Finset.range (m + 1), P i) + 1
  have hP (i : ℕ) : 0 ≤ P i := Nat.cast_nonneg _
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => hP i)) zero_lt_one
  refine ⟨3 * D, mul_pos (by norm_num) hD, ?_⟩
  intro f hf hInvariant y g l hy A B C h hg hl hgRep n hn a hlRep
  let x := trialStrongPoint (hy 2)
  let R := C * (max 1 (xNorm (m - 1) y)) ^ (m + 1) * xNorm (m - 1) y * xNorm m y
  let hDiff : SmoothEnergy (spatialWord a g - l) := fun k =>
    x_sub (spatialWord_bound k a (hg (k + n))).1 (hl k)
  let U (j : Axis) :=
    iteratedFDeriv ℝ (n + 1) (fun b => newtonTranslate b (newtonGradient f x)) 0
        (axis ∘ Fin.cons j a) -
      fderiv ℝ (newtonGradient f) x
        (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (Fin.cons j a)).1)
  let V (j : Axis) := iteratedFDeriv ℝ 2 (newtonGradient f) x
    ![trialStrongPoint (spatialAxis_smooth 2 j hy).1,
      trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1]
  have hR : 0 ≤ R := by
    have := h.nonneg
    have := xNorm_nonneg (m - 1) y
    have := xNorm_nonneg m y
    dsimp only [R]
    positivity
  have hAxis (j : Axis) :
      xNorm 0 (spatialAxis j (spatialWord a g - l)) ≤ (P n + 1) * R := by
    have hEq : trialStrongPoint (spatialAxis_smooth 2 j hDiff).1 = U j - V j :=
      newton_word_remainder_axis hf h.gradient.smooth hInvariant hy hg hl hgRep a hlRep j
    rw [xNorm_zero_eq_normAmp, ← weakNorm_physical (spatialAxis_smooth 2 j hDiff).1, hEq]
    calc
      _ ≤ weakNorm (U j) + weakNorm (V j) := by
        change ‖weakHilbert (U j - V j)‖ ≤ _
        rw [map_sub]
        exact norm_sub_le _ _
      _ ≤ P n * R + R := add_le_add
        (newton_word_remainder_bound hy hf h hInvariant hm (Nat.succ_pos n)
          (Nat.succ_le_succ hn) (Fin.cons j a))
        (newton_hessian_shift_bound hy hf h hm hn a j)
      _ = _ := by ring
  have hPart : P n + 1 ≤ D :=
    add_le_add_left (Finset.single_le_sum (fun i _ => hP i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) 1
  have hVector := (vectorField_bound_of_spatial 0 (fun j => (spatialAxis_smooth 0 j hDiff).1)).2
  rw [← xNorm_zero_eq_normAmp]
  refine hVector.trans ?_
  calc
    _ ≤ ∑ _j : Axis, D * R := Finset.sum_le_sum fun j _ =>
      (hAxis j).trans (mul_le_mul_of_nonneg_right hPart hR)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by rfl]
      push_cast
      dsimp only [R]
      ring

end QG.Scalar.Laboratory
