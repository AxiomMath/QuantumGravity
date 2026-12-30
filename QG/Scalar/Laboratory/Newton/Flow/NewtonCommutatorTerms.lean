import QG.Scalar.Laboratory.Newton.Flow.NewtonWeakJet
import QG.Scalar.Geometry.Flow.CommutatorTerms

/-! Bounds on the individual gradient jets in the physical spatial commutator. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow QG.Scalar.Geometry Geometry.Dirichlet
open private weakNorm weakNorm_nonneg weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

private theorem pow_le_tame {L : ℝ} (hL : 0 ≤ L) {k m : ℕ} (hk : 2 ≤ k) (hm : k ≤ m + 1) :
    L ^ (k - 1) ≤ (max 1 L) ^ (m + 1) * L := by
  have hp : L ^ (k - 2) ≤ (max 1 L) ^ (m + 1) :=
    (pow_le_pow_left₀ hL (le_max_right 1 L) _).trans
      (pow_le_pow_right₀ (le_max_left 1 L) (by omega))
  calc
    _ = L ^ (k - 2) * L := by rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp hL

/-- For a nonlinear partition, the largest block is measured in the weak
norm and all other blocks are controlled at order `m - 1`. -/
theorem newton_nonlinear_term_bound {m n : ℕ} {y : Amp} (hy : SmoothEnergy y)
    {f : E → ℝ} {A B C : ℝ} (hf : NewtonKernelPair f)
    (h : NewtonKernelJets m (trialStrongPoint (hy 2)) f A B C)
    (hm : 6 ≤ m) (hn : 0 < n) (hnm : n ≤ m + 1) (a : Fin n → Axis)
    (p : OrderedFinpartition n) (hp : p ≠ singleBlock hn) :
    weakNorm (iteratedFDeriv ℝ p.length (newtonGradient f) (trialStrongPoint (hy 2))
      (fun i => trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).1)) ≤
      C * (max 1 (xNorm (m - 1) y)) ^ (m + 1) * xNorm (m - 1) y * xNorm m y := by
  let v (i : Fin p.length) : E :=
    trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).1
  obtain ⟨hlen, j, hj, hother⟩ := nonlinear_block_orders hn p hp
  have hv (i : Fin p.length) (hij : i ≠ j) : ‖v i‖ ≤ xNorm (m - 1) y := by
    change ‖coordinates 2 (spatialWord (a ∘ p.emb i) y)‖ ≤ _
    have hi := hother i hij
    exact spatialWord_coordinates_le hy (by omega) (a ∘ p.emb i)
  have hw : weakNorm (v j) ≤ xNorm m y := by
    dsimp only [v]
    rw [weakNorm_physical]
    exact spatialWord_norm_le hy (by omega) (a ∘ p.emb j)
  have hL := xNorm_nonneg (m - 1) y
  have hk := p.length_le.trans hnm
  refine (newton_weak_jet hf h (by omega) hk v j hL hv).trans ?_
  apply mul_le_mul _ hw (weakNorm_nonneg _) (by have := h.nonneg; positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_tame hL hlen hk) h.nonneg

/-- The second gradient derivative with one axis and one word is bounded
with the axis in the strong slot and the word in the weak slot. -/
theorem newton_hessian_shift_bound {m n : ℕ} {y : Amp} (hy : SmoothEnergy y)
    {f : E → ℝ} {A B C : ℝ} (hf : NewtonKernelPair f)
    (h : NewtonKernelJets m (trialStrongPoint (hy 2)) f A B C)
    (hm : 6 ≤ m) (hn : n ≤ m) (a : Fin n → Axis) (j : Axis) :
    weakNorm (iteratedFDeriv ℝ 2 (newtonGradient f) (trialStrongPoint (hy 2))
      ![trialStrongPoint (spatialAxis_bound 2 j (hy 3)).1,
        trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1]) ≤
      C * (max 1 (xNorm (m - 1) y)) ^ (m + 1) * xNorm (m - 1) y * xNorm m y := by
  let v : Fin 2 → E :=
    ![trialStrongPoint (spatialAxis_bound 2 j (hy 3)).1,
      trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1]
  have hv (i : Fin 2) (hi : i ≠ 1) : ‖v i‖ ≤ xNorm (m - 1) y := by
    have he : i = 0 := by omega
    rw [he]
    change ‖coordinates 2 (spatialAxis j y)‖ ≤ _
    obtain ⟨hx, hb⟩ := spatialAxis_bound 2 j (hy 3)
    exact (coordinates_norm_le_xNorm hx).trans (hb.trans (lower_X (by omega) (hy _)).2)
  have hw : weakNorm (v 1) ≤ xNorm m y := by
    change weakNorm (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1) ≤ _
    rw [weakNorm_physical]
    exact spatialWord_norm_le hy hn a
  have hL := xNorm_nonneg (m - 1) y
  refine (newton_weak_jet hf h (by omega) (by omega) v 1 hL hv).trans ?_
  apply mul_le_mul _ hw (weakNorm_nonneg _) (by have := h.nonneg; positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_tame (k := 2) (m := m) hL le_rfl (by omega)) h.nonneg

end QG.Scalar.Laboratory
