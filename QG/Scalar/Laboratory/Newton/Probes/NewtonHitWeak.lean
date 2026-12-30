import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLetter
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitIntegral

/-! Recover the commutator from a weakly integrated contact on the
square enlarged by one count. No integrability of the original
operator norm is needed. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem hit_letter_inner {f : Amp} (hf : Amplitude f) (n : ℕ)
    (A : Op completedHilbert) (x y : completedHilbert.E) :
    let Q := newtonHitQ n
    let L := newtonHitLower (n+1) hf
    ⟪x,newtonHitLetter n hf A y⟫_ℂ =
      ⟪L.adjoint (Q x),A (Q y)⟫_ℂ - ⟪Q x,A (L (Q y))⟫_ℂ := by
  intro Q L
  have adj : Q.adjoint = Q := newtonHitQ_adj n
  change ⟪x,Q (L (A (Q y)) - A (L (Q y)))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left Q,adj,inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left]

private theorem hit_square_inner (r : ℕ) (A : Op completedHilbert)
    (x y : completedHilbert.E) :
    ⟪x,(newtonHitQ r * A * newtonHitQ r) y⟫_ℂ =
      ⟪newtonHitQ r x, A (newtonHitQ r y)⟫_ℂ := by
  change ⟪x,newtonHitQ r (A (newtonHitQ r y))⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, newtonHitQ_adj]

/-- It suffices to pay the L² translation tails of the contracted
operator. The uncontracted scalar pairings live on the larger cut. -/
theorem newton_hit_weak_contact (n : ℕ) {f : Amp} (hf : Amplitude f)
    (M : Submodule ℂ (Op completedHilbert)) (hM : IsClosed (M : Set (Op completedHilbert)))
    (A : Op completedHilbert) (T : Space3 → Op completedHilbert)
    (hT : ∀ x y : completedHilbert.E,
      let P := newtonHitQ (n+1)
      Integrable (fun b => ⟪P x,T b (P y)⟫_ℂ) ∧
      ⟪P x,A (P y)⟫_ℂ = ∫ b, ⟪P x,T b (P y)⟫_ℂ)
    (hF : Continuous (fun b => newtonHitLetter n hf (T b)))
    (hFM : ∀ b, newtonHitLetter n hf (T b) ∈ M)
    {g : Space3 → ℝ} (hg : MemLp g 2 volume)
    {C : ℝ} (hC : 0 ≤ C) (u : Space3 → completedHilbert.E → completedHilbert.E)
    (hu : ∀ v, MemLp (fun b => u b v) 2 volume ∧ ∫ b, ‖u b v‖^2 ≤ C*‖v‖^2)
    (h : ∀ b v, ‖newtonHitLetter n hf (T b) v‖ ≤ ‖g b‖ * ‖u b v‖) :
    newtonHitLetter n hf A ∈ M := by
  obtain ⟨B,hB,hI⟩ := newton_hit_integral M hM _ hF hFM hg hC u hu h
  let P := newtonHitQ (n+1)
  let Q := newtonHitQ n
  let L := newtonHitLower (n+1) hf
  suffices newtonHitLetter n hf A = B from this.symm ▸ hB
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [(hI y).2,← integral_inner (hI y).1]
  have he (Z : Op completedHilbert) :
      ⟪x,newtonHitLetter n hf Z y⟫_ℂ =
        ⟪P (L.adjoint (Q x)),Z (P (Q y))⟫_ℂ - ⟪P (Q x),Z (P (L (Q y)))⟫_ℂ := by
    rw [← newtonHitLetter_square n hf Z,hit_letter_inner,hit_square_inner,hit_square_inner]
  obtain ⟨h₁,e₁⟩ := hT (L.adjoint (Q x)) (Q y)
  obtain ⟨h₂,e₂⟩ := hT (Q x) (L (Q y))
  simp only [he]
  rw [integral_sub h₁ h₂,e₁,e₂]

end QG.Scalar.Laboratory
