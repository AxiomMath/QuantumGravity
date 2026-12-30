import QG.ScalarModel.WordArray
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Bounded

/-! The joint error in a bounded two-date Hilbert-space pairing. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel

/-- Weak convergence removes both mixed terms, leaving only the pairing
of the two remainders to be controlled jointly. -/
theorem field_remainder {H : Hilbert} (D : Op H) (u v : ℝ → H.E) (a b : H.E)
    (hu : ∀ w, Tendsto (fun t => ⟪w, u t - a⟫_ℂ) atBot (𝓝 0))
    (hv : ∀ w, Tendsto (fun t => ⟪w, v t - b⟫_ℂ) atTop (𝓝 0))
    (hpair : Tendsto (fun t : ℝ × ℝ => ⟪v t.2 - b, D (u t.1 - a)⟫_ℂ)
      (atBot ×ˢ atTop) (𝓝 0)) :
    Tendsto (fun t : ℝ × ℝ => ⟪v t.2, D (u t.1)⟫_ℂ - ⟪b, D a⟫_ℂ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  have hRight : Tendsto (fun t : ℝ × ℝ => ⟪b, D (u t.1 - a)⟫_ℂ)
      (atBot ×ˢ atTop) (𝓝 0) := by
    simp_rw [← D.adjoint_inner_left]
    exact (hu (D.adjoint b)).comp tendsto_fst
  have hLeft : Tendsto (fun t : ℝ × ℝ => ⟪v t.2 - b, D a⟫_ℂ)
      (atBot ×ˢ atTop) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ × ℝ => ⟪D a, v t.2 - b⟫_ℂ) (atBot ×ˢ atTop) (𝓝 0) :=
      (hv (D a)).comp tendsto_snd
    have hc := (Complex.continuous_conj.tendsto (0 : ℂ)).comp h
    change Tendsto (fun t : ℝ × ℝ => conj ⟪D a, v t.2 - b⟫_ℂ) _ (𝓝 (conj (0 : ℂ))) at hc
    simpa only [map_zero, inner_conj_symm] using hc
  have hSum : Tendsto (fun t : ℝ × ℝ =>
      ⟪v t.2 - b, D (u t.1 - a)⟫_ℂ + ⟪b, D (u t.1 - a)⟫_ℂ + ⟪v t.2 - b, D a⟫_ℂ)
      (atBot ×ˢ atTop) (𝓝 0) := by
    simpa only [add_zero] using (hpair.add hRight).add hLeft
  refine Tendsto.congr (fun t => ?_) hSum
  simp only [map_sub, inner_sub_left, inner_sub_right]
  abel

/-- The joint pairing vanishes if either bounded family tends strongly to zero
at its respective end. -/
theorem field_remainder_strong {H : Hilbert} (D : Op H) (u v : ℝ → H.E)
    (hu : ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C) (hv : ∃ C : ℝ, ∀ t, ‖v t‖ ≤ C)
    (hs : Tendsto u atBot (𝓝 0) ∨ Tendsto v atTop (𝓝 0)) :
    Tendsto (fun t : ℝ × ℝ => ⟪v t.2, D (u t.1)⟫_ℂ) (atBot ×ˢ atTop) (𝓝 0) := by
  rcases hs with hs | hs
  · obtain ⟨C, hC⟩ := hv
    have hBound : IsBoundedUnder (· ≤ ·) (atBot ×ˢ atTop)
        (norm ∘ fun t : ℝ × ℝ => v t.2) :=
      ⟨C, eventually_map.mpr (Eventually.of_forall fun t => hC t.2)⟩
    have hU : Tendsto (fun t : ℝ × ℝ => u t.1) (atBot ×ˢ atTop) (𝓝 0) :=
      hs.comp tendsto_fst
    have hD : Tendsto (fun t : ℝ × ℝ => D (u t.1)) (atBot ×ˢ atTop) (𝓝 0) := by
      have h := (D.continuous.tendsto (0 : H.E)).comp hU
      change Tendsto (fun t : ℝ × ℝ => D (u t.1)) _ (𝓝 (D 0)) at h
      rwa [map_zero] at h
    exact hD.op_zero_isBoundedUnder_le hBound (fun z w : H.E => ⟪w, z⟫_ℂ)
      (fun z w => (norm_inner_le_norm w z).trans_eq (mul_comm _ _))
  · obtain ⟨C, hC⟩ := hu
    have hBound : IsBoundedUnder (· ≤ ·) (atBot ×ˢ atTop)
        (norm ∘ fun t : ℝ × ℝ => D (u t.1)) :=
      ⟨‖D‖ * C, eventually_map.mpr (Eventually.of_forall fun t =>
        (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC t.1) (norm_nonneg _)))⟩
    have hV : Tendsto (fun t : ℝ × ℝ => v t.2) (atBot ×ˢ atTop) (𝓝 0) :=
      hs.comp tendsto_snd
    exact hV.op_zero_isBoundedUnder_le hBound (fun z w : H.E => ⟪z, w⟫_ℂ)
      fun z w => norm_inner_le_norm z w

end QG.Scalar.Scattering
