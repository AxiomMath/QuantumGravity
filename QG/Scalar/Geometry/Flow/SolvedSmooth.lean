import QG.Scalar.Geometry.Flow.ScaleSmooth
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smoothness in time for the full Hamiltonian trajectories. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- Every solved trajectory has a smooth time coordinate at each finite
weighted energy order on the interior of its signed time interval. -/
theorem solves_smooth {s T : ℝ} {y : Amp} {f : ℝ → Amp} (hs : s ≤ G.radius)
    (hf : solves s G.grad y f T) (m : ℕ) :
    ContDiffOn ℝ ∞ (coordinates m ∘ f) (Set.Ioo (-T) T) := by
  let U := Set.Ioo (-T) T
  have hU : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn
  have hsol (t : ℝ) (ht : t ∈ U) : inBall G.radius (f t) ∧ SmoothEnergy (f t) := by
    obtain ⟨hb, hS, _⟩ := hf.2 t (Ioo_subset_Icc_self ht)
    exact ⟨⟨hb.1, hb.2.trans_le hs⟩, hS⟩
  have hder (q : ℕ) (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (coordinates q ∘ f) (coordinates q (vectorField (G.grad (f t)))) t :=
    solves_coordinates_hasDerivAt hf q t (Ioo_subset_Icc_self ht)
  have hd (q : ℕ) : DifferentiableOn ℝ (coordinates q ∘ f) U :=
    fun t ht => (hder q t ht).differentiableAt.differentiableWithinAt
  have hsmooth (n : ℕ) : ∀ q : ℕ, ContDiffOn ℝ n (coordinates q ∘ f) U := by
    induction n with
    | zero => exact fun q => contDiffOn_zero.mpr (hd q).continuousOn
    | succ n ih =>
      intro q
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hU]
      refine ⟨hd q, by simp, ?_⟩
      have hvel := scaleHamiltonian.contDiff.comp_contDiffOn (G.contDiffOn_grad hsol ih (q + 1))
      apply hvel.congr
      intro t ht
      rw [(hder q t ht).hasDerivWithinAt.derivWithin (hU t ht)]
      exact coordinates_vectorField (G.grad_smoothEnergy (hsol t ht).1 (hsol t ht).2 (q + 1))
  exact contDiffOn_infty.mpr (fun n => hsmooth n m)

end PhaseGradient

end QG.Scalar.Geometry.Dirichlet
