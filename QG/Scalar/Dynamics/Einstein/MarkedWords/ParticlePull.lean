import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Pullback of converging transported particle directions. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry (TangentBound tangentComp tangentInv)
open QG.Scalar.Geometry.DifferenceProof (mapValid mapSub normCongr)

set_option autoImplicit false

/-- A uniform inverse bound on the first tangent transfers convergence
of the exit directions to convergence of the pulled-back direction. -/
theorem particle_pull_limit {R U : ℕ → Tangent} {a b : ℕ → Amp} {K : ℝ}
    (ha : ∀ n, Amplitude (a n)) (hb : ∀ n, Amplitude (b n))
    (hR : ∀ᶠ n in atTop, TangentBound K (R n))
    (h : Tendsto (fun n => normAmp ((R n).direct (a n) - (U n).direct (b n))) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp ((tangentComp (R n) (tangentInv (U n))).inverse (b n) - a n))
      atTop (𝓝 0) := by
  have hUpper : Tendsto (fun n => K * normAmp ((R n).direct (a n) - (U n).direct (b n)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hUpper
  filter_upwards [hR] with n hRn
  let s := (U n).direct (b n)
  let t := (R n).direct (a n)
  have hs : Amplitude s := mapValid (U n).continuous.1 (hb n)
  have ht : Amplitude t := mapValid (R n).continuous.1 (ha n)
  have he : (R n).inverse (s - t) =ᵐ[volume] (R n).inverse s - a n :=
    (mapSub (R n).continuous.2 hs ht).trans
      (EventuallyEq.rfl.sub ((R n).onto (a n) (ha n)).2)
  change normAmp ((R n).inverse s - a n) ≤ K * normAmp (t - s)
  rw [← normCongr he]
  refine ((hRn.2 _ (amplitude_sub hs ht)).2).trans_eq (congrArg (K * ·) ?_)
  rw [← ampLp_norm (amplitude_sub hs ht), ← ampLp_norm (amplitude_sub ht hs),
    ampLp_sub hs ht, ampLp_sub ht hs, norm_sub_rev]

end QG.Scalar.Dynamics.Einstein
