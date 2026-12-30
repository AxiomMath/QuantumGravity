import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed

/-! A local contraction bound supplies the partial inverse for the implicit equation. -/

noncomputable section
open Filter
open scoped NNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The local norm contraction gives a single inverse for the implicit
equation at every order of differentiability of the update map. -/
theorem contDiffAt_of_localContractingFixedPoint {n : ℕ∞ω} (hn : n ≠ 0)
    {T : P × E → E} {z : P → E} {p₀ : P} {q : ℝ≥0} {r : ℝ}
    (hq : q < 1) (hr : 0 < r)
    (hT : ContDiffAt ℝ n T (p₀, z p₀))
    (hLip : LipschitzOnWith q (fun a => T (p₀, a)) (Metric.ball (z p₀) r))
    (hz : ContinuousAt z p₀) (hfix : ∀ᶠ p in 𝓝 p₀, T (p, z p) = z p) :
    ContDiffAt ℝ n z p₀ := by
  let F (a : P × E) := a.2 - T a
  have hF : ContDiffAt ℝ n F (p₀, z p₀) := contDiffAt_snd.sub hT
  let I := ContinuousLinearMap.inr ℝ P E
  let L := fderiv ℝ T (p₀, z p₀) ∘L I
  have hIn : HasFDerivAt (fun a : E => (p₀, a)) I (z p₀) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hTL : HasFDerivAt (fun a => T (p₀, a)) L (z p₀) :=
    (hT.hasStrictFDerivAt hn).hasFDerivAt.comp (z p₀) hIn
  have hL : ‖L‖ < 1 := (hTL.le_of_lipschitzOn (Metric.ball_mem_nhds _ hr) hLip).trans_lt (by exact_mod_cast hq)
  have he : fderiv ℝ F (p₀, z p₀) ∘L I = 1 - L := by
    have hFD : HasFDerivAt F (ContinuousLinearMap.snd ℝ P E - fderiv ℝ T (p₀, z p₀)) (p₀, z p₀) :=
      (ContinuousLinearMap.snd ℝ P E).hasFDerivAt.sub (hT.hasStrictFDerivAt hn).hasFDerivAt
    rw [hFD.fderiv]
    ext a
    rfl
  have hinv : (fderiv ℝ F (p₀, z p₀) ∘L I).IsInvertible := by
    rw [he]
    obtain ⟨U, hU⟩ := isUnit_one_sub_of_norm_lt_one hL
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ E U, hU⟩
  have hbase : F (p₀, z p₀) = 0 := sub_eq_zero.mpr hfix.self_of_nhds.symm
  have hlocal := hF.eventually_apply_eq_iff_implicitFunction hn hinv
  have hp : Tendsto (fun p => (p, z p)) (𝓝 p₀) (𝓝 (p₀, z p₀)) :=
    continuousAt_id.prodMk hz
  apply (hF.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq
  filter_upwards [hp.eventually hlocal, hfix] with p hp' hfp
  exact (hp'.mp ((sub_eq_zero.mpr hfp.symm : F (p, z p) = 0).trans hbase.symm)).symm

end QG.Scalar.Geometry.AuxiliaryPrice
