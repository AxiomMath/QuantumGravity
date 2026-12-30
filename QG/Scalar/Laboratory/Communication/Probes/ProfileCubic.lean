import QG.Scalar.Laboratory.Communication.Probes.ProfileTranslation
import QG.Scalar.Laboratory.Communication.Probes.ProfileContinuity
import Mathlib.Tactic.Module

/-! Translation of a cubic functional of one spatial test. The linear
combination of positive diagonal evaluations has coefficients independent
of the choice of trilinear form. -/

noncomputable section

open Filter LineDeriv SchwartzMap
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : Test →ₗ[ℝ] Test →ₗ[ℝ] Test →ₗ[ℝ] E)

/-- The profile variation has one term from the outside kernel and one
from each field in the pair. -/
def profileVariation (u v : Test) : E := L v u u + L u v u + L u u v

theorem profile_cubic_slope
    (hL : Continuous (fun p : Test × Test × Test => L p.1 p.2.1 p.2.2))
    (u : Test) (hu : HasCompactSupport (u : Space3 → ℝ)) (e : Space3) :
    let q (t : ℝ) := compSubConstCLM ℝ (t • e) u
    Tendsto (fun t : ℝ => t⁻¹ • (L (q t) (q t) (q t) - L u u u))
      (𝓝[≠] 0) (𝓝 (profileVariation L u (-(lineDerivOp e u)))) := by
  intro q
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 u) := by
    have hc : Continuous q :=
      profile_translation_continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
    have hz : q 0 = u := by ext z; simp [q]
    exact hz ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ho : Tendsto (fun _ : ℝ => u) (𝓝[≠] 0) (𝓝 u) := tendsto_const_nhds
  have hd := profile_translation u hu e
  have h₁ := hL.continuousAt.tendsto.comp (hd.prodMk_nhds (hq.prodMk_nhds hq))
  have h₂ := hL.continuousAt.tendsto.comp (ho.prodMk_nhds (hd.prodMk_nhds hq))
  have h₃ := hL.continuousAt.tendsto.comp (ho.prodMk_nhds (ho.prodMk_nhds hd))
  refine ((h₁.add h₂).add h₃).congr (fun t => ?_)
  dsimp only [Function.comp_apply]
  simp only [q, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_sub]
  abel

theorem profile_variation_positive (u p : Test) :
    let v := (1/2:ℝ) • (u+p)
    let w := (1/3:ℝ) • (u+(2:ℝ) • p)
    profileVariation L u p = (16:ℝ) • L v v v - (27/2:ℝ) • L w w w -
      (3/2:ℝ) • L u u u + (2:ℝ) • L p p p := by
  simp only [profileVariation, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply]
  module

theorem profile_variation_add (u p q : Test) (a b : ℝ) :
    profileVariation L u (a • p + b • q) =
      a • profileVariation L u p + b • profileVariation L u q := by
  simp only [profileVariation, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_add]
  abel

end QG.Scalar.Measurements.Laboratory
