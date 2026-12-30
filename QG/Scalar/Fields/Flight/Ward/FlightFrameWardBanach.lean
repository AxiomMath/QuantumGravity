import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRate
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! Uniformity for a Banach-valued time test. Applying uniform
boundedness to the integrals in the double dual allows an entire
bounded family of angular and radial coefficients in one test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

theorem FlightFrameTimeRate.vector {E Ξ V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    {K : Set E} {q : Ξ → E} {l : Ξ → ℝ} {T : ℝ} {n : ℕ} {u : Ξ → ℝ → ℂ}
    (h : FlightFrameTimeRate K q l T n u) (hT : 0 < T) (hl : ∀ x, 0 < l x)
    {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo 0 T) :
    ∃ C ≥ (0:ℝ), ∀ x, ‖∫ t in (0:ℝ)..T, u x t • f t‖ ≤ C * ((l x)⁻¹)^n := by
  let z (x : Ξ) : V := ∫ t in (0:ℝ)..T, u x t • f t
  let a (x : Ξ) := ((l x)⁻¹)^n
  have ha (x : Ξ) : 0 < a x := pow_pos (inv_pos.mpr (hl x)) _
  let g (x : Ξ) := NormedSpace.inclusionInDoubleDual ℂ V ((a x)⁻¹ • z x)
  have weak (L : StrongDual ℂ V) : ∃ C : ℝ, ∀ x, ‖g x L‖ ≤ C := by
    have hF : ContDiff ℝ ∞ (fun p : E × ℝ => L (f p.2)) :=
      (L.restrictScalars ℝ).contDiff.comp (hf.comp contDiff_snd)
    have hS : tsupport (fun t => L (f t)) ⊆ Ioo 0 T := by
      refine Subset.trans (closure_mono ?_) hs
      intro t ht h0
      exact ht ((congrArg L h0).trans (map_zero _))
    obtain ⟨C,_,bound⟩ := h.2 _ (fun _ _ => hF.contDiffAt) (fun _ _ => hS)
    refine ⟨C,fun x => ?_⟩
    have hi : IntervalIntegrable (fun t => u x t • f t) volume 0 T :=
      ((h.1 x).smul hf.continuous.continuousOn).intervalIntegrable_of_Icc hT.le
    have hz : L (z x) = ∫ t in (0:ℝ)..T, L (f t) * u x t := by
      unfold z
      rw [← L.intervalIntegral_comp_comm hi]
      simp only [map_smul,smul_eq_mul,mul_comm]
    change ‖(L.restrictScalars ℝ) ((a x)⁻¹ • z x)‖ ≤ C
    rw [(L.restrictScalars ℝ).map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (ha x)).le]
    change (a x)⁻¹ * ‖L (z x)‖ ≤ C
    rw [hz,inv_mul_le_iff₀ (ha x),mul_comm (a x)]
    exact bound x
  obtain ⟨M,hM⟩ := banach_steinhaus (g := g) weak
  refine ⟨max M 0,le_max_right ..,fun x => ?_⟩
  have hx : ‖(a x)⁻¹ • z x‖ ≤ M := by
    rw [← (NormedSpace.inclusionInDoubleDualLi ℂ).norm_map]
    exact hM x
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (ha x)).le, inv_mul_le_iff₀ (ha x),
    mul_comm (a x)] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (ha x).le)

end QG.Scalar.Fields
