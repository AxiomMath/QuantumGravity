import QG.Scalar.Geometry.Optical.Physical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Local changes from oriented optical to signed areal coordinates. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false

/-- The signed areal chart keeps the outgoing coordinate. -/
def Fields.areal (f : Fields) (p : Plane) : Plane := (p.1, f.r p)

private theorem split_direction (v : Plane) :
    v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by simp

private theorem apply_direction {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : Plane →L[ℝ] G) (v : Plane) :
    L v = v.1 • L (1,0) + v.2 • L (0,1) := by
  conv_lhs => rw [split_direction v]
  rw [map_add, map_smul, map_smul]

theorem areal_fderiv {f : Fields} {p : Plane} (hr : DifferentiableAt ℝ f.r p) (v : Plane) :
    fderiv ℝ f.areal p v = (v.1, v.1 * (f.A p / 2) - v.2 * (f.B p / 2)) := by
  unfold Fields.areal
  rw [(hasFDerivAt_fst.prodMk hr.hasFDerivAt).fderiv]
  change (v.1, fderiv ℝ f.r p v) = _
  rw [apply_direction]
  congr 1
  simp only [Fields.A, Fields.B, du, dv, smul_eq_mul]
  ring

theorem areal_localInverse {f : Fields} {p : Plane} (hr : ContDiffAt ℝ ∞ f.r p)
    (hB : f.B p ≠ 0) :
    ∃ J : Plane → Plane, J (f.areal p) = p ∧ ContDiffAt ℝ ∞ J (f.areal p) ∧
      J ∘ f.areal =ᶠ[𝓝 p] id ∧ f.areal ∘ J =ᶠ[𝓝 (f.areal p)] id := by
  let D := fderiv ℝ f.areal p
  have hD : LinearMap.ker (D : Plane →ₗ[ℝ] Plane) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change D v = 0 at hv
    rw [show D v = _ from areal_fderiv (hr.differentiableAt (by simp)) v] at hv
    have h₁ : v.1 = 0 := congrArg Prod.fst hv
    have h₂ : v.1 * (f.A p / 2) - v.2 * (f.B p / 2) = 0 := congrArg Prod.snd hv
    rw [h₁, zero_mul, zero_sub, neg_eq_zero] at h₂
    exact Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_right (div_ne_zero hB (by norm_num)))
  let L := ContinuousLinearEquiv.ofBijective D hD (LinearMap.ker_eq_bot_iff_range_eq_top.mp hD)
  have hN : ContDiffAt ℝ ∞ f.areal p := contDiffAt_fst.prodMk hr
  have hN' : HasFDerivAt f.areal (L : Plane →L[ℝ] Plane) p := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hN.differentiableAt (by simp)).hasFDerivAt
  let W := hN.toOpenPartialHomeomorph f.areal hN' (by simp)
  have hp : p ∈ W.source := hN.mem_toOpenPartialHomeomorph_source _ _
  have ha : f.areal p ∈ W.target := W.map_source hp
  have hPre : W.symm (f.areal p) = p := W.left_inv hp
  have hInv : ContDiffAt ℝ ∞ W.symm (f.areal p) :=
    W.contDiffAt_symm ha (hPre.symm ▸ hN') (hPre.symm ▸ hN)
  refine ⟨W.symm,hPre,hInv,?_,?_⟩
  · filter_upwards [W.open_source.mem_nhds hp] with s hs
    exact W.left_inv hs
  · filter_upwards [W.open_target.mem_nhds ha] with a ha'
    exact W.right_inv ha'

end QG.Scalar.Geometry.Optical
