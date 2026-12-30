import QG.Scalar.Geometry.Spacetime.CompactPathComposition
import QG.Scalar.Geometry.Spacetime.CompactPathIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A smooth solution of the normalized-parameter Picard integral equation
from the Banach inverse function theorem at zero elapsed time. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def lowerShear (L : X →L[ℝ] Y) : (X × Y) ≃L[ℝ] (X × Y) where
  toFun z := (z.1,z.2 - L z.1)
  invFun z := (z.1,z.2 + L z.1)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp [add_sub_add_comm]
  map_smul' r z := by simp [smul_sub]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The Picard integral equation on `[0,1]` solves jointly smoothly in
the initial point and the signed elapsed time near `(x₀,0)`. -/
theorem exists_smooth_scaled_ivp (f : C(E,E)) (hf : ContDiff ℝ ∞ f) (x₀ : E) :
    ∃ (W : Set (E × ℝ)) (Ψ : E × ℝ → C(UnitInterval,E)),
      IsOpen W ∧ (x₀,0) ∈ W ∧ ContDiffOn ℝ ∞ Ψ W ∧
      ∀ z ∈ W, Ψ z = pathConst z.1 + z.2 • pathPrimitive (f.comp (Ψ z)) := by
  let P := C(UnitInterval,E)
  let Z := E × ℝ
  let M : P → P := pathPrimitive ∘ pathCompose f
  let x : Z × P := ((x₀,0),pathConst x₀)
  let Q (y : Z × P) : Z × P := (y.1,y.2 - pathConst y.1.1 - y.1.2 • M y.2)
  let q (z : Z) : Z × P := (z,0)
  have hM : ContDiff ℝ ∞ M := pathPrimitive.contDiff.comp (contDiff_pathCompose f hf)
  have hQ : ContDiff ℝ ∞ Q :=
    contDiff_fst.prodMk ((contDiff_snd.sub (pathConst.contDiff.comp contDiff_fst.fst)).sub
      (contDiff_fst.snd.smul (hM.comp contDiff_snd)))
  have hQx : Q x = q (x₀,0) := by simp [Q,x,q]
  let A : Z →L[ℝ] P := pathConst.comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight (M x.2)
  let D := lowerShear A
  have hDx : HasFDerivAt Q (D : (Z × P) →L[ℝ] (Z × P)) x := by
    let F := ContinuousLinearMap.fst ℝ Z P
    let G := ContinuousLinearMap.snd ℝ Z P
    have hA := (pathConst.comp ((ContinuousLinearMap.fst ℝ E ℝ).comp F)).hasFDerivAt (x := x)
    have hT := ((ContinuousLinearMap.snd ℝ E ℝ).comp F).hasFDerivAt (x := x)
    have hMx := ((hM.differentiable (by simp) x.2).hasFDerivAt).comp x
      (G.hasFDerivAt (x := x))
    have h := (F.hasFDerivAt (x := x)).prodMk
      ((G.hasFDerivAt (x := x)).sub hA |>.sub (hT.smul hMx))
    convert h using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro y
      apply Prod.ext
      · rfl
      · change y.2 - (pathConst y.1.1 + y.1.2 • M x.2) =
          y.2 - pathConst y.1.1 - (x.1.2 • _ + y.1.2 • M x.2)
        simp [x,sub_sub]
  let C := hQ.contDiffAt.toOpenPartialHomeomorph Q hDx (by simp)
  have hxC : x ∈ C.source := hQ.contDiffAt.mem_toOpenPartialHomeomorph_source hDx (by simp)
  have hTx : Q x ∈ C.target := C.map_source hxC
  have hInvX : C.symm (Q x) = x := C.left_inv hxC
  let V : Set (Z × P) := {y | (fderiv ℝ Q y).IsInvertible}
  have hV : IsOpen V := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hQ.continuous_fderiv (by simp))
  have hxV : x ∈ V := ⟨D,hDx.fderiv.symm⟩
  let T := C.target ∩ C.symm ⁻¹' V
  have hT : IsOpen T := C.continuousOn_symm.isOpen_inter_preimage C.open_target hV
  have hInvS : ContDiffOn ℝ ∞ C.symm T := by
    intro y hy
    obtain ⟨L,hL⟩ := hy.2
    have hQy := hQ.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) (C.symm y)
    exact (C.contDiffAt_symm hy.1 (hL.symm ▸ hQy.hasFDerivAt) hQ.contDiffAt).contDiffWithinAt
  have hq : ContDiff ℝ ∞ q := contDiff_id.prodMk contDiff_const
  let W := q ⁻¹' T
  have hW : IsOpen W := hT.preimage hq.continuous
  have hxW : (x₀,0) ∈ W := by
    change q (x₀,0) ∈ T
    rw [← hQx]
    refine ⟨hTx,?_⟩
    change C.symm (Q x) ∈ V
    rwa [hInvX]
  let Ψ (z : Z) := (C.symm (q z)).2
  have hΨ : ContDiffOn ℝ ∞ Ψ W :=
    (hInvS.comp hq.contDiffOn (fun _ hz => hz)).snd
  refine ⟨W,Ψ,hW,hxW,hΨ,fun z hz => ?_⟩
  have he := C.right_inv (show q z ∈ C.target from hz.1)
  change Q (C.symm (q z)) = q z at he
  have hFirst : (C.symm (q z)).1 = z := congrArg Prod.fst he
  have hSecond : Ψ z - pathConst z.1 - z.2 • M (Ψ z) = 0 := by
    have h := congrArg Prod.snd he
    simpa only [Q,hFirst,Ψ,q] using h
  exact sub_eq_iff_eq_add.mp ((sub_eq_zero.mp hSecond)) |>.trans (add_comm _ _)

end QG.Scalar.Geometry
