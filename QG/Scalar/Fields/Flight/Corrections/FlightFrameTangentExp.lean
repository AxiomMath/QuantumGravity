import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace QG.Scalar.Fields
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def flightFrameTangentOp (A B : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) :=
  let p := ContinuousLinearMap.fst ℝ E E
  let q := ContinuousLinearMap.snd ℝ E E
  (A.comp p).prod (B.comp p + A.comp q)

open Filter
open scoped Topology

private theorem frame_exp_intertwines
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : F →L[ℝ] E) (S : F →L[ℝ] F) (T : E →L[ℝ] E)
    (h : ∀ x, L (S x) = T (L x)) (x : F) :
    L (NormedSpace.exp S x) = NormedSpace.exp T (L x) := by
  have hPow (n : ℕ) : L ((S ^ n) x) = (T ^ n) (L x) := by
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ' S n, pow_succ' T n, mul_apply_eq_comp, mul_apply_eq_comp, h, ih]
  have hS := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) S).mapL
    (ContinuousLinearMap.apply ℝ F x)).mapL L
  have hT := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).mapL
    (ContinuousLinearMap.apply ℝ E (L x))
  refine HasSum.unique ?_ hT
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, smul_apply, map_smul, hPow]
    using hS

-- The divided difference extends to the derivative at the base point.
private def frameDivided {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (d : F) (t s : ℝ) : F :=
  d + (s - t)⁻¹ • (f s - f t - (s - t) • d)

private theorem frameDivided_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {d : F} {t : ℝ} (h : HasDerivAt f d t) :
    Tendsto (frameDivided f d t) (𝓝 t) (𝓝 d) := by
  have hResidual :
      Tendsto (fun s => (s - t)⁻¹ • (f s - f t - (s - t) • d)) (𝓝 t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_smul, norm_inv] using hasDerivAt_iff_tendsto.mp h
  change Tendsto (fun s => d + (s - t)⁻¹ • (f s - f t - (s - t) • d)) (𝓝 t) (𝓝 d)
  simpa only [add_zero] using (tendsto_const_nhds (x := d)).add hResidual

private theorem frameDivided_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (d : F) (t s : ℝ) :
    (s - t) • frameDivided f d t s = f s - f t := by
  by_cases h : s = t
  · simp [h]
  · rw [frameDivided, smul_add, smul_inv_smul₀ (sub_ne_zero.mpr h), add_comm, sub_add_cancel]

theorem flight_frame_tangent_exp {A : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E} {t : ℝ}
    (hA : HasDerivAt A B t) (u v : E) :
    let X := fun s => NormedSpace.exp (A s)
    NormedSpace.exp (flightFrameTangentOp (A t) B) (u,v) =
      (X t u,deriv X t u + X t v) := by
  intro X
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ ((E × E) →L[ℝ] (E × E)) := NormedAlgebra.restrictScalars ℚ ℝ _
  let p := ContinuousLinearMap.fst ℝ E E
  let q := ContinuousLinearMap.snd ℝ E E
  let H := (A t).comp p
  let D := frameDivided A B t
  let T (s : ℝ) := H.prod ((D s).comp p + (A s).comp q)
  let C := flightFrameTangentOp (A t) B
  have hT : Tendsto T (𝓝 t) (𝓝 C) := by
    let comp := ContinuousLinearMap.compL ℝ (E × E) E E
    have hD := ((comp.flip p).continuous.tendsto B).comp (frameDivided_tendsto hA)
    have hA' := ((comp.flip q).continuous.tendsto (A t)).comp hA.continuousAt
    have hLower : Tendsto (fun s => (D s).comp p + (A s).comp q) (𝓝 t)
        (𝓝 (B.comp p + (A t).comp q)) := hD.add hA'
    have hp (L : (E × E) →L[ℝ] E) :
        H.prod L = H.prod 0 + (ContinuousLinearMap.inr ℝ E E).comp L := by
      apply ContinuousLinearMap.ext
      intro z
      simp
    change Tendsto (fun s => H.prod ((D s).comp p + (A s).comp q)) (𝓝 t)
      (𝓝 (H.prod (B.comp p + (A t).comp q)))
    have hFun : (fun s : ℝ => H.prod ((D s).comp p + (A s).comp q)) =
        (fun s => H.prod 0 + (ContinuousLinearMap.inr ℝ E E).comp
          ((D s).comp p + (A s).comp q)) := funext fun _ => hp _
    rw [hFun, hp (B.comp p + (A t).comp q)]
    exact tendsto_const_nhds.add
      (((ContinuousLinearMap.compL ℝ (E × E) E (E × E)
        (ContinuousLinearMap.inr ℝ E E)).continuous.tendsto _).comp hLower)
  have hExpT : Tendsto (fun s => NormedSpace.exp (T s) (u, v)) (𝓝[≠] t)
      (𝓝 (NormedSpace.exp C (u, v))) :=
    ((ContinuousLinearMap.apply ℝ (E × E) (u, v)).continuous.tendsto _).comp
      (hT.mono_left nhdsWithin_le_nhds).exp
  have hX : DifferentiableAt ℝ X t :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (A t)).differentiableAt.comp t hA.differentiableAt
  let Q := frameDivided X (deriv X t) t
  have hD : Tendsto (fun s => Q s u + X s v) (𝓝[≠] t)
      (𝓝 (deriv X t u + X t v)) := by
    have hQ := ((ContinuousLinearMap.apply ℝ E u).continuous.tendsto (deriv X t)).comp
      (frameDivided_tendsto hX.hasDerivAt)
    have hV := ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto (X t)).comp
      ((hA.continuousAt : Tendsto A (𝓝 t) (𝓝 (A t))).exp)
    exact (hQ.add hV).mono_left nhdsWithin_le_nhds
  have hTop (s : ℝ) : (NormedSpace.exp (T s) (u, v)).1 = X t u :=
    frame_exp_intertwines p (T s) (A t) (fun _ => rfl) (u, v)
  have hSnd : (fun s => (NormedSpace.exp (T s) (u, v)).2) =ᶠ[𝓝[≠] t]
      (fun s => Q s u + X s v) := by
    filter_upwards [self_mem_nhdsWithin (s := {t}ᶜ)] with s hs
    have hz : s - t ≠ 0 := sub_ne_zero.mpr (by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hs)
    -- The weighted sum of the two coordinates intertwines with A s.
    let L := p + (s - t) • q
    have hL (z : E × E) : L (T s z) = A s (L z) := by
      change A t z.1 + (s - t) • (D s z.1 + A s z.2) =
        A s (z.1 + (s - t) • z.2)
      have he : (s - t) • D s z.1 = A s z.1 - A t z.1 :=
        DFunLike.congr_fun (frameDivided_smul A B t s) z.1
      rw [smul_add, he, map_add, map_smul]
      abel
    have hApply := frame_exp_intertwines L (T s) (A s) hL (u, v)
    change (NormedSpace.exp (T s) (u, v)).1 + (s - t) • (NormedSpace.exp (T s) (u, v)).2 =
      X s (u + (s - t) • v) at hApply
    rw [hTop s, map_add, map_smul] at hApply
    have hQ : (s - t) • Q s u = X s u - X t u :=
      DFunLike.congr_fun (frameDivided_smul X (deriv X t) t s) u
    have hScaled : (s - t) • (NormedSpace.exp (T s) (u, v)).2 =
        (s - t) • (Q s u + X s v) := by
      apply add_left_cancel (a := X t u)
      rw [hApply, smul_add, hQ]
      abel
    simpa only [inv_smul_smul₀ hz] using congrArg (fun w : E => (s - t)⁻¹ • w) hScaled
  have hProjected := (continuous_snd.tendsto (NormedSpace.exp C (u, v))).comp hExpT
  exact Prod.ext
    (frame_exp_intertwines p C (A t) (fun _ => rfl) (u, v))
    (tendsto_nhds_unique hProjected (hD.congr' hSnd.symm))

end QG.Scalar.Fields
