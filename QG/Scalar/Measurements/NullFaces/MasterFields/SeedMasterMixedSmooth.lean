import QG.ScalarModel.NullFace
import QG.Scalar.Geometry.Flow.SignedParameterIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! Smoothness of continuous solutions of the two diagonal integral equations. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open QG.Scalar.Geometry.Dirichlet (contDiffOn_signedParameterIntegral)
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem mixedSmooth_integral {n : ℕ} {F : QuotientPoint → E}
    {s b : QuotientPoint → ℝ} (hF : ContDiff ℝ n F) (hs : ContDiff ℝ n s)
    (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (fun p : QuotientPoint => ∫ t in s p..b p, F (p.1,t)) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_signedParameterIntegral
    (f := fun q : QuotientPoint × ℝ => F (q.1.1,q.2)) (J := univ)
    isOpen_univ isOpen_univ ordConnected_univ
    (hF.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffOn
    hs.contDiffOn hb.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)

omit [CompleteSpace E] in
private theorem mixedSmooth_fderiv {W P Q : QuotientPoint → E}
    (hP : Continuous P) (hQ : Continuous Q)
    (hx : ∀ x y, HasDerivAt (fun t => W (t,y)) (P (x,y)) x)
    (hy : ∀ x y, HasDerivAt (fun t => W (x,t)) (Q (x,y)) y)
    (p : QuotientPoint) :
    HasFDerivAt W (((1 : ℝ →L[ℝ] ℝ).smulRight (P p)).coprod
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Q p))) p := by
  let L : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.smulRightL ℝ ℝ E) 1
  have h := hasStrictFDerivAt_uncurry_coprod
    (u := p) (f := fun x y => W (x,y))
    (f₁ := fun x y => L (P (x,y))) (f₂ := fun x y => L (Q (x,y)))
    (Eventually.of_forall fun v => (hx v.1 v.2).hasFDerivAt)
    (Eventually.of_forall fun v => (hy v.1 v.2).hasFDerivAt)
    (L.continuous.comp hP).continuousAt (L.continuous.comp hQ).continuousAt
  exact h.hasFDerivAt

omit [CompleteSpace E] in
private theorem mixedSmooth_succ {n : ℕ} {W P Q : QuotientPoint → E}
    (hP : ContDiff ℝ n P) (hQ : ContDiff ℝ n Q)
    (hx : ∀ x y, HasDerivAt (fun t => W (t,y)) (P (x,y)) x)
    (hy : ∀ x y, HasDerivAt (fun t => W (x,t)) (Q (x,y)) y) :
    ContDiff ℝ (↑(n + 1) : ℕ∞ω) W := by
  have h := mixedSmooth_fderiv hP.continuous hQ.continuous hx hy
  rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
  refine ⟨fun p => (h p).differentiableAt, by simp, fun v => ?_⟩
  simp_rw [(h _).fderiv, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  exact (hP.const_smul v.1).add (hQ.const_smul v.2)

omit [CompleteSpace E] in
private theorem mixedSmooth_fixedIntegral {F G : QuotientPoint → E}
    (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ x y, HasDerivAt (fun t => F (t,y)) (G (x,y)) x) (x a b : ℝ) :
    HasDerivAt (fun t => ∫ y in a..b, F (t,y)) (∫ y in a..b, G (x,y)) x := by
  let K := Metric.closedBall x 1
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_uIcc (a := a) (b := b))).bddAbove_image hG.norm.continuousOn
  have hFx (t : ℝ) := hF.comp (continuous_const (y := t) |>.prodMk continuous_id)
  have hGx := hG.comp (continuous_const (y := x) |>.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => F (t,y)) (F' := fun t y => G (t,y)) (bound := fun _ => M)
    (show K ∈ 𝓝 x from Metric.closedBall_mem_nhds _ zero_lt_one)
    (.of_forall fun t => (hFx t).aestronglyMeasurable) ((hFx x).intervalIntegrable _ _)
    hGx.aestronglyMeasurable
    (.of_forall fun y hy t ht => hM ⟨(t,y),⟨ht,uIoc_subset_uIcc hy⟩,rfl⟩)
    intervalIntegrable_const (.of_forall fun y _ t _ => hd t y)).2

private theorem mixedSmooth_movingIntegral {F G : QuotientPoint → E}
    (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ x y, HasDerivAt (fun t => F (t,y)) (G (x,y)) x) (x b : ℝ) :
    HasDerivAt (fun t => ∫ y in t..b, F (t,y))
      ((∫ y in x..b, G (x,y)) - F (x,x)) x := by
  let H (p : QuotientPoint) := ∫ y in p.2..b, F (p.1,y)
  let P (p : QuotientPoint) := ∫ y in p.2..b, G (p.1,y)
  have hP : Continuous P :=
    (mixedSmooth_integral (contDiff_zero.mpr hG) contDiff_snd contDiff_const).continuous
  have hHx (u v : ℝ) : HasDerivAt (fun t => H (t,v)) (P (u,v)) u :=
    mixedSmooth_fixedIntegral hF hG hd u v b
  have hHy (u v : ℝ) : HasDerivAt (fun t => H (u,t)) (-F (u,v)) v := by
    have hu := hF.comp (continuous_const (y := u) |>.prodMk continuous_id)
    exact intervalIntegral.integral_hasDerivAt_left (hu.intervalIntegrable _ _)
      (hu.stronglyMeasurableAtFilter volume (𝓝 v)) hu.continuousAt
  have hH := mixedSmooth_fderiv hP hF.neg hHx hHy (x,x)
  have h := hH.comp_hasDerivAt x (f := fun t => (t,t))
    ((hasDerivAt_id' x).prodMk (hasDerivAt_id' x))
  simpa only [H,P,Function.comp_def,ContinuousLinearMap.coprod_apply,ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self,one_smul,Pi.neg_apply,sub_eq_add_neg] using h

private theorem mixedSmooth_endpoint {f : ℝ → E} {F W : QuotientPoint → E} (hF : Continuous F)
    (hEq : ∀ x y : ℝ, W (x,y) = f x + ∫ t in x..y, F (x,t)) (x y : ℝ) :
    HasDerivAt (fun t => W (x,t)) (F (x,y)) y := by
  have hx := hF.comp (continuous_const (y := x) |>.prodMk continuous_id)
  have h := intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable x y)
    (hx.stronglyMeasurableAtFilter volume (𝓝 y)) hx.continuousAt
  exact (h.const_add (f x)).congr_of_eventuallyEq (Eventually.of_forall (hEq x))

private theorem mixedSmooth_side {n : ℕ} {A : QuotientPoint → E →L[ℝ] E}
    {f : ℝ → E} {U V R : QuotientPoint → E}
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (hV : ContDiff ℝ n V) (hR : ContDiff ℝ n R)
    (hx : ∀ x y, HasDerivAt (fun t => V (t,y)) (R (x,y)) x)
    (hEq : ∀ x y : ℝ, U (x,y) = f x + ∫ t in x..y, A (x,t) (V (x,t))) :
    ContDiff ℝ (↑(n + 1) : ℕ∞ω) U := by
  let F (p : QuotientPoint) := A p (V p)
  let G (p : QuotientPoint) := fderiv ℝ A p (1,0) (V p) + A p (R p)
  have hAn : ContDiff ℝ n A := hA.of_le (by simp)
  have hF : ContDiff ℝ n F := hAn.clm_apply hV
  have hD := (hA.fderiv_right (m := n) (by simp)).clm_apply
    (contDiff_const (c := ((1,0) : QuotientPoint)))
  have hG : ContDiff ℝ n G := (hD.clm_apply hV).add (hAn.clm_apply hR)
  have hGx (x y : ℝ) : HasDerivAt (fun t => F (t,y)) (G (x,y)) x := by
    have hAx := (hA.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    exact hAx.clm_apply (hx x y)
  let P (p : QuotientPoint) := deriv f p.1 + ((∫ t in p.1..p.2, G (p.1,t)) - F (p.1,p.1))
  have hdf := (hf.of_le (show (n : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
  have hP : ContDiff ℝ n P :=
    (hdf.comp contDiff_fst).add ((mixedSmooth_integral hG contDiff_fst contDiff_snd).sub
      (hF.comp (contDiff_fst.prodMk contDiff_fst)))
  apply mixedSmooth_succ hP hF
  · intro x y
    have h := ((hf.differentiable (by simp) x).hasDerivAt).add
      (mixedSmooth_movingIntegral hF.continuous hG.continuous hGx x y)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => hEq t y)
  · exact mixedSmooth_endpoint hF.continuous hEq

/-- The two signed diagonal integral equations bootstrap continuous fields
to smooth fields and give their two prescribed directional derivatives. -/
theorem seedMasterMixedSmooth {A B : QuotientPoint → E →L[ℝ] E} {f g : ℝ → E}
    {U V : QuotientPoint → E} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hU : Continuous U) (hV : Continuous V)
    (hEqU : ∀ x y : ℝ, U (x,y) = f x + ∫ t in x..y, A (x,t) (V (x,t)))
    (hEqV : ∀ x y : ℝ, V (x,y) = g y + ∫ t in y..x, B (t,y) (U (t,y))) :
    ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V ∧
      (∀ p, fderiv ℝ U p (0,1) = A p (V p)) ∧ ∀ p, fderiv ℝ V p (1,0) = B p (U p) := by
  let S : QuotientPoint → QuotientPoint := Prod.swap
  have hS : ContDiff ℝ ∞ S := contDiff_snd.prodMk contDiff_fst
  have hEqVS (x y : ℝ) :
      (V ∘ S) (x,y) = g x + ∫ t in x..y, (B ∘ S) (x,t) ((U ∘ S) (x,t)) :=
    hEqV y x
  have hUy (x y : ℝ) : HasDerivAt (fun t => U (x,t)) (A (x,y) (V (x,y))) y :=
    mixedSmooth_endpoint (hA.continuous.clm_apply hV) hEqU x y
  have hVx (x y : ℝ) : HasDerivAt (fun t => V (t,y)) (B (x,y) (U (x,y))) x :=
    mixedSmooth_endpoint ((hB.continuous.clm_apply hU).comp hS.continuous) hEqVS y x
  have hBoth (n : ℕ) : ContDiff ℝ n U ∧ ContDiff ℝ n V := by
    induction n with
    | zero => exact ⟨contDiff_zero.mpr hU,contDiff_zero.mpr hV⟩
    | succ n ih =>
      have hAV := (hA.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).clm_apply ih.2
      have hBU := (hB.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).clm_apply ih.1
      have hSn : ContDiff ℝ n S := hS.of_le (by simp)
      have hU' := mixedSmooth_side hA hf ih.2 hBU hVx hEqU
      have hVS := mixedSmooth_side (hB.comp hS) hg (ih.1.comp hSn)
        (hAV.comp hSn) (fun x y => hUy y x) hEqVS
      have hV' := hVS.comp (hS.of_le (by simp))
      exact ⟨hU', by simpa only [S,Function.comp_def,Prod.swap_swap] using hV'⟩
  have hU' : ContDiff ℝ ∞ U := contDiff_infty.mpr fun n => (hBoth n).1
  have hV' : ContDiff ℝ ∞ V := contDiff_infty.mpr fun n => (hBoth n).2
  refine ⟨hU',hV',fun p => ?_, fun p => ?_⟩
  · have h := (hU'.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    exact h.unique (hUy p.1 p.2)
  · have h := (hV'.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h.unique (hVx p.1 p.2)

end QG.Scalar.Laboratory
