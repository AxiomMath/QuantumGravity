import QG.Scalar.Geometry.Dirichlet.MonomialSlope

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped InnerProductSpace

open private coefficientValue coefficientMul coefficientMul_ae rateL2Pair fderiv_bilinear_apply
  from QG.Scalar.Geometry.Dirichlet.MonomialSlope

private def framePair (k : ℝ × ScalarCompletion 2) (a d : Rate) : ℝ :=
  rateL2Pair (coefficientMul k a) d

private theorem framePair_zero_middle (k : ℝ × ScalarCompletion 2) (d : Rate) :
    framePair k 0 d = 0 := by
  simp only [framePair, map_zero, zero_apply]

private theorem framePair_zero_right (k : ℝ × ScalarCompletion 2) (a : Rate) :
    framePair k a 0 = 0 :=
  (rateL2Pair (coefficientMul k a)).map_zero

private theorem framePair_integral (k : ℝ × ScalarCompletion 2) (a d : Rate) :
    Integrable (fun x => coefficientValue x k * rateValue a x * rateValue d x) ∧
      framePair k a d = ∫ x, coefficientValue x k * rateValue a x * rateValue d x := by
  have h : (fun x => rateValue (coefficientMul k a) x * rateValue d x) =ᵐ[volume]
      fun x => coefficientValue x k * rateValue a x * rateValue d x :=
    (coefficientMul_ae k a).mono fun x hx => congrArg (· * rateValue d x) hx
  refine ⟨((Lp.memLp (rateValue (coefficientMul k a))).integrable_mul
    (Lp.memLp (rateValue d))).congr h, ?_⟩
  change ⟪rateValue (coefficientMul k a), rateValue d⟫_ℝ = _
  rw [L2.inner_def]
  exact integral_congr_ae (by simpa only [Real.inner_apply] using h)

private theorem framePair_analytic {C : FieldInput → ℝ × ScalarCompletion 2} {a d : FieldInput → Rate}
    {z : FieldInput} (hC : AnalyticAt ℝ C z) (ha : AnalyticAt ℝ a z) (hd : AnalyticAt ℝ d z) :
    AnalyticAt ℝ (fun p => framePair (C p) (a p) (d p)) z := by
  have hP : AnalyticAt ℝ (fun p => coefficientMul (C p) (a p)) z :=
    (coefficientMul.analyticAt_bilinear (C z, a z)).comp
      (f := fun p : FieldInput => (C p, a p)) (hC.prod ha)
  exact (rateL2Pair.analyticAt_bilinear (coefficientMul (C z) (a z), d z)).comp
    (f := fun p : FieldInput => (coefficientMul (C p) (a p), d p)) (hP.prod hd)

private theorem framePair_fderiv {C : FieldInput → ℝ × ScalarCompletion 2} {a d : FieldInput → Rate}
    {z : FieldInput} (hC : DifferentiableAt ℝ C z) (ha : DifferentiableAt ℝ a z)
    (hd : DifferentiableAt ℝ d z) (w : FieldInput) :
    fderiv ℝ (fun p => framePair (C p) (a p) (d p)) z w =
      framePair (fderiv ℝ C z w) (a z) (d z) +
        framePair (C z) (fderiv ℝ a z w) (d z) + framePair (C z) (a z) (fderiv ℝ d z w) := by
  have hM : HasFDerivAt (fun p => coefficientMul (C p))
      (coefficientMul.comp (fderiv ℝ C z)) z :=
    coefficientMul.hasFDerivAt.comp (f := C) (g := ⇑coefficientMul) z hC.hasFDerivAt
  have hP : DifferentiableAt ℝ (fun p => coefficientMul (C p) (a p)) z :=
    hM.differentiableAt.clm_apply ha
  unfold framePair
  rw [fderiv_bilinear_apply rateL2Pair hP hd w,
    fderiv_bilinear_apply coefficientMul hC ha w, map_add, add_apply]
  abel

private theorem fderiv_frameEval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : FieldInput → FieldInput →L[ℝ] V} {z : FieldInput}
    (h : DifferentiableAt ℝ F z) (u v : FieldInput) :
    fderiv ℝ (fun p => F p v) z u = fderiv ℝ F z u v := by
  let ev : (FieldInput →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  have hd : HasFDerivAt (fun p => F p v) (ev.comp (fderiv ℝ F z)) z :=
    ev.hasFDerivAt.comp (f := F) (g := ⇑ev) z h.hasFDerivAt
  exact congrArg (fun L : FieldInput →L[ℝ] V => L u) hd.fderiv

private theorem framePair_second {C : FieldInput → ℝ × ScalarCompletion 2} {z : FieldInput}
    (hCz : AnalyticAt ℝ C z) (A D : FieldInput →L[ℝ] Rate) (u v : FieldInput) :
    fderiv ℝ (fderiv ℝ (fun p => framePair (C p) (A p) (D p))) z u v =
      framePair (fderiv ℝ (fderiv ℝ C) z u v) (A z) (D z) +
        framePair (fderiv ℝ C z v) (A u) (D z) +
        framePair (fderiv ℝ C z v) (A z) (D u) +
        framePair (fderiv ℝ C z u) (A v) (D z) +
        framePair (fderiv ℝ C z u) (A z) (D v) +
        framePair (C z) (A v) (D u) +
        framePair (C z) (A u) (D v) := by
  let g := fun p : FieldInput => framePair (C p) (A p) (D p)
  change fderiv ℝ (fderiv ℝ g) z u v = _
  have hg : AnalyticAt ℝ g z := framePair_analytic hCz (A.analyticAt z) (D.analyticAt z)
  let Cv := fun p => fderiv ℝ C p v
  let g₁ := fun p : FieldInput => framePair (Cv p) (A p) (D p)
  let g₂ := fun p : FieldInput => framePair (C p) (A v) (D p)
  let g₃ := fun p : FieldInput => framePair (C p) (A p) (D v)
  have hCv : AnalyticAt ℝ Cv z := by
    let ev : (FieldInput →L[ℝ] (ℝ × ScalarCompletion 2)) →L[ℝ] (ℝ × ScalarCompletion 2) :=
      ContinuousLinearMap.apply ℝ (ℝ × ScalarCompletion 2) v
    change AnalyticAt ℝ (⇑ev ∘ fderiv ℝ C) z
    exact (ev.analyticAt (fderiv ℝ C z)).comp hCz.fderiv
  have hg₁ : DifferentiableAt ℝ g₁ z :=
    (framePair_analytic hCv (A.analyticAt z) (D.analyticAt z)).differentiableAt
  have hg₂ : DifferentiableAt ℝ g₂ z :=
    (framePair_analytic hCz analyticAt_const (D.analyticAt z)).differentiableAt
  have hg₃ : DifferentiableAt ℝ g₃ z :=
    (framePair_analytic hCz (A.analyticAt z) analyticAt_const).differentiableAt
  have hfirst : (fun p => fderiv ℝ g p v) =ᶠ[𝓝 z] fun p => g₁ p + g₂ p + g₃ p := by
    filter_upwards [hCz.eventually_analyticAt] with p hp
    simpa only [g, g₁, g₂, g₃, Cv, A.fderiv, D.fderiv] using
      framePair_fderiv hp.differentiableAt A.differentiableAt D.differentiableAt v
  rw [← fderiv_frameEval hg.fderiv.differentiableAt u v, hfirst.fderiv_eq]
  change fderiv ℝ (g₁ + g₂ + g₃) z u = _
  rw [fderiv_add (hg₁.add hg₂) hg₃, fderiv_add hg₁ hg₂, add_apply, add_apply]
  unfold g₁ g₂ g₃
  rw [framePair_fderiv hCv.differentiableAt A.differentiableAt D.differentiableAt u,
    framePair_fderiv hCz.differentiableAt (differentiableAt_const (c := A v))
      D.differentiableAt u,
    framePair_fderiv hCz.differentiableAt A.differentiableAt
      (differentiableAt_const (c := D v)) u]
  simp only [Cv, fderiv_frameEval hCz.fderiv.differentiableAt u v, A.fderiv, D.fderiv,
    fderiv_fun_const, Pi.zero_apply, zero_apply, framePair_zero_middle, framePair_zero_right,
    add_zero]
  abel

theorem flight_frame_monomial (A D : FieldInput →L[ℝ] Rate)
    (f : FieldInput → Function3) (hf : Coefficient f) :
    let m := fun z : FieldInput => ∫ x, f z x * rateValue (A z) x * rateValue (D z) x
    ∀ᶠ z in 𝓝 (0 : FieldInput), AnalyticAt ℝ m z ∧
      Integrable (fun x => f z x * rateValue (A z) x * rateValue (D z) x) ∧
      ∀ u v : FieldInput,
      let H := fun x =>
        let B := fun p => f p x
        let a := fun p => rateValue (A p) x
        let d := fun p => rateValue (D p) x
        fderiv ℝ (fderiv ℝ B) z u v * a z * d z +
          fderiv ℝ B z v * a u * d z + fderiv ℝ B z v * a z * d u +
          fderiv ℝ B z u * a v * d z + fderiv ℝ B z u * a z * d v +
          B z * a v * d u + B z * a u * d v
      Integrable H ∧ fderiv ℝ (fderiv ℝ m) z u v = ∫ x, H x := by
  intro m
  obtain ⟨c, U, hc, hU, _, he⟩ := hf
  let C := fun z : FieldInput => (c z, U z)
  let g := fun z : FieldInput => framePair (C z) (A z) (D z)
  have hC : AnalyticAt ℝ C 0 := hc.prod hU
  have hrep : ∀ᶠ z in 𝓝 0, ∀ x, f z x = coefficientValue x (C z) := he
  have hgm : g =ᶠ[𝓝 0] m := by
    filter_upwards [hrep] with z hz
    exact (framePair_integral (C z) (A z) (D z)).2.trans
      (integral_congr_ae (Eventually.of_forall fun x => by simp only [hz x]))
  filter_upwards [hC.eventually_analyticAt, hrep.eventually_nhds, hgm.eventuallyEq_nhds]
    with z hCz hrepz hgmz
  have hg : AnalyticAt ℝ g z := framePair_analytic hCz (A.analyticAt z) (D.analyticAt z)
  have hm : Integrable (fun x => f z x * rateValue (A z) x * rateValue (D z) x) :=
    (framePair_integral (C z) (A z) (D z)).1.congr
      (Eventually.of_forall fun x => by simp only [hrepz.self_of_nhds x])
  refine ⟨hg.congr hgmz, hm, ?_⟩
  intro u v H
  have hB' (x : Space3) : fderiv ℝ (fun p => f p x) =ᶠ[𝓝 z]
      fun p => (coefficientValue x).comp (fderiv ℝ C p) := by
    filter_upwards [hCz.eventually_analyticAt, hrepz.eventually_nhds] with p hp hr
    have hd := (coefficientValue x).hasFDerivAt.comp p hp.differentiableAt.hasFDerivAt
    exact (hd.congr_of_eventuallyEq (hr.mono fun q hq => hq x)).fderiv
  have hB'' (x : Space3) :
      fderiv ℝ (fderiv ℝ (fun p => f p x)) z u v =
        coefficientValue x (fderiv ℝ (fderiv ℝ C) z u v) := by
    let L := ContinuousLinearMap.compL ℝ FieldInput (ℝ × ScalarCompletion 2) ℝ (coefficientValue x)
    have hd := L.hasFDerivAt.comp (f := fderiv ℝ C) (g := ⇑L) z
      hCz.fderiv.differentiableAt.hasFDerivAt
    exact congrArg (fun T : FieldInput →L[ℝ] FieldInput →L[ℝ] ℝ => T u v)
      ((hd.congr_of_eventuallyEq (hB' x)).fderiv)
  have hH : H = fun x =>
      coefficientValue x (fderiv ℝ (fderiv ℝ C) z u v) * rateValue (A z) x * rateValue (D z) x +
        coefficientValue x (fderiv ℝ C z v) * rateValue (A u) x * rateValue (D z) x +
        coefficientValue x (fderiv ℝ C z v) * rateValue (A z) x * rateValue (D u) x +
        coefficientValue x (fderiv ℝ C z u) * rateValue (A v) x * rateValue (D z) x +
        coefficientValue x (fderiv ℝ C z u) * rateValue (A z) x * rateValue (D v) x +
        coefficientValue x (C z) * rateValue (A v) x * rateValue (D u) x +
        coefficientValue x (C z) * rateValue (A u) x * rateValue (D v) x := by
    funext x
    dsimp only [H]
    rw [hB'' x, (hB' x).self_of_nhds, hrepz.self_of_nhds x]
    rfl
  obtain ⟨h₁, e₁⟩ := framePair_integral (fderiv ℝ (fderiv ℝ C) z u v) (A z) (D z)
  obtain ⟨h₂, e₂⟩ := framePair_integral (fderiv ℝ C z v) (A u) (D z)
  obtain ⟨h₃, e₃⟩ := framePair_integral (fderiv ℝ C z v) (A z) (D u)
  obtain ⟨h₄, e₄⟩ := framePair_integral (fderiv ℝ C z u) (A v) (D z)
  obtain ⟨h₅, e₅⟩ := framePair_integral (fderiv ℝ C z u) (A z) (D v)
  obtain ⟨h₆, e₆⟩ := framePair_integral (C z) (A v) (D u)
  obtain ⟨h₇, e₇⟩ := framePair_integral (C z) (A u) (D v)
  rw [hH]
  refine ⟨((((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆).add h₇), ?_⟩
  have hessian := framePair_second hCz A D u v
  change fderiv ℝ (fderiv ℝ g) z u v = _ at hessian
  rw [← hgmz.fderiv.fderiv_eq, hessian, e₁, e₂, e₃, e₄, e₅, e₆, e₇]
  have i₂ := integral_add h₁ h₂
  have i₃ := integral_add (h₁.add h₂) h₃
  have i₄ := integral_add ((h₁.add h₂).add h₃) h₄
  have i₅ := integral_add (((h₁.add h₂).add h₃).add h₄) h₅
  have i₆ := integral_add ((((h₁.add h₂).add h₃).add h₄).add h₅) h₆
  have i₇ := integral_add (((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆) h₇
  simp only [Pi.add_apply] at i₇ i₆ i₅ i₄ i₃
  dsimp only
  rw [i₇, i₆, i₅, i₄, i₃, i₂]

end QG.Scalar.Fields
