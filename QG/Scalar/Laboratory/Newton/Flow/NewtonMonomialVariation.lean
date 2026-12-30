import QG.Scalar.Geometry.Dirichlet.MonomialSlope

/-! Subtracting the derivative of the vacuum quadratic form leaves
a decaying coefficient in each term that differentiates a rate. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry Geometry.Dirichlet
open private coefficientValue coefficientMul coefficientMul_ae rateL2Pair
  rateL2Pair_coefficientMul coefficientValue_fderiv fderiv_bilinear_apply
  from QG.Scalar.Geometry.Dirichlet.MonomialSlope

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev Coeff := ℝ × ScalarCompletion 2

private theorem pair_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] Rate →L[ℝ] F)
    {u : FieldInput → E} {v : FieldInput → Rate}
    (hu : DifferentiableAt ℝ u 0) (hv : DifferentiableAt ℝ v 0) :
    DifferentiableAt ℝ (fun z => T (u z) (v z)) 0 :=
  (DifferentiableAt.fun_comp' (g := ⇑T) 0 T.differentiableAt hu).clm_apply hv

private theorem monomial_variation (A B : FieldInput →L[ℝ] Rate)
    {C : FieldInput → Coeff} (hc : AnalyticAt ℝ C 0) :
    let a := fun z => rateL2Pair (coefficientMul (C z) (A z)) (B z)
    AnalyticAt ℝ a 0 ∧
    ∀ᶠ z in 𝓝 0, ∀ v : FieldInput,
      fderiv ℝ a z v - fderiv ℝ (fderiv ℝ a) 0 z v =
        rateL2Pair (coefficientMul (C z - C 0) (B v)) (A z) +
        rateL2Pair (coefficientMul (C z - C 0) (A v)) (B z) +
        rateL2Pair (coefficientMul (fderiv ℝ C z v) (A z)) (B z) := by
  intro a
  let P := fun z => coefficientMul (C z) (A z)
  have hp (z) (hz : AnalyticAt ℝ C z) : AnalyticAt ℝ P z :=
    (coefficientMul.analyticAt_bilinear (C z, A z)).comp
      (f := fun p => (C p, A p)) (hz.prod (A.analyticAt z))
  have ha : AnalyticAt ℝ a 0 :=
    (rateL2Pair.analyticAt_bilinear (P 0, B 0)).comp
      (f := fun p => (P p, B p)) ((hp 0 hc).prod (B.analyticAt 0))
  let X := fun v z => coefficientMul (C z) (B v)
  let Y := fun v z => coefficientMul (C z) (A v)
  let D := fun v z => coefficientMul (fderiv ℝ C z v) (A z)
  have eq : ∀ᶠ z in 𝓝 0, ∀ v,
      fderiv ℝ a z v = rateL2Pair (X v z) (A z) + rateL2Pair (Y v z) (B z) +
        rateL2Pair (D v z) (B z) := by
    filter_upwards [hc.eventually_analyticAt] with z hz v
    have hP : fderiv ℝ P z v = Y v z + D v z := by
      have h := fderiv_bilinear_apply coefficientMul (u := C) (v := (A : FieldInput → Rate))
        hz.differentiableAt A.differentiableAt v
      rw [A.fderiv] at h
      exact h
    have h := fderiv_bilinear_apply rateL2Pair (u := P) (v := (B : FieldInput → Rate))
      (hp z hz).differentiableAt B.differentiableAt v
    rw [B.fderiv, hP, map_add, add_apply, ← add_assoc] at h
    exact h.trans (by unfold P; rw [rateL2Pair_coefficientMul])
  refine ⟨ha, ?_⟩
  filter_upwards [eq] with z hz v
  have hX : DifferentiableAt ℝ (X v) 0 :=
    pair_diff coefficientMul hc.differentiableAt (differentiableAt_const _)
  have hY : DifferentiableAt ℝ (Y v) 0 :=
    pair_diff coefficientMul hc.differentiableAt (differentiableAt_const _)
  have hD : DifferentiableAt ℝ (D v) 0 :=
    pair_diff coefficientMul (hc.fderiv.differentiableAt.clm_apply (differentiableAt_const _))
      A.differentiableAt
  have hd {U : FieldInput → Rate} (hU : DifferentiableAt ℝ U 0)
      (T : FieldInput →L[ℝ] Rate) : DifferentiableAt ℝ (fun p => rateL2Pair (U p) (T p)) 0 :=
    pair_diff rateL2Pair hU T.differentiableAt
  have hf {U : FieldInput → Rate} (hU : DifferentiableAt ℝ U 0)
      (T : FieldInput →L[ℝ] Rate) :
      fderiv ℝ (fun p => rateL2Pair (U p) (T p)) 0 z = rateL2Pair (U 0) (T z) := by
    rw [fderiv_bilinear_apply rateL2Pair hU T.differentiableAt, T.fderiv, map_zero, map_zero,
      add_zero]
  have hEq : (fun p => fderiv ℝ a p v) =ᶠ[𝓝 0]
      (fun p => rateL2Pair (X v p) (A p) + rateL2Pair (Y v p) (B p) +
        rateL2Pair (D v p) (B p)) := eq.mono fun _ h => h v
  have hEval : fderiv ℝ (fun p => fderiv ℝ a p v) 0 z = fderiv ℝ (fderiv ℝ a) 0 z v := by
    rw [fderiv_clm_apply ha.fderiv.differentiableAt (differentiableAt_const _)]
    simp
  rw [hz, ← hEval, hEq.fderiv_eq, fderiv_fun_add ((hd hX A).fun_add (hd hY B)) (hd hD B),
    fderiv_fun_add (hd hX A) (hd hY B), add_apply, add_apply, hf hX A, hf hY B, hf hD B]
  simp only [X, Y, D, map_zero, zero_apply, map_sub, sub_apply]
  abel

end QG.Scalar.Laboratory
