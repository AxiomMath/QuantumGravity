import QG.Scalar.Measurements.NullFaces.Flux.StationFluxSum
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurrent
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciProjectedConstraints

/-! The integrated screen block against a fixed rim, in the installed tensor modes. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (tangentBlock)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private stationFluxShear stationFluxCut_regular
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularCut
open private stationFlux_radial_modes_bound
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxRadialBound
open private stationFlux_summable_of_finite_abs_bound
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxSum
open private matrixEntryCLM from QG.Scalar.Measurements.Area.Focusing.AreaFocusingReadCommutation

attribute [local instance] stationFluxSumSpeciesCountable stationFluxSumCountable

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {τ b : ℝ} {χ : Test} {θ : Param} {z : Label}

private theorem flatKomarBlock_regular
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ V : SeedMasterMove P hχ hz (A-R),
      let v := movePoints D.g D.field (A-R) V.ξ
      ∀ r ∈ Ioc 0 D.rim,
        let T := tangentBlock D v.1 (0,r)
        (∀ i j, Continuous (fun n : Angle => T n.val i j)) ∧
        (∀ n : Angle, FocusingTensorFiber n (T n.val)) := by
  intro D J R A hR hA V v r hr T
  have h := stationFluxCut_regular P hχ hz hR hA V.gauge V.bondi r (D.chart.2.1 hr)
  have hCont : Continuous (fun n : Angle => T n.val) := by
    apply continuous_iff_continuousAt.mpr
    intro n
    have hi : ContinuousAt (fun n : Angle => (r,n.val)) n :=
      (continuous_const.prodMk continuous_subtype_val).continuousAt
    exact (h n).2.1.continuousAt.comp (f := fun y : Angle => (r,y.val)) (x := n) hi
  exact ⟨fun i j => (matrixEntryCLM i j).continuous.comp hCont,fun n => (h n).2.2⟩

/-- At a positive cut the solid pairing with the fixed rim has no scalar component.
The two radii in the normalization need not agree. -/
private theorem flatKomarBlock_hasSum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source},
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
      let u := movePoints D.g D.field (Au-Ru) U.ξ
      let v := movePoints D.g D.field (Av-Rv) V.ξ
      let R := D.rim
      ∀ r ∈ Ioc 0 R,
      let C := ∫ n : Angle, dot3 (seedSphereBlock D v.1 ((0,r),n.val))
        (tangentBlock D u.1 (0,R) n.val) ∂solid
      HasSum (fun j => if j.type = .scalar then 0 else
        stationFluxMode D u j R * stationFluxMode D v j r) (r * C / (2*c.gamma*R)) := by
  intro D Ju Ru Au Jv Rv Av hRu hAu hRv hAv U V u v R r hr C
  obtain ⟨hu,hU⟩ := flatKomarBlock_regular P hχ hz hRu hAu U R ⟨P.rim_pos,le_rfl⟩
  obtain ⟨hv,hV⟩ := flatKomarBlock_regular P hχ hz hRv hAv V r hr
  let A := tangentBlock D u.1 (0,R)
  let B := tangentBlock D v.1 (0,r)
  have hp := stationFluxAngularRead_hasSum 0 0 B A continuous_const continuous_const hv hu hV hU
  simp only [Pi.zero_apply, zero_mul, zero_add] at hp
  have hC : C = (r^2)⁻¹ * (∫ n : Angle, dot3 (B n.val) (A n.val) ∂solid) := by
    simp only [C,seedSphereBlock,QG.Geometry.dot3_scale,integral_const_mul,A,B]
  have hR : 0 < R := P.rim_pos
  have hg := QG.Geometry.gamma_pos c
  have hNorm : r*C/(2*c.gamma*R) =
      (∫ n : Angle, dot3 (B n.val) (A n.val) ∂solid) / ((c.kappa*r)*(c.kappa*R)) := by
    rw [hC,show (c.kappa*r)*(c.kappa*R) = c.kappa^2*r*R by ring,QG.Geometry.kappa_sq]
    field_simp [hr.1.ne']
  rw [hNorm]
  refine (hp.div_const ((c.kappa*r)*(c.kappa*R))).congr_fun fun j => ?_
  by_cases hj : j.type = .scalar
  · simp [stationFluxAngularRead,hj,readScalar]
  · simp only [stationFluxAngularRead,stationFluxMode,hj,ite_false,A,B]
    rw [← div_mul_div_comm,mul_comm]

/-- The solid contraction supplies both terms of the Volterra endpoint.
Absolute summability on the full radial interval justifies integration through the vertex. -/
theorem SeedDiamondRawInputs.stationProbeTensor
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source},
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
      let u := movePoints D.g D.field (Au-Ru) U.ξ
      let v := movePoints D.g D.field (Av-Rv) V.ξ
      let R := D.rim
      let C := stationProbeBlock D u v
      HasSum (fun j => if j.type = .scalar then 0 else
        stationFluxMode D u j R * tensorT (stationFluxMode D v j) R)
        ((R^2*C R - 2 * ∫ r in Ioc 0 R, r*C r) / (2*R^2) / c.gamma) := by
  intro D Ju Ru Au Jv Rv Av hRu hAu hRv hAv U V u v R C
  let S := stationFluxMode D u
  let T := stationFluxMode D v
  let F (j : ModeIndex) (r : ℝ) := if j.type = .scalar then 0 else S j R * T j r
  let Q (r : ℝ) := r*C r/(2*c.gamma*R)
  have hR : 0 < R := P.rim_pos
  have hRim : R ∈ Ioc 0 R := ⟨hR,le_rfl⟩
  obtain ⟨_,M,_,hM⟩ := stationFlux_radial_modes_bound P hχ hz hRu hAu U.gauge U.bondi
  obtain ⟨hT,K,_,hK⟩ := stationFlux_radial_modes_bound P hχ hz hRv hAv V.gauge V.bondi
  have hMeas (j : ModeIndex) : AEStronglyMeasurable (F j) (volume.restrict (Ioc 0 R)) := by
    by_cases hj : j.type = .scalar
    · simp only [F,hj,ite_true]
      exact aestronglyMeasurable_const
    · simp only [F,hj,ite_false]
      exact ((hT j).aestronglyMeasurable measurableSet_Ioc).const_mul _
  have hBound (s : Finset ModeIndex) (r : ℝ) (hr : r ∈ Ioc 0 R) :
      ∑ j ∈ s, ‖F j r‖ ≤ M+K := by
    refine (Finset.sum_le_sum (s := s) (g := fun j => (S j R)^2+(T j r)^2)
      (fun j _ => ?_)).trans ?_
    · by_cases hj : j.type = .scalar
      · simp only [F,hj,ite_true,norm_zero]
        positivity
      · simp only [F,hj,ite_false,Real.norm_eq_abs]
        rw [abs_le]
        constructor <;> nlinarith only [sq_nonneg (S j R+T j r),sq_nonneg (S j R-T j r),
          sq_nonneg (S j R),sq_nonneg (T j r)]
    · rw [Finset.sum_add_distrib]
      exact add_le_add (hM s R hRim).1 (hK s r hr).1
  have hPair (r : ℝ) (hr : r ∈ Ioc 0 R) : HasSum (fun j => F j r) (Q r) :=
    flatKomarBlock_hasSum P hχ hz hRu hAu hRv hAv U V r hr
  obtain ⟨_,_,hs,_⟩ := stationFlux_summable_of_finite_abs_bound hR (M+K) hMeas hBound hPair
  have hEq : (R^2*C R - 2 * ∫ r in Ioc 0 R, r*C r) / (2*R^2) / c.gamma =
      Q R - 2/R*(∫ r in Ioc 0 R, Q r) := by
    simp only [Q,integral_div]
    field_simp [(QG.Geometry.gamma_pos c).ne',hR.ne']
  rw [hEq]
  refine ((hPair R hRim).sub (hs.mul_left (2/R))).congr_fun fun j => ?_
  by_cases hj : j.type = .scalar
  · simp [F,hj]
  · simp only [F,hj,ite_false,S,T,tensorT,integral_const_mul,
      intervalIntegral.integral_of_le hR.le]
    ring

/-- The original vacuum endpoint with the normalized flat block. -/
theorem SeedDiamondRawInputs.signedGreen_flatKomarModes {shape : ℝ}
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source},
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
      let u := movePoints D.g D.field (Au-Ru) U.ξ
      let v := movePoints D.g D.field (Av-Rv) V.ξ
      let R := D.rim
      let C (r : ℝ) := ∫ n : Angle, dot3 (flatRicciNormalizedBlock D v.1 ((0,r),n.val))
        (tangentBlock D u.1 (0,R) n.val) ∂solid
      HasSum (fun j => if j.type = .scalar then 0 else
        stationFluxMode D u j R * tensorT (stationFluxMode D v j) R)
        ((R^2*C R - 2 * ∫ r in Ioc 0 R, r*C r) / (2*R^2) / c.gamma) :=
  P.stationProbeTensor hχ hz

end QG.Scalar.Laboratory
