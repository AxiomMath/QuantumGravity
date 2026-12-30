import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciPoleNormalization
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciScalarDivergence
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciShiftTangency

/-! The vacuum Ricci equations on the unit sphere of the physical cut. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields Matrix
open QG.Canonical.Null (Bondi)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
open private stereo stereo_norm stereoTangent sphereFactor sphereFactor_pos dneg
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_stereo_pole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_row_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private flatRicci_fixedBlock_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciPoleNormalization
open private flatRicci_sphereFactor_atPole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
open private flatRicci_tensorChart_symm from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorChart
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic

set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- A tangential vector is determined by its two rotated chart components. -/
private theorem flatRicci_screen_zero {p : Four} (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {w : Axis → ℝ}
    (hn : (∑ i : Axis, O (stereo p) i * w i) = 0)
    (h₂ : (∑ i : Axis, O (stereoTangent 2 p) i * w i) = 0)
    (h₃ : (∑ i : Axis, O (stereoTangent 3 p) i * w i) = 0) : w = 0 := by
  let v : Space3 := WithLp.toLp 2 w
  have hi (t : Space3) : ⟪t,v⟫_ℝ = ∑ i : Axis, t i*w i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp only [star_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h := flatRicci_stereoFrame_pair p O v v (by rw [hi,hn])
  change sphereFactor p * ⟪v,v⟫_ℝ =
    ⟪v,O (stereoTangent 2 p)⟫_ℝ * ⟪O (stereoTangent 2 p),v⟫_ℝ +
    ⟪v,O (stereoTangent 3 p)⟫_ℝ * ⟪O (stereoTangent 3 p),v⟫_ℝ at h
  rw [hi (O (stereoTangent 2 p)),hi (O (stereoTangent 3 p)),
    h₂,h₃,mul_zero,mul_zero,add_zero,real_inner_self_eq_norm_sq] at h
  have hv := (mul_eq_zero.mp h).resolve_left (sphereFactor_pos p).ne'
  have hV : v = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hv)
  exact congrArg (WithLp.ofLp (p := 2)) hV

/-- The pointwise intrinsic sphere equations for the physical normalized
Bondi fields, with coordinate factors removed before harmonic projection. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_intrinsicRicciRows
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      Bondi D v.1 →
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
        ContDiffAt ℝ 3 ξ (radialMap D.q a n) ∧ ricciVariation D.g v.1 (radialMap D.q a n) = 0) →
      ∀ r : ℝ, (0,r) ∈ D.patch →
      let ℓ (n : Space3) := flatRicciLapse D v.1 ((0,r),n)
      let B (n : Space3) := flatRicciNormalizedBlock D v.1 ((0,r),n)
      let B₁ (n : Space3) := Matrix.of fun i j =>
        flatRicciCutDerivative (fun z => flatRicciNormalizedBlock D v.1 z i j) ((0,r),n)
      ∀ n : Space3, ‖n‖ = 1 →
      (∀ i : Axis, flatRicciMixedFlux D v.1 r i n + 2*r*flatFaceSpherePartial ℓ i n +
        r^2*flatFaceSphereTensorDiv B₁ i n = 0) ∧
      2*flatRicciTraceDerivative D v.1 r n = 2*ℓ n -
        flatFaceSphereDiv (fun i => flatFaceSpherePartial ℓ i) n +
        flatFaceSphereDiv (flatFaceSphereTensorDiv B) n +
        flatFaceSphereDiv (flatRicciTraceFlux D v.1 r) n := by
  intro D J R A hR hA ξ v hBondi hPhysical r ha ℓ B B₁ n hn
  let a : QuotientPoint := (0,r)
  let p := facePastArealPole 0 r
  obtain ⟨E,hE⟩ := basis_at_direction n hn
  let S := EuclideanSpace.basisFun Axis ℝ
  let O := S.equiv E (Equiv.refl Axis)
  have hN : O (stereo p) = n := by
    rw [flatRicci_stereo_pole]
    have hS : S 0 = axis 0 := by simp [S,axis]
    rw [← hS,show O (S 0) = E 0 from OrthonormalBasis.equiv_apply_basis ..,hE]
  have hN₀ (q : Four) : ‖O (stereo q)‖ = 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using stereo_norm q
  let hMetric := P.vacuum_signedGreen_metricOnPatch hχ hz hR hA (ξ := ξ)
    (fun a ha n hn => (hPhysical a ha n hn).1)
  have hScreen := P.vacuum_normalizedBlock_radialScreen hχ hz v.1 hBondi hMetric a ha
  have hBS (y : Space3) (hy : ‖y‖ = 1) : (B y)ᵀ = B y := (hScreen y hy).1
  have hBTT (y : Space3) (hy : ‖y‖ = 1) : TTproject y (B y) = B y := (hScreen y hy).2.1
  have hB₁S (y : Space3) (hy : ‖y‖ = 1) : (B₁ y)ᵀ = B₁ y := (hScreen y hy).2.2.1
  have hB₁TT (y : Space3) (hy : ‖y‖ = 1) : TTproject y (B₁ y) = B₁ y := (hScreen y hy).2.2.2
  have hLine (y : Space3) : ContDiffAt ℝ 2 (fun y : Space3 => (a,y)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  have hBjoint (y : Space3) (hy : ‖y‖ = 1) (i j : Axis) :
      ContDiffAt ℝ 2 (fun z => flatRicciNormalizedBlock D v.1 z i j) (a,y) :=
    flatRicci_normalizedBlock_contDiffAt D v.1 ha (hMetric a ha y hy).1 i j
  have hB (y : Space3) (hy : ‖y‖ = 1) (i j : Axis) : ContDiffAt ℝ 2 (fun z => B z i j) y :=
    (hBjoint y hy i j).comp y (hLine y)
  have hB₁ (y : Space3) (hy : ‖y‖ = 1) (i j : Axis) : ContDiffAt ℝ 1 (fun z => B₁ z i j) y := by
    have h : ContDiffAt ℝ 1 (flatRicciCutDerivative (fun z => flatRicciNormalizedBlock D v.1 z i j))
        (a,y) := (((hBjoint y hy i j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
    exact h.comp y ((hLine y).of_le (by decide))
  have hL (y : Space3) (hy : ‖y‖ = 1) : ContDiffAt ℝ 2 ℓ y :=
    (flatRicci_row_contDiffAt D v.1 ha (hMetric a ha y hy).1).1.comp
      (g := flatRicciLapse D v.1) (f := fun z => (a,z)) y (hLine y)
  let T := flatRicciTraceFlux D v.1 r
  let Tvec (y : Space3) : Space3 := WithLp.toLp 2 (fun i : Axis => T i y)
  have hDiff' (y : Space3) (hy : ‖y‖ = 1) : DifferentiableAt ℝ Tvec y := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.differentiableAt.comp y
    refine differentiableAt_pi.mpr fun i => ?_
    have hm : ContDiffAt ℝ 2 (flatRicciShift D v.1 i) (a,y) :=
      (flatRicci_row_contDiffAt D v.1 ha (hMetric a ha y hy).1).2.2 i
    have hm₁ : ContDiffAt ℝ 1 (flatRicciCutDerivative (flatRicciShift D v.1 i)) (a,y) :=
      (((hm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const))
    have h₀ := (hm.differentiableAt two_ne_zero).comp y ((hLine y).differentiableAt two_ne_zero)
    have h₁ := (hm₁.differentiableAt one_ne_zero).comp y ((hLine y).differentiableAt two_ne_zero)
    exact (h₁.const_mul r).fun_add (h₀.const_mul 3)
  have hNear (y : Space3) (hy : ‖y‖ = 1) :
      ∀ᶠ s in 𝓝 r, ContDiffAt ℝ 2 v.1 (radialMap D.q (0,s) y) := by
    have h : ∀ᶠ s : ℝ in 𝓝 r, (0,s) ∈ D.patch :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually (D.chart.1.mem_nhds ha)
    exact h.mono fun s hs => (hMetric (0,s) hs y hy).1
  have hRic := P.vacuum_signedGreen_normalizedRicciAtPole hχ hz hR hA hBondi hPhysical O r ha
  let C := flatRicciTensorChart O B
  let C₁ := flatRicciTensorChart O B₁
  let Q := flatRicciMixedFlux D v.1 r
  let W (i : Index) (q : Four) := ∑ k : Axis, O (stereoTangent i q) k*T k (O (stereo q))
  let Y (q : Four) := ℓ (O (stereo q))
  let z := O (stereo p)
  have hqf : (∑ i : Axis, z i * Q i z) = 0 :=
    (flatRicci_shiftFluxes_normal D v.1 (hN₀ p) ha (hNear z (hN₀ p))).1
  have htf : (∑ i : Axis, z i * T i z) = 0 :=
    (flatRicci_shiftFluxes_normal D v.1 (hN₀ p) ha (hNear z (hN₀ p))).2
  have hF := (flatRicci_sphereFactor_atPole 0 r).1
  have hMix := hRic.1
  change ∀ j : Index, j = 2 ∨ j = 3 →
    (∑ i : Axis, O (stereoTangent j p) i * Q i z) + 2*r*d4 Y j p +
      r^2*(d4 (C₁ 2 j) 2 p+d4 (C₁ 3 j) 3 p)/4 = 0 at hMix
  have hTrace := hRic.2
  change 2*flatRicciTraceDerivative D v.1 r z = 2*Y p -
    (d4 (d4 Y 2) 2 p+d4 (d4 Y 3) 3 p)/4 +
    (d4 (d4 (C 2 2) 2) 2 p-d4 (d4 (C 2 2) 3) 3 p+2*d4 (d4 (C 2 3) 2) 3 p)/16 +
    (d4 (W 2) 2 p+d4 (W 3) 3 p)/4 at hTrace
  constructor
  · let g (i : Axis) := flatFaceSpherePartial ℓ i z
    let d (i : Axis) := flatFaceSphereTensorDiv B₁ i z
    let w (i : Axis) := Q i z+2*r*g i+r^2*d i
    have hNw : ∑ i : Axis, z i*w i = 0 := by
      have hg : ∑ i : Axis, z i*g i = 0 := flatRicci_gradient_normal (hN₀ p)
      have hd : ∑ i : Axis, z i*d i = 0 :=
        flatRicci_tensorDiv_normal p O hB₁TT (fun i j => (hB₁ z (hN₀ p) i j).differentiableAt one_ne_zero)
      calc
        _ = (∑ i : Axis, z i*Q i z) + 2*r*(∑ i : Axis, z i*g i) + r^2*(∑ i : Axis, z i*d i) := by
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
        _ = 0 := by rw [hqf,hg,hd]; ring
    have he (j : Index) (hj : j = 2 ∨ j = 3) :
        (∑ i : Axis, O (stereoTangent j p) i*w i) = 0 := by
      have hG : (∑ i : Axis, O (stereoTangent j p) i*g i) = d4 Y j p :=
        flatRicci_gradient_of_stereo p O ((hL z (hN₀ p)).differentiableAt two_ne_zero) j
      have hD := flatRicci_cartesianTensorDiv_of_stereo p O (B := B₁) (hB₁TT z (hN₀ p)) (hB₁S z (hN₀ p))
        (fun i j => (hB₁ z (hN₀ p) i j).differentiableAt one_ne_zero) j hj
      change sphereFactor p * (∑ i : Axis, O (stereoTangent j p) i*d i) =
        d4 (C₁ 2 j) 2 p+d4 (C₁ 3 j) 3 p at hD
      rw [hF] at hD
      have hTang : (∑ i : Axis, O (stereoTangent j p) i*d i) =
          (d4 (C₁ 2 j) 2 p + d4 (C₁ 3 j) 3 p)/4 :=
        (eq_div_iff (by norm_num : (4:ℝ) ≠ 0)).2 (by simpa only [mul_comm] using hD)
      calc
        _ = (∑ i : Axis, O (stereoTangent j p) i*Q i z) +
            2*r*(∑ i : Axis, O (stereoTangent j p) i*g i) +
            r^2*(∑ i : Axis, O (stereoTangent j p) i*d i) := by
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
        _ = 0 := by
          rw [hG,hTang,← mul_div_assoc]
          exact hMix j hj
    have hw := flatRicci_screen_zero O hNw (he 2 (Or.inl rfl)) (he 3 (Or.inr rfl))
    intro i
    have hi := congrFun hw i
    change Q i z+2*r*flatFaceSpherePartial ℓ i z+r^2*flatFaceSphereTensorDiv B₁ i z = 0 at hi
    simpa only [z,hN] using hi
  · have hLap := flatRicci_laplacian_of_stereo p O (fun q => hL _ (hN₀ q))
    change sphereFactor p*flatFaceSphereDiv (fun i => flatFaceSpherePartial ℓ i) z =
      d4 (d4 Y 2) 2 p+d4 (d4 Y 3) 3 p at hLap
    have hTO : ⟪z,Tvec z⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
      simpa only [star_trivial,mul_comm] using htf
    have hShift := flatRicciSphereDiv_of_stereo p O (hDiff' z (hN₀ p)) hTO
    have hShift' : sphereFactor p * flatFaceSphereDiv T z = d4 (W 2) 2 p+d4 (W 3) 3 p := by
      have he (j : Index) : (fun q : Four => ⟪Tvec (O (stereo q)),O (stereoTangent j q)⟫_ℝ) = W j := by
        funext q
        rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
        simp only [star_trivial,W,Tvec]
      change sphereFactor p * flatFaceSphereDiv T z =
        d4 (fun q => ⟪Tvec (O (stereo q)),O (stereoTangent 2 q)⟫_ℝ) 2 p +
        d4 (fun q => ⟪Tvec (O (stereo q)),O (stereoTangent 3 q)⟫_ℝ) 3 p at hShift
      rwa [he,he] at hShift
    have hCD (i j : Index) : ContDiffAt ℝ 2 (C i j) p :=
      flatRicci_fixedBlock_contDiffAt O le_rfl (hB z (hN₀ p)) i j
    have hBD (i : Axis) : DifferentiableAt ℝ (flatFaceSphereTensorDiv B i) z := by
      let U : Set Space3 := {y | ∀ k : Axis, ContDiffAt ℝ 2 (fun y => B y k i) y}
      have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
        Filter.eventually_all.mpr fun k => (hy k).eventually (by simp)
      have hzU : z ∈ U := fun k => hB z (hN₀ p) k i
      exact ((flatFaceSphereDiv_smoothOn hU (k := 1) (fun k y hy => (hy k).contDiffWithinAt)).contDiffAt
        (hU.mem_nhds hzU)).differentiableAt one_ne_zero
    have hDD := flatRicci_doubleDiv_atPole 0 r O hBTT hBS hB hBD hCD
    change 16 * flatFaceSphereDiv (flatFaceSphereTensorDiv B) z =
      d4 (d4 (C 2 2) 2) 2 p + d4 (d4 (C 3 2) 3) 2 p +
        (d4 (d4 (C 2 3) 2) 3 p + d4 (d4 (C 3 3) 3) 3 p) at hDD
    have hSym : C 3 2 = C 2 3 := funext fun q => flatRicci_tensorChart_symm q O (hBS _ (hN₀ q)) 3 2
    have hTr : C 3 3 = fun q => -C 2 2 q := by
      funext q
      have h := flatRicci_tensorChart_trace q O (B := B) (hBTT _ (hN₀ q))
      change C 2 2 q + C 3 3 q = 0 at h
      linarith only [h]
    rw [hSym,hTr,show d4 (fun q => -C 2 2 q) 3 = (fun q => -d4 (C 2 2) 3 q) from
      funext fun q => dneg (C 2 2) 3 q,dneg,QG.Scalar.Geometry.ADM.d4_comm_at (hCD 2 3) 3 2] at hDD
    rw [hF] at hLap hShift'
    have he : 2*flatRicciTraceDerivative D v.1 r z = 2*ℓ z -
        flatFaceSphereDiv (fun i => flatFaceSpherePartial ℓ i) z +
        flatFaceSphereDiv (flatFaceSphereTensorDiv B) z + flatFaceSphereDiv T z := by
      change 2*flatRicciTraceDerivative D v.1 r z = 2*Y p - _ + _ + _
      linear_combination hTrace + hLap/4 - hDD/16 - hShift'/4
    simpa only [z,hN,T] using he

end QG.Scalar.Laboratory
