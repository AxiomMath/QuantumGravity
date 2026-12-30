import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciAngularChart
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic

/-! The first angular divergence in an orthonormal screen. -/

noncomputable section

open QG.ScalarModel hiding angularPair
open Matrix
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private stereo stereo_smooth stereoTangent stereoTangent_inner angularPair stereoTangent_orth stereo_norm
  sphereFactor sphereFactor_pos dconst
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_trace_changeBasis from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- For a tangential vector the angular divergence is the trace of its
differential over the two orthonormal screen directions. -/
theorem flatRicciSphereDiv_of_basis {v : Space3 → Space3} {n : Space3}
    (E : OrthonormalBasis Axis ℝ Space3) (hE : E 0 = n)
    (hv : DifferentiableAt ℝ v n) (hvn : ⟪n,v n⟫_ℝ = 0) :
    flatFaceSphereDiv (fun i y => v y i) n =
      ⟪fderiv ℝ v n (E 1),E 1⟫_ℝ + ⟪fderiv ℝ v n (E 2),E 2⟫_ℝ := by
  let S := ContinuousLinearMap.id ℝ Space3 - (innerSL ℝ n).smulRight n
  let V := (fderiv ℝ v n).comp S
  let B : Space3 →ₗ[ℝ] Space3 →L[ℝ] ℝ :=
    ((innerSL ℝ).comp V).toLinearMap
  have hS (w : Space3) : S w = w - ⟪n,w⟫_ℝ • n := rfl
  have hV (i : Axis) : V (axis i) = fderiv ℝ v n (screenAxis n i) := by
    rw [ContinuousLinearMap.comp_apply,hS,screenAxis]
    simp [axis,EuclideanSpace.inner_single_right]
  have hEntry (i : Axis) :
      flatFaceSpherePartial (fun y => v y i) i n = B (axis i) (axis i) := by
    rw [flatFaceSpherePartial_apply_screen]
    have hF := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp n hv.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => v y i) n =
      (EuclideanSpace.proj i).comp (fderiv ℝ v n) at hF
    rw [hF,ContinuousLinearMap.comp_apply]
    change (fderiv ℝ v n (screenAxis n i)) i = ⟪V (axis i),axis i⟫_ℝ
    rw [hV]
    simp [axis,EuclideanSpace.inner_single_right]
  have hNormal : (∑ i : Axis, n i * v n i) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at hvn
    simpa only [star_trivial,mul_comm] using hvn
  have hSS : ∀ i : Axis, S (E i) = if i = 0 then 0 else E i := by
    intro i
    rw [hS,← hE]
    have hInner := E.orthonormal.inner_eq_zero (i := 0) (j := i)
    by_cases hi : i = 0
    · subst i
      rw [real_inner_self_eq_norm_sq,E.orthonormal.1 0]
      norm_num
    · rw [ite_eq_right hi,hInner (Ne.symm hi),zero_smul,sub_zero]
  have hSum := flatRicci_trace_changeBasis B E
  rw [flatFaceSphereDiv,hNormal,mul_zero,sub_zero]
  simp_rw [hEntry]
  rw [hSum,Fin.sum_univ_three]
  change ⟪V (E 0),E 0⟫_ℝ + ⟪V (E 1),E 1⟫_ℝ + ⟪V (E 2),E 2⟫_ℝ = _
  simp [V,hSS]

/-- The tangential component of the differentiated stereographic screen
is determined by the first jet of the round metric in the chart. -/
theorem flatRicci_stereoTangent_connection (p : Four) (i j k : Index) :
    2*⟪fderiv ℝ (stereoTangent j) p (unit4 i),stereoTangent k p⟫_ℝ =
      d4 (fun q => angularPair q j k) i p + d4 (fun q => angularPair q i k) j p -
        d4 (fun q => angularPair q i j) k p := by
  have hS : ContDiffAt ℝ 2 stereo p := stereo_smooth.contDiffAt.of_le (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ stereo) p :=
    (hS.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hT (j : Index) : DifferentiableAt ℝ (stereoTangent j) p :=
    hD.clm_apply (differentiableAt_const _)
  have hSym (i j : Index) :
      fderiv ℝ (stereoTangent j) p (unit4 i) = fderiv ℝ (stereoTangent i) p (unit4 j) := by
    have hEval (a b : Index) :
        fderiv ℝ (stereoTangent a) p (unit4 b) =
          fderiv ℝ (fderiv ℝ stereo) p (unit4 b) (unit4 a) := by
      let L := ContinuousLinearMap.apply ℝ Space3 (unit4 a)
      change fderiv ℝ (L ∘ fderiv ℝ stereo) p (unit4 b) = _
      rw [(L.hasFDerivAt.comp p hD.hasFDerivAt).fderiv]
      rfl
    rw [hEval,hEval]
    exact hS.isSymmSndFDerivAt (by norm_num) _ _
  have hMetric (a b d : Index) : d4 (fun q => angularPair q b d) a p =
      ⟪fderiv ℝ (stereoTangent b) p (unit4 a),stereoTangent d p⟫_ℝ +
        ⟪stereoTangent b p,fderiv ℝ (stereoTangent d) p (unit4 a)⟫_ℝ := by
    rw [show (fun q => angularPair q b d) =
      (fun q => ⟪stereoTangent b q,stereoTangent d q⟫_ℝ) from
        funext fun q => (stereoTangent_inner q b d).symm]
    exact (fderiv_inner_apply ℝ (hT b) (hT d) (unit4 a)).trans (add_comm _ _)
  rw [hMetric,hMetric,hMetric,hSym j i,hSym i k,hSym j k]
  rw [real_inner_comm (stereoTangent j p) (fderiv ℝ (stereoTangent i) p (unit4 k))]
  ring

/-- A rotated stereographic frame, normalized to an orthonormal basis
whose first vector is the sphere normal. -/
private theorem flatRicci_stereoBasis (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    ∃ E : OrthonormalBasis Axis ℝ Space3,
      E 0 = O (stereo p) ∧
      E 1 = (Real.sqrt (sphereFactor p))⁻¹ • O (stereoTangent 2 p) ∧
      E 2 = (Real.sqrt (sphereFactor p))⁻¹ • O (stereoTangent 3 p) := by
  let n := O (stereo p)
  let t := O (stereoTangent 2 p)
  let u := O (stereoTangent 3 p)
  let s := Real.sqrt (sphereFactor p)
  have hs : 0 < s := Real.sqrt_pos.2 (sphereFactor_pos p)
  have hss : s^2 = sphereFactor p := Real.sq_sqrt (sphereFactor_pos p).le
  have hn : ‖n‖ = 1 := by simpa [n] using stereo_norm p
  have hnt : ⟪n,t⟫_ℝ = 0 := by rw [show ⟪n,t⟫_ℝ = _ from O.inner_map_map _ _,stereoTangent_orth]
  have hnu : ⟪n,u⟫_ℝ = 0 := by rw [show ⟪n,u⟫_ℝ = _ from O.inner_map_map _ _,stereoTangent_orth]
  have htu : ⟪t,u⟫_ℝ = 0 := by
    rw [show ⟪t,u⟫_ℝ = _ from O.inner_map_map _ _,stereoTangent_inner]
    norm_num [angularPair]
  have ht : ‖t‖ = s := by
    have hh : ⟪t,t⟫_ℝ = s^2 := by
      rw [show ⟪t,t⟫_ℝ = _ from O.inner_map_map _ _,stereoTangent_inner,hss]
      norm_num [angularPair]
    rw [real_inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) hs.le).mp hh
  have hu : ‖u‖ = s := by
    have hh : ⟪u,u⟫_ℝ = s^2 := by
      rw [show ⟪u,u⟫_ℝ = _ from O.inner_map_map _ _,stereoTangent_inner,hss]
      norm_num [angularPair]
    rw [real_inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) hs.le).mp hh
  let w : Axis → Space3 := ![n,s⁻¹ • t,s⁻¹ • u]
  have hw : Orthonormal ℝ w := by
    have htn : ⟪t,n⟫_ℝ = 0 := (real_inner_comm n t).trans hnt
    have hun : ⟪u,n⟫_ℝ = 0 := (real_inner_comm n u).trans hnu
    have hut : ⟪u,t⟫_ℝ = 0 := (real_inner_comm t u).trans htu
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [w,real_inner_smul_left,real_inner_smul_right,hnt,hnu,htu,htn,hun,hut,
        hn,norm_smul,Real.norm_eq_abs,abs_of_pos hs,ht,hu,hs.ne']
  have hcard : Fintype.card Axis = Module.finrank ℝ Space3 := by simp [Space3]
  let E := OrthonormalBasis.mk hw (hw.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hE : ⇑E = w := OrthonormalBasis.coe_mk ..
  exact ⟨E,congrFun hE 0,congrFun hE 1,congrFun hE 2⟩

/-- Divergence in the stereographic chart of a tangential spatial field.
The tangential trace of the differentiated frame cancels in two angular
dimensions, leaving only first derivatives of its covector components. -/
theorem flatRicciSphereDiv_of_stereo (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {v : Space3 → Space3}
    (hv : DifferentiableAt ℝ v (O (stereo p)))
    (hvn : ⟪O (stereo p),v (O (stereo p))⟫_ℝ = 0) :
    let W (j : Index) (q : Four) := ⟪v (O (stereo q)),O (stereoTangent j q)⟫_ℝ
    sphereFactor p * flatFaceSphereDiv (fun i n => v n i) (O (stereo p)) =
      d4 (W 2) 2 p + d4 (W 3) 3 p := by
  intro W
  let n := O (stereo p)
  let t (j : Index) := O (stereoTangent j p)
  let K (j : Index) := fderiv ℝ (stereoTangent j) p (unit4 j)
  let L := O.toLinearIsometry.toContinuousLinearMap
  let s := Real.sqrt (sphereFactor p)
  have hs : 0 < s := Real.sqrt_pos.2 (sphereFactor_pos p)
  have hss : s^2 = sphereFactor p := Real.sq_sqrt (sphereFactor_pos p).le
  obtain ⟨E,hE₀,hE₁,hE₂⟩ := flatRicci_stereoBasis p O
  have hD := flatRicciSphereDiv_of_basis E hE₀ hv hvn
  rw [hE₁,hE₂] at hD
  change _ = ⟪fderiv ℝ v n (s⁻¹ • t 2),s⁻¹ • t 2⟫_ℝ +
    ⟪fderiv ℝ v n (s⁻¹ • t 3),s⁻¹ • t 3⟫_ℝ at hD
  have hRead (j : Index) :
      d4 (W j) j p = ⟪fderiv ℝ v n (t j),t j⟫_ℝ + ⟪v n,O (K j)⟫_ℝ := by
    have hS : DifferentiableAt ℝ stereo p := stereo_smooth.differentiable (by norm_num) p
    have hT : DifferentiableAt ℝ (stereoTangent j) p :=
      ((stereo_smooth.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).differentiable
        (by norm_num) p
    have h₁ := (hv.hasFDerivAt.comp p (L.hasFDerivAt.comp p hS.hasFDerivAt))
    have h₂ := L.hasFDerivAt.comp p hT.hasFDerivAt
    have hInner := fderiv_inner_apply ℝ h₁.differentiableAt h₂.differentiableAt (unit4 j)
    change fderiv ℝ (W j) p (unit4 j) = _ at hInner
    exact hInner.trans (by rw [h₁.fderiv,h₂.fderiv,add_comm]; rfl)
  have hFrame (j : Index) (hj : j = 2 ∨ j = 3) :
      ⟪K 2 + K 3,stereoTangent j p⟫_ℝ = 0 := by
    have h2 := flatRicci_stereoTangent_connection p 2 2 j
    have h3 := flatRicci_stereoTangent_connection p 3 3 j
    rw [inner_add_left]
    rcases hj with rfl | rfl <;> simp only [angularPair] at h2 h3 <;>
      norm_num [dconst] at h2 h3 <;> linarith
  have hZero : ⟪v n,O (K 2)⟫_ℝ + ⟪v n,O (K 3)⟫_ℝ = 0 := by
    rw [← inner_add_right, ← map_add]
    let u := O (K 2 + K 3)
    change ⟪v n,u⟫_ℝ = 0
    rw [← E.sum_repr' (v n),Fin.sum_univ_three,inner_add_left,inner_add_left]
    have hn₀ : ⟪O (stereo p),v n⟫_ℝ = 0 := hvn
    simp only [real_inner_smul_left,hE₀,hE₁,hE₂,hn₀,zero_mul,zero_add]
    have hT (i : Index) (hi : i = 2 ∨ i = 3) : ⟪O (stereoTangent i p),u⟫_ℝ = 0 := by
      dsimp only [u]
      rw [O.inner_map_map,real_inner_comm,hFrame i hi]
    simp only [hT 2 (Or.inl rfl),hT 3 (Or.inr rfl),mul_zero,add_zero]
  rw [← hss,hD,hRead,hRead]
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
  field_simp [hs.ne']
  ring_nf at hZero ⊢
  linarith

/-- Inner products with a tangential vector can be reconstructed from the
two conformal frame components. -/
theorem flatRicci_stereoFrame_pair (p : Four) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (v w : Space3) (hv : ⟪O (stereo p),v⟫_ℝ = 0) :
    let t (i : Index) := O (stereoTangent i p)
    sphereFactor p * ⟪v,w⟫_ℝ = ⟪v,t 2⟫_ℝ * ⟪t 2,w⟫_ℝ +
      ⟪v,t 3⟫_ℝ * ⟪t 3,w⟫_ℝ := by
  intro t
  let s := Real.sqrt (sphereFactor p)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (sphereFactor_pos p)).ne'
  have hss : s^2 = sphereFactor p := Real.sq_sqrt (sphereFactor_pos p).le
  obtain ⟨E,hE₀,hE₁,hE₂⟩ := flatRicci_stereoBasis p O
  change E 1 = s⁻¹ • t 2 at hE₁
  change E 2 = s⁻¹ • t 3 at hE₂
  have h : ⟪v,w⟫_ℝ = ∑ i : Axis, ⟪E i,v⟫_ℝ * ⟪E i,w⟫_ℝ := by
    conv_lhs => rw [← E.sum_repr' v]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  rw [Fin.sum_univ_three,hE₀,hE₁,hE₂,hv,zero_mul,zero_add] at h
  rw [← hss,h]
  simp only [real_inner_smul_left]
  rw [real_inner_comm v (t 2),real_inner_comm v (t 3)]
  field_simp [hs]

end QG.Scalar.Laboratory
