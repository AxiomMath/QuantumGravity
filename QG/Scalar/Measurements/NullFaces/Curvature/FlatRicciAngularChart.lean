import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation

/-! The stereographic screen and its first derivative at a rotated pole. -/

noncomputable section

open QG.ScalarModel Matrix
open QG.ScalarModel.Null (Completion Seed QuotientPoint polarFrame radialMap)
open QG.Canonical.Null (Bondi tangentBlock)
open QG.Scalar.Geometry.Gauge (coordinate d4_mul pullMetric pullMetric_eq)
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private pole_coords stereographicDenominator den_diff den_pos den_d4 dcoord
  stereoNum stereoNumD stereoNum_smooth stereoTangent stereoTangent_apply dconst dadd ddiv dpow2 stereo_smooth
  base coord_unit stereo stereoTangent_orth
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_screen flatRicci_screen_apply flatRicci_chart flatRicci_chart_point
  flatRicci_directions flatRicci_tangent_zero SeedDiamondRawInputs.flatRicci_chart_derivative
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatFaceClockVector flatFaceRadialVector from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments
open private metricPair_scale_left metricPair_scale_right from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private flatFaceMetricBilinear flatFaceMetricBilinear_apply flatFaceAxisExpansion
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private project_as_rank_one project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private metricPair_comm_of_symmetric from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation
open private d4_sub' d4_neg' from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The two nonzero chart tangent vectors are twice the Euclidean
screen axes. The other directions fix the angular point. -/
theorem flatRicci_stereoTangent_atPole (u r : ℝ) (j : Index) :
    stereoTangent j (facePastArealPole u r) =
      if j = 2 then (2 : ℝ) • axis 1 else if j = 3 then (2 : ℝ) • axis 2 else 0 := by
  obtain ⟨_,_,hx,hy⟩ := pole_coords u r
  ext a
  fin_cases j <;> fin_cases a <;>
    norm_num [stereoTangent_apply,stereoNum,stereoNumD,stereographicDenominator,
      hx,hy,axis,EuclideanSpace.single,PiLp.single_apply,PiLp.smul_apply,smul_eq_mul]

/-- The derivative of the angular frame at the pole is normal. Its only
nonzero terms are the two diagonal angular derivatives. -/
theorem flatRicci_stereoTangent_derivative_atPole (u r : ℝ) (i j : Index) :
    let p := facePastArealPole u r
    fderiv ℝ (stereoTangent j) p (unit4 i) =
      if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then (-4 : ℝ) • axis 0 else 0 := by
  intro p
  obtain ⟨_,_,hx,hy⟩ := pole_coords u r
  have hX : coordinate 2 p = 0 := hx
  have hY : coordinate 3 p = 0 := hy
  let D := stereographicDenominator
  let dx : ℝ := if (2 : Index) = j then 1 else 0
  let dy : ℝ := if (3 : Index) = j then 1 else 0
  let E (q : Four) := 2 * coordinate 2 q * dx + 2 * coordinate 3 q * dy
  have hD : D p = 1 := by simp [D,stereographicDenominator,hX,hY]
  have hE : E p = 0 := by dsimp only [E]; rw [hX,hY]; ring
  have hD' : d4 D i p = 0 := by rw [show D = stereographicDenominator from rfl,den_d4,hX,hY]; ring
  let a₂ : ℝ := if (2 : Index) = i then 1 else 0
  let a₃ : ℝ := if (3 : Index) = i then 1 else 0
  have hX' : d4 (coordinate 2) i p = a₂ := dcoord 2 i p
  have hY' : d4 (coordinate 3) i p = a₃ := dcoord 3 i p
  have hX₂ : DifferentiableAt ℝ (fun q : Four => (2 : ℝ) * coordinate 2 q) p :=
    (coordinate 2).differentiableAt.const_mul _
  have hY₂ : DifferentiableAt ℝ (fun q : Four => (2 : ℝ) * coordinate 3 q) p :=
    (coordinate 3).differentiableAt.const_mul _
  have hC (s : ℝ) : DifferentiableAt ℝ (fun _ : Four => s) p := differentiableAt_const _
  have hEx : DifferentiableAt ℝ (fun q => 2 * coordinate 2 q * dx) p := hX₂.mul_const _
  have hEy : DifferentiableAt ℝ (fun q => 2 * coordinate 3 q * dy) p := hY₂.mul_const _
  have hEd : DifferentiableAt ℝ E p := hEx.add hEy
  have hEd' : d4 E i p = 2 * a₂ * dx + 2 * a₃ * dy := by
    unfold E
    rw [dadd hEx hEy,d4_mul hX₂ (hC dx),d4_mul hY₂ (hC dy),
      d4_mul (hC 2) (coordinate 2).differentiableAt,d4_mul (hC 2) (coordinate 3).differentiableAt]
    simp only [dconst,hX',hY',zero_mul,mul_zero,zero_add,add_zero]
  have hNumD (a : Axis) : DifferentiableAt ℝ (fun q => stereoNumD a.castSucc j q) p := by
    fin_cases a
    · exact hEd.neg
    · exact hC _
    · exact hC _
  have hNumD' (a : Axis) : d4 (fun q => stereoNumD a.castSucc j q) i p =
      if a = 0 then -(2 * a₂ * dx + 2 * a₃ * dy) else 0 := by
    fin_cases a
    · change d4 (fun q => -E q) i p = _
      simp [d4_neg',hEd']
    · change d4 (fun _ => 2 * dx) i p = _
      simp [dconst]
    · change d4 (fun _ => 2 * dy) i p = _
      simp [dconst]
  have hTS (a : Axis) :
      (fun q => stereoTangent j q a) =
      (fun q => (stereoNumD a.castSucc j q * D q - stereoNum a q * E q)/(D q)^2) :=
    funext fun q => stereoTangent_apply q a j
  have hP (a : Axis) : DifferentiableAt ℝ (fun q => stereoNum a q) p :=
    (stereoNum_smooth a).differentiable (by norm_num) p
  have hDd : DifferentiableAt ℝ D p := den_diff p
  have hd (a : Axis) : d4 (fun q => stereoTangent j q a) i p =
      (if a = 0 then -(2 * a₂ * dx + 2 * a₃ * dy) else 0) -
      stereoNum a p * (2 * a₂ * dx + 2 * a₃ * dy) := by
    have hF : DifferentiableAt ℝ (fun q => stereoNumD a.castSucc j q * D q) p := (hNumD a).fun_mul hDd
    have hG : DifferentiableAt ℝ (fun q => stereoNum a q * E q) p := (hP a).fun_mul hEd
    have hN : DifferentiableAt ℝ (fun q => stereoNumD a.castSucc j q * D q - stereoNum a q * E q) p :=
      hF.fun_sub hG
    have hDen : DifferentiableAt ℝ (fun q => (D q)^2) p := hDd.fun_pow 2
    rw [hTS,ddiv hN hDen (pow_ne_zero 2 (den_pos p).ne'),d4_sub' hF hG,
      d4_mul (hNumD a) hDd,d4_mul (hP a) hEd,dpow2 hDd,hD,hE,hD',hNumD',hEd']
    ring
  have hT : DifferentiableAt ℝ (stereoTangent j) p :=
    ((stereo_smooth.fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiff_const).differentiable (by norm_num) p
  ext a
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp p hT.hasFDerivAt).fderiv
  change (fderiv ℝ (fun q => stereoTangent j q a) p) =
      (EuclideanSpace.proj a).comp (fderiv ℝ (stereoTangent j) p) at hproj
  have hcomp : d4 (fun q => stereoTangent j q a) i p =
      (fderiv ℝ (stereoTangent j) p (unit4 i)) a := by rw [d4,hproj]; rfl
  rw [← hcomp,hd]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [stereoNum,hX,hY,a₂,a₃,dx,dy,axis,EuclideanSpace.single,PiLp.single_apply,
      PiLp.smul_apply,smul_eq_mul]

/-- The physical angular metric variation is fixed by the trace-free
screen projection on each unit direction in the vacuum Bondi patch. -/
theorem SeedDiamondRawInputs.vacuum_bondi_tangentBlock_tt
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) (v : Metric4) :
    let D := P.realize hχ hz
    ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
      (v (radialMap D.q a n)).IsSymm → Bondi D v →
      TTproject n (tangentBlock D v a n) = tangentBlock D v a n := by
  intro D a ha n hn hSym hBondi
  let B := tangentBlock D v a n
  let M := v (radialMap D.q a n)
  let w := fun i : Axis => n i
  let F := flatRicci_screen a.2 n
  have hF (i : Axis) : polarFrame D.q a n 0 (axis i) = F (axis i) := by
    rw [P.vacuum_patch_frame hχ hz _ ha,flatRicci_screen_apply]
    simp
  have hB (i j : Axis) : B i j = metricPair M (F (axis i)) (F (axis j)) := by
    simp only [B,tangentBlock,Matrix.of_apply,hF,M]
  have hBv : B *ᵥ w = 0 := by
    ext i
    let l := (flatFaceMetricBilinear M (F (axis i))).comp F
    have hTerm (j : Axis) : B i j * w j = l (w j • axis j) := by
      rw [hB,map_smul]
      simp only [l, ContinuousLinearMap.comp_apply, flatFaceMetricBilinear_apply,smul_eq_mul,mul_comm]
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp only [hTerm, ← map_sum]
    change l (∑ j : Axis, n j • axis j) = 0
    rw [flatFaceAxisExpansion]
    have hFn : F n = 0 := by
      rw [flatRicci_screen_apply,real_inner_self_eq_norm_sq,hn]
      norm_num
    simp [l,hFn]
  have hBB : Bᵀ = B := by
    ext i j
    rw [transpose_apply,hB,hB,metricPair_comm_of_symmetric hSym]
  have hvB : w ᵥ* B = 0 := by rw [← Matrix.mulVec_transpose,hBB,hBv]
  have hPB : Project n * B = B := by
    rw [project_as_rank_one n hn, sub_mul, one_mul, vecMulVec_mul]
    change B - vecMulVec w (w ᵥ* B) = B
    rw [hvB]
    simp
  have hBP : B * Project n = B := by
    rw [← project_transpose n hn, ← hBB, ← transpose_mul]
    exact congrArg Matrix.transpose hPB
  have hTrace : B.trace = 0 := (hBondi a ha n hn).2.2
  change TTproject n B = B
  simp [TTproject,hPB,hBP,hTrace]

/-- Chain rule for radial and angular differentiation of a scalar read
pulled back from the cut variables. -/
theorem flatRicci_d4_cutRead (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four}
    {f : QuotientPoint × Space3 → ℝ}
    (hf : DifferentiableAt ℝ f (base p,O (stereo p))) (i : Index) :
    d4 (fun q => f (base q,O (stereo q))) i p =
      fderiv ℝ f (base p,O (stereo p)) (flatRicci_directions i,O (stereoTangent i p)) := by
  let B := (coordinate 0).prod (coordinate 1)
  let U := O.toLinearIsometry.toContinuousLinearMap
  let D := fderiv ℝ stereo p
  have hs : HasFDerivAt stereo D p :=
    (stereo_smooth.differentiable (by norm_num) p).hasFDerivAt
  have hmap : HasFDerivAt (fun q => (base q,O (stereo q))) (B.prod (U.comp D)) p :=
    B.hasFDerivAt.prodMk (U.hasFDerivAt.comp p hs)
  have h := (hf.hasFDerivAt.comp p hmap).fderiv
  change fderiv ℝ (f ∘ fun q => (base q,O (stereo q))) p (unit4 i) = _
  rw [h]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
  have hB : B (unit4 i) = flatRicci_directions i := by
    change (coordinate 0 (unit4 i),coordinate 1 (unit4 i)) = _
    rw [coord_unit,coord_unit]
    fin_cases i <;> rfl
  rw [hB]
  rfl

/-- In the polar chart each physical angular leg contributes one power
of the radius. The screen pairings use the unscaled unit-sphere vectors. -/
theorem SeedDiamondRawInputs.vacuum_polarChart_cutReads
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (v : Metric4) (O : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four} :
    let D := P.realize hχ hz
    base p ∈ D.patch →
      let a := base p
      let n := O (stereo p)
      let t (i : Index) := O (stereoTangent i p)
      let K := pullMetric (flatRicci_chart D.q O) v p
      let M := v (radialMap D.q a n)
      let F := flatRicci_screen 1 n
      K 0 0 = metricPair M flatFaceClockVector flatFaceClockVector ∧
      K 0 1 = metricPair M flatFaceClockVector (flatFaceRadialVector n) ∧
      (∀ i, i = 2 ∨ i = 3 → K 0 i = a.2 * metricPair M flatFaceClockVector (F (t i))) ∧
      (∀ i j, i = 2 ∨ i = 3 → j = 2 ∨ j = 3 →
        K i j = a.2^2 * metricPair M (F (t i)) (F (t j))) := by
  intro D hp a n t K M F
  let Z := flatRicci_chart D.q O
  have hClockRad (i : Index) (hi : i = 0 ∨ i = 1) :
      fderiv ℝ Z p (unit4 i) =
        (- (flatRicci_directions i).1 - (flatRicci_directions i).2,
          (flatRicci_directions i).2 • n) := by
    dsimp only [Z]
    rw [SeedDiamondRawInputs.flatRicci_chart_derivative P hχ hz O hp i,
      flatRicci_tangent_zero p i hi, map_zero,P.vacuum_patch_frame hχ hz _ hp]
    simp [n]
  have hClock : fderiv ℝ Z p (unit4 0) = flatFaceClockVector := by
    rw [hClockRad 0 (Or.inl rfl)]
    simp [flatRicci_directions,flatFaceClockVector]
  have hRad : fderiv ℝ Z p (unit4 1) = flatFaceRadialVector n := by
    rw [hClockRad 1 (Or.inr rfl)]
    simp [flatRicci_directions,flatFaceRadialVector]
  have hAng (i : Index) (hi : i = 2 ∨ i = 3) :
      fderiv ℝ Z p (unit4 i) = a.2 • F (t i) := by
    dsimp only [Z]
    rw [SeedDiamondRawInputs.flatRicci_chart_derivative P hχ hz O hp i,
      P.vacuum_patch_frame hχ hz _ hp,flatRicci_screen_apply]
    rcases hi with rfl | rfl <;> simp [flatRicci_directions,a,n,t]
  have hK (i j : Index) :
      K i j = metricPair M (fderiv ℝ Z p (unit4 i)) (fderiv ℝ Z p (unit4 j)) := by
    dsimp only [K,Z,M,a,n]
    rw [pullMetric_eq,Matrix.of_apply,flatRicci_chart_point]
  refine ⟨by rw [hK,hClock],by rw [hK,hClock,hRad],?_,?_⟩
  · intro i hi
    rw [hK,hClock,hAng i hi,metricPair_scale_right]
  · intro i j hi hj
    rw [hK,hAng i hi,hAng j hj,metricPair_scale_left,metricPair_scale_right]
    ring

end QG.Scalar.Laboratory
