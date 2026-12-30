import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceCommonMove
import QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRicciPullback

/-! Radial derivatives of the normalized metric reads on the flat vacuum patch. -/

noncomputable section

open Filter Set MeasureTheory Matrix QG.Scalar.Fields
open QG.ScalarModel hiding angularPair
open QG.ScalarModel.Null (Completion Seed Harmonics ModeIndex QuotientPoint radialMap polarFrame movePoints lie readScalar)
open QG.Canonical.Null (Bondi tangentMix tangentBlock)
open QG.Scalar.Geometry.Gauge (coordinate matrixD matrixD_apply d4_sum d4_mul pullMetric pullMetric_eq jacobian)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff matrixD_inv)
open QG.Scalar.Geometry (pullMetric_smoothAt)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFacePolarTipRows flatFacePolarTipRows_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments

open private connectionDerivativeVariation connectionNumeratorSecond metricSecond
  inverseDerivative inverseDerivativeVariation d4_add' d4_sub' d4_neg' d4_div'
  from QG.Scalar.Fields.Peierls.MetricWaveVariation
open private arealInverse areal_inverse areal_det_unit radius sphereFactor sphereFactor_pos
  angular_metric_d4 dconst dneg gamma_areal gammaTable slopeR slopeU base pole_coords
  stereo stereoChart stereoChart_smooth stereoChart_deriv stereoTangent stereoTangent_orth
  stereoTangent_inner stereo_apply stereoNum stereographicDenominator angularPair stereo_norm
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private matrix_inv_smoothAt
  from QG.Scalar.Geometry.Spacetime.FrameCurvature

open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
open private flatFaceMetricBilinear flatFaceMetricBilinear_apply flatFaceVacuum_pair flatFaceAxisExpansion
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private flatFaceClockVector flatFaceRadialVector flatFaceUnitAngular
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments
open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea
open private ricci_congr from QG.Scalar.Geometry.Spacetime.IsometryConnection
open private metricPair_scale_left metricPair_scale_right from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}

/-- The metric moments along the original flat face are continuously
differentiable at positive radii, including the marked rim. -/
theorem SeedDiamondRawInputs.vacuum_polarMetricRows_contDiffAt
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (H : Harmonics) (j : ModeIndex) (v : Source) :
    let D := P.realize hχ hz
    ∀ r ∈ Ioc 0 D.rim,
      (∀ n : Space3, ‖n‖ = 1 → ContDiffAt ℝ 1 v.1 (radialMap D.q (0,r) n)) →
      ContDiffAt ℝ 1 (flatFacePolarMetricRows D H j v.1) r := by
  intro D r hr hv
  have hPatch : (0,r) ∈ D.patch := D.chart.2.1 hr
  have hQ := (D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds hPatch)
  let shift (p : QuotientPoint × Space3) : QuotientPoint := (p.1.1,p.1.2+r)
  let U (p : QuotientPoint × Space3) : Tensor := v.1 (radialMap D.q (shift p) p.2)
  have hU (n : Angle) : ContDiffAt ℝ 1 U ((0,0),n.val) := by
    have hshift : ContDiffAt ℝ 1 shift ((0,0),n.val) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prodMk
        ((contDiffAt_snd.comp _ contDiffAt_fst).add contDiffAt_const)
    have hbase : shift ((0,0),n.val) = (0,r) := by simp [shift]
    have hqp : ContDiffAt ℝ 1 (D.q ∘ shift) ((0,0),n.val) :=
      (hbase.symm ▸ hQ).comp _ hshift
    have hmap : ContDiffAt ℝ 1 (fun p : QuotientPoint × Space3 =>
        radialMap D.q (shift p) p.2) ((0,0),n.val) :=
      (contDiffAt_fst.comp _ hqp).prodMk ((contDiffAt_snd.comp _ hqp).smul contDiffAt_snd)
    have hV : ContDiffAt ℝ 1 v.1 (radialMap D.q (shift ((0,0),n.val)) n.val) := by
      rw [hbase]
      exact hv n.val (mem_sphere_zero_iff_norm.mp n.property)
    exact hV.comp ((0,0),n.val) hmap
  have hLocal := flatFacePolarTipRows_smooth H j hU
  let shiftRadius (s : ℝ) : ℝ := s-r
  have hCenter : shiftRadius r = 0 := sub_self r
  have hSub : ContDiffAt ℝ 1 shiftRadius r := contDiffAt_id.sub contDiffAt_const
  have hLocal' : ContDiffAt ℝ 1 (flatFacePolarTipRows H j U) (shiftRadius r) :=
    hCenter.symm ▸ hLocal
  have hPull : ContDiffAt ℝ 1 (flatFacePolarTipRows H j U ∘ shiftRadius) r :=
    hLocal'.comp r hSub
  convert hPull using 1
  ext s <;> simp only [flatFacePolarMetricRows,flatFacePolarTipRows,U,shift,shiftRadius,Function.comp_apply,sub_add_cancel]

private theorem flatRicci_connectionDerivative {g m : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 2 g p) (hm : ContDiffAt ℝ 2 m p) (hdet : IsUnit (g p).det)
    (k a i j : Index) :
    connectionDerivativeVariation g m p k a i j =
      d4 (fun q => connectionVariation g m q a i j) k p := by
  let H (q : Four) := (g q)⁻¹
  let B (q : Four) := -raise (g q) (m q)
  have hH : ContDiffAt ℝ 1 H p := matrix_inv_smoothAt (hg.of_le (by norm_num)) hdet
  have hM : ContDiffAt ℝ 1 m p := hm.of_le (by norm_num)
  have hB : ContDiffAt ℝ 1 B p := ((hH.mul hM).mul hH).neg
  have hDH : matrixD H k p = inverseDerivative g p k :=
    matrixD_inv (hg.differentiableAt two_ne_zero) hdet k
  have hDB : matrixD B k p = inverseDerivativeVariation g m p k := by
    ext l n
    change d4 (fun q => -((H q * m q) * H q) l n) k p = _
    rw [d4_neg']
    change -(matrixD (fun q => (H q * m q) * H q) k p l n) = _
    rw [QG.Scalar.Fields.matrixD_mul_at (hH.mul hM) hH, QG.Scalar.Fields.matrixD_mul_at hH hM, hDH]
    simp only [inverseDerivativeVariation, inverseDerivative, H, raise, Matrix.neg_apply,
      Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.add_apply]
    abel
  have hN {f : Metric4} (hf : ContDiffAt ℝ 2 f p) (b : Index) :
      DifferentiableAt ℝ (fun q => connectionNumerator f q b i j) p :=
    (((differentiableAt_d4 (contDiffAt_metric_iff.mp hf b j) i).add
      (differentiableAt_d4 (contDiffAt_metric_iff.mp hf b i) j)).sub
      (differentiableAt_d4 (contDiffAt_metric_iff.mp hf i j) b))
  have hDN {f : Metric4} (hf : ContDiffAt ℝ 2 f p) (b : Index) :
      d4 (fun q => connectionNumerator f q b i j) k p =
        connectionNumeratorSecond f p k b i j := by
    have h (l u v : Index) := differentiableAt_d4 (contDiffAt_metric_iff.mp hf u v) l
    simp only [connectionNumerator, matrixD_apply, connectionNumeratorSecond, metricSecond]
    erw [d4_sub' ((h i b j).add (h j b i)) (h b i j), d4_add' (h i b j) (h j b i)]
  have hBd (b : Index) := (contDiffAt_metric_iff.mp hB a b).differentiableAt one_ne_zero
  have hHd (b : Index) := (contDiffAt_metric_iff.mp hH a b).differentiableAt one_ne_zero
  let term (b : Index) (q : Four) :=
    B q a b * connectionNumerator g q b i j + H q a b * connectionNumerator m q b i j
  have hd (b : Index) : DifferentiableAt ℝ (term b) p :=
    ((hBd b).mul (hN hg b)).add ((hHd b).mul (hN hm b))
  change _ = d4 (fun q => (∑ b, term b q) / 2) k p
  rw [d4_div' (DifferentiableAt.fun_sum fun b _ => hd b), d4_sum Finset.univ (fun b _ => hd b)]
  have hTerm (b : Index) :
      d4 (term b) k p =
        inverseDerivativeVariation g m p k a b * connectionNumerator g p b i j +
        inverseDerivative g p k a b * connectionNumerator m p b i j +
        B p a b * connectionNumeratorSecond g p k b i j +
        H p a b * connectionNumeratorSecond m p k b i j := by
    dsimp only [term]
    erw [d4_add' ((hBd b).mul (hN hg b)) ((hHd b).mul (hN hm b)),
      d4_mul (hBd b) (hN hg b), d4_mul (hHd b) (hN hm b), hDN hg, hDN hm]
    change matrixD B k p a b * _ + _ + (matrixD H k p a b * _ + _) = _
    rw [hDB,hDH]
    ring
  simp only [connectionDerivativeVariation, connectionDerivativeVariationLower,
    hTerm, Finset.sum_add_distrib, B, H]
  ring

private def flatIncomingStereographicMetric : Metric4 :=
  facePastArealMetric (fun _ => -1) (fun _ => 1)

private def flatBondiVariation (T L U₁ U₂ C S : Function4) : Metric4 := fun p =>
  !![T p,L p,U₁ p,U₂ p;
     L p,0,0,0;
     U₁ p,0,C p,S p;
     U₂ p,0,S p,-C p]

private def flatBondiAngularDiagonal (C : Function4) (p : Four) : ℝ :=
  let h := (radius p)^2*sphereFactor p
  d4 C 1 p/(2*h) - C p/(radius p*h)

private theorem flatBondi_radialConnectionVariation
    (T L U₁ U₂ C S : Function4) (p : Four) (hr : radius p ≠ 0) :
    let g := flatIncomingStereographicMetric
    let m := flatBondiVariation T L U₁ U₂ C S
    let Z := flatBondiAngularDiagonal C p
    (∀ a, connectionVariation g m p a 1 1 = ![0,-d4 L 1 p,0,0] a) ∧
    (∀ a, connectionVariation g m p a a 1 = ![0,-d4 L 1 p,Z,-Z] a) ∧
    (∀ a, connectionVariation g m p a 1 a = ![0,-d4 L 1 p,Z,-Z] a) := by
  intro g m Z
  have hf := (sphereFactor_pos p).ne'
  have hInv : (g p)⁻¹ = arealInverse (-1) 1 ((radius p)^2*sphereFactor p) :=
    areal_inverse (K := fun _ => -1) (E := fun _ => 1) (by norm_num) hr
  have hEntry (i j l : Index) :
      d4 (fun q => g q j l) i p =
        if (j = 2 ∧ l = 2) ∨ (j = 3 ∧ l = 3) then
          d4 (fun q => (radius q)^2*sphereFactor q) i p else 0 := by
    fin_cases j <;> fin_cases l <;>
      simp [g,flatIncomingStereographicMetric,facePastArealMetric,dconst]
  refine ⟨?_,?_,?_⟩
  all_goals
    intro a
    fin_cases a <;>
      simp [connectionVariation,connectionNumerator,matrixD_apply,hInv,arealInverse,raise,
        Fin.sum_univ_four,hEntry,m,flatBondiVariation,Z,
        flatBondiAngularDiagonal,dconst,dneg,angular_metric_d4] <;>
      field_simp [hr,hf] <;> ring

private theorem flatIncoming_radialConnection (p : Four) (hr : radius p ≠ 0) :
    (∀ a j, connection flatIncomingStereographicMetric p a 1 j =
      if a = j ∧ (a = 2 ∨ a = 3) then (radius p)⁻¹ else 0) ∧
    (∀ a j, connection flatIncomingStereographicMetric p a j 1 =
      if a = j ∧ (a = 2 ∨ a = 3) then (radius p)⁻¹ else 0) := by
  have hΓ (i a j : Index) : connection flatIncomingStereographicMetric p a i j =
      gammaTable (fun _ => -1) (fun _ => 1) i p a j := by
    exact congrArg (fun M : Tensor => M a j) (gamma_areal
      (K := fun _ => -1) (E := fun _ => 1) (differentiableAt_const _)
      (differentiableAt_const _) (by norm_num) hr i)
  constructor <;> intro a j <;> fin_cases a <;> fin_cases j <;>
    simp [hΓ,gammaTable,slopeR,slopeU]

/-- The vacuum linearized radial Ricci component in the stereographic
Bondi chart, using the metric entry (m_{ur}=L). -/
theorem flatBondi_radialRicciVariation_of_chart
    (T L U₁ U₂ C S : Function4) (p : Four) (hr : radius p ≠ 0)
    (hg : ContDiffAt ℝ 2 flatIncomingStereographicMetric p)
    (hm : ContDiffAt ℝ 2 (flatBondiVariation T L U₁ U₂ C S) p) :
    ricciVariation flatIncomingStereographicMetric (flatBondiVariation T L U₁ U₂ C S) p 1 1 =
      -2*d4 L 1 p/radius p := by
  let g := flatIncomingStereographicMetric
  let m := flatBondiVariation T L U₁ U₂ C S
  let Z := flatBondiAngularDiagonal C
  have hdet : IsUnit (g p).det :=
    areal_det_unit (K := fun _ => -1) (E := fun _ => 1) (by norm_num) hr
  have hNear : ∀ᶠ q in 𝓝 p, radius q ≠ 0 :=
    (show ContinuousAt radius p from (coordinate 1).continuous.continuousAt).eventually_ne hr
  obtain ⟨hCrr,hCtrace,hCrtrace⟩ := flatBondi_radialConnectionVariation T L U₁ U₂ C S p hr
  obtain ⟨hΓr,hΓr'⟩ := flatIncoming_radialConnection p hr
  have hRr (a : Index) :
      connectionDerivativeVariation g m p a a 1 1 =
        d4 (fun q => ![0,-d4 L 1 q,0,0] a) a p := by
    rw [flatRicci_connectionDerivative hg hm hdet]
    have he : (fun q => connectionVariation g m q a 1 1) =ᶠ[𝓝 p]
        (fun q => ![0,-d4 L 1 q,0,0] a) :=
      hNear.mono fun q hq => (flatBondi_radialConnectionVariation T L U₁ U₂ C S q hq).1 a
    exact congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 a)) he.fderiv_eq
  have hTr (a : Index) :
      connectionDerivativeVariation g m p 1 a a 1 =
        d4 (fun q => ![0,-d4 L 1 q,Z q,-Z q] a) 1 p := by
    rw [flatRicci_connectionDerivative hg hm hdet]
    have he : (fun q => connectionVariation g m q a a 1) =ᶠ[𝓝 p]
        (fun q => ![0,-d4 L 1 q,Z q,-Z q] a) :=
      hNear.mono fun q hq => (flatBondi_radialConnectionVariation T L U₁ U₂ C S q hq).2.1 a
    exact congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 1)) he.fderiv_eq
  change ricciVariation g m p 1 1 = _
  simp only [ricciVariation,Matrix.of_apply,hRr,hTr,Fin.sum_univ_four,ricciVariationQuadratic]
  dsimp only [g,m]
  norm_num [hΓr,hΓr',hCrr,hCtrace,hCrtrace,dconst,dneg,mul_assoc,div_eq_mul_inv]
  ring

private def flatRicci_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) : Four →L[ℝ] Four :=
  (ContinuousLinearMap.fst ℝ ℝ Space3).prod
    (U.toLinearIsometry.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ Space3))

private def flatRicci_chart (q : QuotientPoint → QuotientPoint)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) : Four → Four :=
  flatRicci_rotation U ∘ stereoChart q

private def flatRicci_directions (i : Index) : QuotientPoint := ![(1,0),(0,1),0,0] i

private theorem flatRicci_chart_point (q : QuotientPoint → QuotientPoint)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    flatRicci_chart q U p = radialMap q (base p) (U (stereo p)) := by
  change ((q (base p)).1, U ((q (base p)).2 • stereo p)) = _
  rw [map_smul]
  rfl

private theorem flatRicci_stereo_pole (u r : ℝ) : stereo (facePastArealPole u r) = axis 0 := by
  obtain ⟨_,_,hx,hy⟩ := pole_coords u r
  ext i
  change stereo (facePastArealPole u r) i = axis 0 i
  rw [stereo_apply]
  fin_cases i <;> norm_num [stereoNum,stereographicDenominator,hx,hy,axis,PiLp.single_apply]

private theorem SeedDiamondRawInputs.flatRicci_chart_derivative
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four} :
    let D := P.realize hχ hz
    base p ∈ D.patch → ∀ i,
      fderiv ℝ (flatRicci_chart D.q U) p (unit4 i) =
        polarFrame D.q (base p) (U (stereo p)) (flatRicci_directions i)
          (U (stereoTangent i p)) := by
  intro D hp i
  have hq₃ := ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hp))
  have hq := hq₃.differentiableAt (by norm_num)
  have hC := (flatRicci_rotation U).hasFDerivAt.comp p
    ((stereoChart_smooth hq₃).differentiableAt (by norm_num)).hasFDerivAt
  change fderiv ℝ (flatRicci_rotation U ∘ stereoChart D.q) p (unit4 i) = _
  rw [hC.fderiv, ContinuousLinearMap.comp_apply, stereoChart_deriv hq]
  rw [P.vacuum_patch_frame hχ hz _ hp,P.vacuum_patch_frame hχ hz _ hp]
  change (_, U (_ + _)) = _
  rw [map_add, map_smul, map_smul, map_sub, map_smul, U.inner_map_map]
  rfl

private theorem flatRicci_trace_changeBasis (Q : Space3 →ₗ[ℝ] Space3 →L[ℝ] ℝ)
    (b : OrthonormalBasis Axis ℝ Space3) :
    (∑ j, Q (axis j) (axis j)) = ∑ j, Q (b j) (b j) := by
  let A : Space3 →ₗ[ℝ] Space3 :=
    (InnerProductSpace.toDual ℝ Space3).symm.toLinearEquiv.toLinearMap.comp Q
  have hA (x : Space3) : ⟪x,A x⟫_ℝ = Q x x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  calc
    _ = A.trace ℝ Space3 := by
      rw [A.trace_eq_sum_inner (EuclideanSpace.basisFun Axis ℝ)]
      simp only [hA,EuclideanSpace.basisFun_apply,axis]
    _ = _ := by rw [A.trace_eq_sum_inner b]; simp only [hA]

private def flatRicci_screen (r : ℝ) (n : Space3) : Space3 →L[ℝ] Four :=
  (0 : Space3 →L[ℝ] ℝ).prod
    (r • (ContinuousLinearMap.id ℝ Space3 - (innerSL ℝ n).smulRight n))

private theorem flatRicci_screen_apply (r : ℝ) (n w : Space3) :
    flatRicci_screen r n w = (0,r • (w - ⟪n,w⟫_ℝ • n)) := rfl

private theorem flatRicci_screen_trace (M : Tensor) (r : ℝ)
    {n t u : Space3} {s : ℝ} (hs : 0 < s) (hn : ‖n‖ = 1)
    (hnt : ⟪n,t⟫_ℝ = 0) (hnu : ⟪n,u⟫_ℝ = 0) (htu : ⟪t,u⟫_ℝ = 0)
    (ht : ⟪t,t⟫_ℝ = s^2) (hu : ⟪u,u⟫_ℝ = s^2) :
    let F := flatRicci_screen r n
    (∑ i : Axis, metricPair M (F (axis i)) (F (axis i))) = 0 →
    metricPair M (F t) (F t) + metricPair M (F u) (F u) = 0 := by
  intro F hTrace
  let w : Axis → Space3 := ![n,s⁻¹ • t,s⁻¹ • u]
  have htNorm : ‖t‖ = s := by
    rw [real_inner_self_eq_norm_sq] at ht
    exact (sq_eq_sq₀ (norm_nonneg _) hs.le).mp ht
  have huNorm : ‖u‖ = s := by
    rw [real_inner_self_eq_norm_sq] at hu
    exact (sq_eq_sq₀ (norm_nonneg _) hs.le).mp hu
  have hw : Orthonormal ℝ w := by
    have htn : ⟪t,n⟫_ℝ = 0 := (real_inner_comm n t).trans hnt
    have hun : ⟪u,n⟫_ℝ = 0 := (real_inner_comm n u).trans hnu
    have hut : ⟪u,t⟫_ℝ = 0 := (real_inner_comm t u).trans htu
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [w,real_inner_smul_left,real_inner_smul_right,hnt,hnu,htu,htn,hun,hut,
        hn,norm_smul,Real.norm_eq_abs,abs_of_pos hs,htNorm,huNorm,hs.ne']
  have hcard : Fintype.card Axis = Module.finrank ℝ Space3 := by simp [Space3]
  let b := OrthonormalBasis.mk hw (hw.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hb : ⇑b = w := OrthonormalBasis.coe_mk ..
  let Q : Space3 →ₗ[ℝ] Space3 →L[ℝ] ℝ :=
    { toFun := fun x => (flatFaceMetricBilinear M (F x)).comp F
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro k x; ext z; simp }
  have hQ (x y : Space3) : Q x y = metricPair M (F x) (F y) :=
    flatFaceMetricBilinear_apply _ _ _
  have hz : F n = 0 := by
    rw [flatRicci_screen_apply,real_inner_self_eq_norm_sq,hn]
    simp
  have he := flatRicci_trace_changeBasis Q b
  simp only [hQ,hb,hTrace] at he
  simp only [Fin.sum_univ_three] at he
  change 0 = metricPair M (F n) (F n) + metricPair M (F (s⁻¹ • t)) (F (s⁻¹ • t)) +
    metricPair M (F (s⁻¹ • u)) (F (s⁻¹ • u)) at he
  have hzero : metricPair M 0 0 = 0 := by simp [← flatFaceMetricBilinear_apply]
  simp only [hz,hzero,map_smul,metricPair_scale_left,metricPair_scale_right,zero_add] at he
  field_simp [hs.ne'] at he
  linarith

/-- The given Cartesian displacement supplies smoothness and symmetry of
the very same moved metric on a neighborhood of any patch point. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_move_metric_germ
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four} {p : Four},
      p.1 ∈ D.slab → ContDiffAt ℝ 3 ξ p →
      let v := movePoints D.g D.field (A-R) ξ
      ContDiffAt ℝ 2 v.1 p ∧ ∀ᶠ q in 𝓝 p, (v.1 q).IsSymm := by
  intro D J R A hR hA ξ p hp hξ v
  have hG := (P.vacuum_face hχ hz).metric
  have hGsym : vacuumTensor.IsSymm :=
    QG.Scalar.Geometry.ADM.assemble_symm _ _ _ Matrix.isSymm_one
  have hOpen : IsOpen ((Prod.fst : Four → ℝ) ⁻¹' D.slab) := D.regular.1.preimage continuous_fst
  have hM : ContDiffAt ℝ 2 (A-R).1 p :=
    (((hA.1 2).1.sub (hR.1 2).1).contDiffAt (hOpen.mem_nhds hp))
  obtain ⟨W,hW,hξW⟩ := hξ.contDiffOn (m := 3) le_rfl (by norm_num)
  obtain ⟨S,hSW,hS,hpS⟩ := mem_nhds_iff.mp hW
  have hL : ContDiffAt ℝ 2 (lie D.g ξ) p := by
    rw [hG]
    exact contDiffAt_metric_iff.mpr (flatFaceRicci_lie hS hpS hGsym (hξW.mono hSW)).1
  refine ⟨hM.add hL,?_⟩
  filter_upwards [hOpen.mem_nhds hp] with q hq
  have hML : (lie D.g ξ q).IsSymm := by
    rw [hG]
    apply Matrix.IsSymm.ext
    intro i j
    simp only [lie,Matrix.of_apply,dconst,mul_zero,zero_add]
    apply Finset.sum_congr rfl
    intro k _
    rw [hGsym.apply i k,hGsym.apply j k]
    ring
  exact ((hA.2 q hq).1.sub (hR.2 q hq).1).add hML

private theorem flatRicci_tangent_zero (p : Four) (i : Index) (hi : i = 0 ∨ i = 1) :
    stereoTangent i p = 0 := by
  have h := stereoTangent_inner p i i
  rcases hi with rfl | rfl <;> simpa [angularPair] using h

private theorem SeedDiamondRawInputs.flatRicci_chart_metric
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {p : Four} :
    let D := P.realize hχ hz
    base p ∈ D.patch →
      pullMetric (flatRicci_chart D.q U) D.g p = flatIncomingStereographicMetric p := by
  intro D hp
  let n := U (stereo p)
  let t (i : Index) := U (stereoTangent i p)
  have hnn : ⟪n,n⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖n‖ = 1 by simpa [n] using stereo_norm p,one_pow]
  have hnt (i) : ⟪n,t i⟫_ℝ = 0 := by
    dsimp only [n,t]
    rw [U.inner_map_map,stereoTangent_orth]
  have htn (i) : ⟪t i,n⟫_ℝ = 0 := (real_inner_comm _ _).trans (hnt i)
  have htt (i j) : ⟪t i,t j⟫_ℝ = angularPair p i j := by
    dsimp only [t]
    rw [U.inner_map_map,stereoTangent_inner]
  have hFrame (i : Index) :
      fderiv ℝ (flatRicci_chart D.q U) p (unit4 i) =
        (- (flatRicci_directions i).1 - (flatRicci_directions i).2,
          (flatRicci_directions i).2 • n + (base p).2 • t i) := by
    rw [P.flatRicci_chart_derivative hχ hz U hp,
      P.vacuum_patch_frame hχ hz _ hp]
    change (_, _ • n + (base p).2 • (t i - ⟪n,t i⟫_ℝ • n)) = _
    rw [hnt,zero_smul,sub_zero]
  ext i j
  simp only [pullMetric_eq,Matrix.of_apply,hFrame]
  rw [congrFun (P.vacuum_face hχ hz).metric,flatFaceVacuum_pair]
  dsimp only [minkowski]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hnn,hnt,htn,htt]
  fin_cases i <;> fin_cases j <;>
    simp [flatRicci_directions,flatIncomingStereographicMetric,facePastArealMetric,
      radius,base,angularPair] <;> ring

private theorem SeedDiamondRawInputs.flatRicci_chart_bondi
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (v : Metric4) {p : Four} :
    let D := P.realize hχ hz
    let Y := flatRicci_chart D.q U
    let K := pullMetric Y v
    base p ∈ D.patch → Bondi D v → (v (Y p)).IsSymm →
      (K p).IsSymm ∧ K p 1 1 = 0 ∧ K p 1 2 = 0 ∧ K p 1 3 = 0 ∧
        K p 2 2 + K p 3 3 = 0 := by
  intro D Y K hp hBondi hSym
  let n := U (stereo p)
  let F := flatRicci_screen (base p).2 n
  let G := v (Y p)
  let l := polarFrame D.q (base p) n (0,1) 0
  have hn : ‖n‖ = 1 := by simpa [n] using stereo_norm p
  have hYP : Y p = radialMap D.q (base p) n := flatRicci_chart_point D.q U p
  have hF (w : Space3) : polarFrame D.q (base p) n 0 w = F w := by
    rw [P.vacuum_patch_frame hχ hz _ hp, flatRicci_screen_apply]
    simp
  have hD₁ : fderiv ℝ Y p (unit4 1) = l := by
    dsimp only [Y,l]
    rw [P.flatRicci_chart_derivative hχ hz U hp,flatRicci_tangent_zero p 1 (Or.inr rfl),map_zero]
    rfl
  have hDA (i : Index) (hi : i = 2 ∨ i = 3) :
      fderiv ℝ Y p (unit4 i) = F (U (stereoTangent i p)) := by
    dsimp only [Y]
    rw [P.flatRicci_chart_derivative hχ hz U hp, ← hF]
    rcases hi with rfl | rfl <;> rfl
  obtain ⟨hNull,hMixed,hTrace⟩ := hBondi (base p) hp n hn
  have hNull' : metricPair G l l = 0 := by
    dsimp only [G]
    rw [hYP]
    exact hNull
  have hMixAxis (i : Axis) : metricPair G l (F (axis i)) = 0 := by
    dsimp only [G]
    rw [hYP, ← hF]
    exact hMixed i
  have hMix (w : Space3) : metricPair G l (F w) = 0 := by
    let L := (flatFaceMetricBilinear G l).comp F
    rw [← flatFaceMetricBilinear_apply]
    change L w = 0
    rw [← flatFaceAxisExpansion w, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,show L (axis i) = metricPair G l (F (axis i)) from
        flatFaceMetricBilinear_apply _ _ _,hMixAxis,smul_zero]
  have hTrace' : (∑ i : Axis, metricPair G (F (axis i)) (F (axis i))) = 0 := by
    dsimp only [G]
    rw [hYP]
    simpa only [tangentBlock,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,hF] using hTrace
  let t := U (stereoTangent 2 p)
  let u := U (stereoTangent 3 p)
  let s := Real.sqrt (sphereFactor p)
  have hs : 0 < s := Real.sqrt_pos.2 (sphereFactor_pos p)
  have hss : s^2 = sphereFactor p := Real.sq_sqrt (sphereFactor_pos p).le
  have hnt : ⟪n,t⟫_ℝ = 0 := by
    dsimp only [n,t]
    rw [U.inner_map_map,stereoTangent_orth]
  have hnu : ⟪n,u⟫_ℝ = 0 := by
    dsimp only [n,u]
    rw [U.inner_map_map,stereoTangent_orth]
  have htu : ⟪t,u⟫_ℝ = 0 := by
    dsimp only [t,u]
    rw [U.inner_map_map,stereoTangent_inner]
    norm_num [angularPair]
  have ht : ⟪t,t⟫_ℝ = s^2 := by
    dsimp only [t]
    rw [U.inner_map_map,stereoTangent_inner,hss]
    norm_num [angularPair]
  have hu : ⟪u,u⟫_ℝ = s^2 := by
    dsimp only [u]
    rw [U.inner_map_map,stereoTangent_inner,hss]
    norm_num [angularPair]
  have hAngularTrace : metricPair G (F t) (F t) + metricPair G (F u) (F u) = 0 :=
    flatRicci_screen_trace G (base p).2 hs hn hnt hnu htu ht hu hTrace'
  have hK (i j : Index) : K p i j =
      metricPair G (fderiv ℝ Y p (unit4 i)) (fderiv ℝ Y p (unit4 j)) := by
    rw [show K p = pullMetric Y v p from rfl,pullMetric_eq,Matrix.of_apply]
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (pullMetric Y v p)ᵀ = pullMetric Y v p
    simp only [pullMetric,Matrix.transpose_mul,Matrix.transpose_transpose,hSym.eq,Matrix.mul_assoc]
  · rw [hK,hD₁,hNull']
  · rw [hK,hD₁,hDA 2 (Or.inl rfl),hMix]
  · rw [hK,hD₁,hDA 3 (Or.inr rfl),hMix]
  · rw [hK,hK,hDA 2 (Or.inl rfl),hDA 3 (Or.inr rfl)]
    exact hAngularTrace

private theorem flatRicci_variation_congr {g g' m m' : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 2 g p) (hm : ContDiffAt ℝ 2 m p) (hg' : ContDiffAt ℝ 2 g' p)
    (hm' : ContDiffAt ℝ 2 m' p) (hd : IsUnit (g p).det)
    (he : g =ᶠ[𝓝 p] g') (he' : m =ᶠ[𝓝 p] m') :
    ricciVariation g m p = ricciVariation g' m' p := by
  ext i j
  have hd' : IsUnit (g' p).det := he.eq_of_nhds ▸ hd
  have h₁ := hasDerivAt_ricci_affine (contDiffAt_metric_iff.mp hg) (contDiffAt_metric_iff.mp hm) hd i j
  have h₂ := hasDerivAt_ricci_affine (contDiffAt_metric_iff.mp hg') (contDiffAt_metric_iff.mp hm') hd' i j
  apply h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  have hAff : affineMetric g m t =ᶠ[𝓝 p] affineMetric g' m' t := by
    filter_upwards [he,he'] with q hq hq'
    simp only [affineMetric,hq,hq']
  exact congrArg (fun R : Tensor => R i j) (ricci_congr hAff)

private theorem SeedDiamondRawInputs.flatRicci_chart_vacuum
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (v : Metric4) {p : Four} :
    let D := P.realize hχ hz
    let Y := flatRicci_chart D.q U
    let K := pullMetric Y v
    base p ∈ D.patch → Bondi D v →
      ContDiffAt ℝ 2 v (Y p) → (∀ᶠ q in 𝓝 (Y p), (v q).IsSymm) →
      ricciVariation D.g v (Y p) = 0 →
      ContDiffAt ℝ 2 K p ∧
        ricciVariation flatIncomingStereographicMetric K p = 0 := by
  intro D Y K hp hB hv hSym hRic
  have hYSmoothAt (q : Four) (hq : base q ∈ D.patch) : ContDiffAt ℝ 3 Y q :=
    (flatRicci_rotation U).contDiff.contDiffAt.comp q
      (stereoChart_smooth ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hq)))
  have hYAt := hYSmoothAt p hp
  have hBase : Continuous base := ((coordinate 0).prod (coordinate 1)).continuous
  have hVac := (P.vacuum_face hχ hz).metric
  have hg : ContDiff ℝ 2 D.g := by rw [hVac]; exact contDiff_const
  have hgSym (q : Four) : (D.g q)ᵀ = D.g q := by
    rw [hVac]
    exact (QG.Scalar.Geometry.ADM.assemble_symm (1 : Mat3) 1 0 Matrix.isSymm_one).eq
  obtain ⟨V,hVProps,hV,hpV⟩ := mem_nhds_iff.mp ((hv.eventually (by norm_num)).and hSym)
  have hVg : ContDiffOn ℝ 2 v V := fun q hq => (hVProps hq).1.contDiffWithinAt
  have hTo : ∀ᶠ q in 𝓝 p, base q ∈ D.patch ∧ Y q ∈ V :=
    ((hBase.continuousAt.tendsto).eventually (D.chart.1.mem_nhds hp)).and
      (hYAt.continuousAt.tendsto.eventually (hV.mem_nhds hpV))
  obtain ⟨W,hWTo,hW,hpW⟩ := mem_nhds_iff.mp hTo
  have hYOn : ContDiffOn ℝ 3 Y W := fun q hq => (hYSmoothAt q (hWTo hq).1).contDiffWithinAt
  have hGChart : pullMetric Y D.g =ᶠ[𝓝 p] flatIncomingStereographicMetric :=
    hTo.mono fun q hq => P.flatRicci_chart_metric hχ hz U hq.1
  have hrad : radius p ≠ 0 := (D.chart.2.2.2 (base p) hp).2.1.ne'
  have hD₀ : IsUnit (flatIncomingStereographicMetric p).det :=
    areal_det_unit (K := fun _ => -1) (E := fun _ => 1) (by norm_num) hrad
  have hDet : IsUnit (pullMetric Y D.g p).det := hGChart.eq_of_nhds.symm ▸ hD₀
  have hFact : (jacobian Y p).det * (D.g (Y p)).det * (jacobian Y p).det ≠ 0 := by
    simpa only [pullMetric,Matrix.det_mul,Matrix.det_transpose] using hDet.ne_zero
  have hJ : IsUnit (jacobian Y p).det :=
    isUnit_iff_ne_zero.mpr fun h => hFact (by simp [h])
  have hDg : IsUnit (D.g (Y p)).det :=
    isUnit_iff_ne_zero.mpr fun h => hFact (by simp [h])
  have hKAt : ContDiffAt ℝ 2 K p := pullMetric_smoothAt (n := 2) hYAt hv
  have hGAt := pullMetric_smoothAt (n := 2) hYAt (hg.contDiffAt (x := Y p))
  have hG₀At := hGAt.congr_of_eventuallyEq hGChart.symm
  refine ⟨hKAt,?_⟩
  rw [← flatRicci_variation_congr hGAt hKAt hG₀At hKAt hDet hGChart EventuallyEq.rfl,
    flatFaceRicciVariation_pullback hW hV hpW hpV hYOn hg.contDiffOn hVg
      (fun q _ => hgSym q) (fun q hq => (hVProps hq).2.eq) hJ hDg,
    hRic,Matrix.mul_zero,Matrix.zero_mul]

private theorem SeedDiamondRawInputs.flatRicci_chart_bondiForm
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (v : Metric4) {p : Four} :
    let D := P.realize hχ hz
    let Y := flatRicci_chart D.q U
    let K := pullMetric Y v
    let M := flatBondiVariation (fun q => K q 0 0) (fun q => K q 0 1)
      (fun q => K q 0 2) (fun q => K q 0 3) (fun q => K q 2 2) (fun q => K q 2 3)
    base p ∈ D.patch → Bondi D v →
      ContDiffAt ℝ 2 v (Y p) → (∀ᶠ q in 𝓝 (Y p), (v q).IsSymm) →
      ricciVariation D.g v (Y p) = 0 →
      ContDiffAt ℝ 2 flatIncomingStereographicMetric p ∧ ContDiffAt ℝ 2 K p ∧
        ContDiffAt ℝ 2 M p ∧ ricciVariation flatIncomingStereographicMetric M p = 0 := by
  intro D Y K M hp hB hv hSym hRic
  obtain ⟨hK,hRicK⟩ := P.flatRicci_chart_vacuum hχ hz U v hp hB hv hSym hRic
  have hYAt : ContDiffAt ℝ 3 Y p :=
    (flatRicci_rotation U).contDiff.contDiffAt.comp _
      (stereoChart_smooth ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hp)))
  have hBase : Continuous base := ((coordinate 0).prod (coordinate 1)).continuous
  have hM : K =ᶠ[𝓝 p] M := by
    filter_upwards [hBase.continuousAt.tendsto.eventually (D.chart.1.mem_nhds hp),
      hYAt.continuousAt.tendsto.eventually hSym] with q hq hSymq
    obtain ⟨hS,h11,h12,h13,hTr⟩ := P.flatRicci_chart_bondi hχ hz U v hq hB hSymq
    change (K q).IsSymm at hS
    change K q 1 1 = 0 at h11
    change K q 1 2 = 0 at h12
    change K q 1 3 = 0 at h13
    change K q 2 2 + K q 3 3 = 0 at hTr
    have h21 : K q 2 1 = 0 := by
      calc
        _ = K q 1 2 := by first | exact hS.apply 2 1 | exact (hS.apply 2 1).symm
        _ = _ := h12
    have h31 : K q 3 1 = 0 := by
      calc
        _ = K q 1 3 := by first | exact hS.apply 3 1 | exact (hS.apply 3 1).symm
        _ = _ := h13
    have h33 : K q 3 3 = -K q 2 2 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,flatBondiVariation,h11,h12,h13,h33,
        hS.apply 1 0,hS.apply 2 0,hS.apply 3 0,h21,h31,hS.apply 3 2]
  have hr : radius p ≠ 0 := (D.chart.2.2.2 (base p) hp).2.1.ne'
  have hdet : IsUnit (flatIncomingStereographicMetric p).det :=
    areal_det_unit (K := fun _ => -1) (E := fun _ => 1) (by norm_num) hr
  have hGChart : pullMetric Y D.g =ᶠ[𝓝 p] flatIncomingStereographicMetric :=
    (hBase.continuousAt.tendsto.eventually (D.chart.1.mem_nhds hp)).mono
      fun q hq => P.flatRicci_chart_metric hχ hz U hq
  have hG₀ : ContDiffAt ℝ 2 flatIncomingStereographicMetric p := by
    have hG : ContDiffAt ℝ 2 D.g (Y p) := by rw [(P.vacuum_face hχ hz).metric]; exact contDiffAt_const
    exact (pullMetric_smoothAt (n := 2) hYAt hG).congr_of_eventuallyEq hGChart.symm
  have hMAt : ContDiffAt ℝ 2 M p := hK.congr_of_eventuallyEq hM.symm
  have hEq := flatRicci_variation_congr hG₀ hK hG₀ hMAt hdet EventuallyEq.rfl hM
  exact ⟨hG₀,hK,hMAt,hEq.symm.trans hRicK⟩

private theorem SeedDiamondRawInputs.flatRicci_chart_lapse
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (v : Metric4) {p : Four} :
    let D := P.realize hχ hz
    let Y := flatRicci_chart D.q U
    let K := pullMetric Y v
    base p ∈ D.patch → Bondi D v →
      ContDiffAt ℝ 2 v (Y p) → (∀ᶠ q in 𝓝 (Y p), (v q).IsSymm) →
      ricciVariation D.g v (Y p) = 0 →
      ContDiffAt ℝ 2 K p ∧ d4 (fun q => K q 0 1) 1 p = 0 := by
  intro D Y K hp hB hv hSym hRic
  obtain ⟨hG,hK,hM,hRicM⟩ := P.flatRicci_chart_bondiForm hχ hz U v hp hB hv hSym hRic
  have hr : radius p ≠ 0 := (D.chart.2.2.2 (base p) hp).2.1.ne'
  have hRad := flatBondi_radialRicciVariation_of_chart (fun q => K q 0 0) (fun q => K q 0 1)
    (fun q => K q 0 2) (fun q => K q 0 3) (fun q => K q 2 2) (fun q => K q 2 3) p hr hG hM
  rw [hRicM,Matrix.zero_apply] at hRad
  field_simp [hr] at hRad
  exact ⟨hK,by linarith⟩

/-- The lapse metric entry is radially constant at a positive point of
the original vacuum patch with a smooth, symmetric Bondi variation. -/
theorem SeedDiamondRawInputs.vacuum_bondi_lapse_derivative
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) (v : Metric4)
    {u r : ℝ} {n : Space3} (hn : ‖n‖ = 1) :
    let D := P.realize hχ hz
    let p := radialMap D.q (u,r) n
    (u,r) ∈ D.patch → Bondi D v →
      ContDiffAt ℝ 2 v p → (∀ᶠ q in 𝓝 p, (v q).IsSymm) →
      ricciVariation D.g v p = 0 →
      HasDerivAt (fun s => metricPair (v (radialMap D.q (u,s) n))
        flatFaceClockVector (flatFaceRadialVector n)) 0 r := by
  intro D p hp hB hv hSym hRic
  obtain ⟨B,hB₀⟩ := basis_at_direction n hn
  let E := EuclideanSpace.basisFun Axis ℝ
  let U := E.equiv B (Equiv.refl Axis)
  have hU : U (axis 0) = n := by
    have hE : E 0 = axis 0 := by simp [E,axis]
    rw [← hE,show U (E 0) = B 0 from OrthonormalBasis.equiv_apply_basis ..,hB₀]
  let w (s : ℝ) := facePastArealPole u s
  let Y := flatRicci_chart D.q U
  let K := pullMetric Y v
  have hw (s : ℝ) : base (w s) = (u,s) := (pole_coords u s).1
  have hnW (s : ℝ) : U (stereo (w s)) = n := by rw [show w s = facePastArealPole u s from rfl,flatRicci_stereo_pole,hU]
  have hYP (s : ℝ) : Y (w s) = radialMap D.q (u,s) n := by
    rw [show Y (w s) = flatRicci_chart D.q U (w s) from rfl,flatRicci_chart_point,hw,hnW]
  have hpW : base (w r) ∈ D.patch := by rw [hw]; exact hp
  have hYp : Y (w r) = p := hYP r
  have hvY : ContDiffAt ℝ 2 v (Y (w r)) := by rw [hYp]; exact hv
  have hSymY : ∀ᶠ q in 𝓝 (Y (w r)), (v q).IsSymm := by rw [hYp]; exact hSym
  have hRicY : ricciVariation D.g v (Y (w r)) = 0 := by rw [hYp]; exact hRic
  obtain ⟨hK,hL⟩ := P.flatRicci_chart_lapse hχ hz U v hpW hB hvY hSymY hRicY
  have hwD : HasDerivAt w (unit4 1) r := by
    simpa only [w,facePastArealPole,one_smul] using
      (((hasDerivAt_id' r).smul_const (unit4 1)).const_add (u • unit4 0))
  have hD : HasDerivAt (fun s => K (w s) 0 1) 0 r := by
    have h := ((contDiffAt_metric_iff.mp hK 0 1).differentiableAt two_ne_zero).hasFDerivAt
    exact hL ▸ h.comp_hasDerivAt r hwD
  apply hD.congr_of_eventuallyEq
  have hLine : Continuous (fun s : ℝ => ((u,s) : QuotientPoint)) :=
    continuous_const.prodMk continuous_id
  filter_upwards [hLine.continuousAt.tendsto.eventually (D.chart.1.mem_nhds hp)] with s hs
  have hsW : base (w s) ∈ D.patch := by rw [hw]; exact hs
  have hFrame (i : Index) (hi : i = 0 ∨ i = 1) :
      fderiv ℝ Y (w s) (unit4 i) =
        (- (flatRicci_directions i).1 - (flatRicci_directions i).2,
          (flatRicci_directions i).2 • n) := by
    dsimp only [Y]
    rw [P.flatRicci_chart_derivative hχ hz U hsW i,flatRicci_tangent_zero _ _ hi,map_zero,
      P.vacuum_patch_frame hχ hz _ hsW,hnW]
    simp
  rw [show K (w s) = pullMetric Y v (w s) from rfl,pullMetric_eq,Matrix.of_apply,hYP,
    hFrame 0 (Or.inl rfl),hFrame 1 (Or.inr rfl)]
  simp [flatFaceClockVector,flatFaceRadialVector,flatRicci_directions]

/-- The first two projected row obligations of the original signed vacuum
rim carrier. The radial equation is supplied by the Cartesian vacuum
Ricci equation on the Bondi patch. -/
theorem SeedDiamondRawInputs.vacuum_polar_radialRows
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (H : Harmonics) (j : ModeIndex) (v : Source) :
    let D := P.realize hχ hz
    let W := flatFacePolarMetricRows D H j v.1
    let L (r : ℝ) := (W r).1
    let M (r : ℝ) := (W r).2.1
    Bondi D v.1 →
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
        let p := radialMap D.q a n
        ContDiffAt ℝ 2 v.1 p ∧ (∀ᶠ q in 𝓝 p, (v.1 q).IsSymm) ∧
          ricciVariation D.g v.1 p = 0) →
      ∀ r ∈ Ioc 0 D.rim, HasDerivAt L 0 r ∧ DifferentiableAt ℝ M r := by
  intro D W L M hB hFields r hr
  have hrP : (0,r) ∈ D.patch := D.chart.2.1 hr
  let l (n : Space3) (s : ℝ) := metricPair (v.1 (radialMap D.q (0,s) n))
    flatFaceClockVector (flatFaceRadialVector n)
  have hOpen : IsOpen ((fun s : ℝ => ((0,s) : QuotientPoint)) ⁻¹' D.patch) :=
    D.chart.1.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hrP)
  have hI (s : ℝ) (hs : s ∈ Ioo (r-δ) (r+δ)) : (0,s) ∈ D.patch := by
    apply hBall
    simpa only [Real.ball_eq_Ioo] using hs
  have hrI : r ∈ Ioo (r-δ) (r+δ) := ⟨by linarith,by linarith⟩
  have hDerivative (n : Space3) (hn : ‖n‖ = 1) (s : ℝ) (hs : s ∈ Ioo (r-δ) (r+δ)) :
      HasDerivAt (l n) 0 s := by
    obtain ⟨hD,hS,hR⟩ := hFields (0,s) (hI s hs) n hn
    exact P.vacuum_bondi_lapse_derivative hχ hz v.1 hn (hI s hs) hB hD hS hR
  have hConst (n : Space3) (hn : ‖n‖ = 1) :
      EqOn (l n) (fun _ => l n r) (Ioo (r-δ) (r+δ)) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun s hs => (hDerivative n hn s hs).differentiableAt.differentiableWithinAt)
      (fun s _ => (hasDerivAt_const s (l n r)).differentiableAt.differentiableWithinAt)
      (fun s hs => (hDerivative n hn s hs).deriv.trans (hasDerivAt_const s (l n r)).deriv.symm)
      hrI rfl
  have hEq : L =ᶠ[𝓝 r] fun _ => L r := by
    filter_upwards [isOpen_Ioo.mem_nhds hrI] with s hs
    change -readScalar H j (fun n => l n s) = -readScalar H j (fun n => l n r)
    unfold readScalar
    apply congrArg Neg.neg
    exact integral_congr_ae (.of_forall fun n =>
      congrArg (fun y => y * H.atMode j n.val)
        (hConst n.val (mem_sphere_zero_iff_norm.mp n.property) hs))
  have hRows := P.vacuum_polarMetricRows_contDiffAt hχ hz H j v r hr
    (fun n hn => (hFields (0,r) hrP n hn).1.of_le (by norm_num))
  exact ⟨(hasDerivAt_const r (L r)).congr_of_eventuallyEq hEq,
    hRows.snd.fst.differentiableAt one_ne_zero⟩

/-- The radial row supplier for the same moved Green pair as in the rim
carrier. Its displacement regularity and vacuum equation occur in the
pointwise output of the common Bondi move. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_polar_radialRows
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0)
    (H : Harmonics) (j : ModeIndex) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      let W := flatFacePolarMetricRows D H j v.1
      let L (r : ℝ) := (W r).1
      let M (r : ℝ) := (W r).2.1
      Bondi D v.1 →
        (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
          let p := radialMap D.q a n
          ContDiffAt ℝ 3 ξ p ∧ ricciVariation D.g v.1 p = 0) →
        ∀ r ∈ Ioc 0 D.rim, HasDerivAt L 0 r ∧ DifferentiableAt ℝ M r := by
  intro D J R A hR hA ξ v W L M hB hPhysical
  apply P.vacuum_polar_radialRows hχ hz H j v hB
  intro a ha n hn
  obtain ⟨hξ,hRic⟩ := hPhysical a ha n hn
  obtain ⟨hq,hSeg⟩ := P.vacuum_patch_ray_segment hχ hz a ha
  have haR : 0 < a.2 := (D.chart.2.2.2 a ha).2.1
  have hDate : (radialMap D.q a n).1 ∈ D.slab := by
    change (D.q a).1 ∈ D.slab
    rw [hq]
    exact hSeg a.2 ⟨haR.le,le_rfl⟩
  obtain ⟨hM,hSym⟩ := P.vacuum_signedGreen_move_metric_germ hχ hz hR hA hDate hξ
  exact ⟨hM,hSym,hRic⟩

end QG.Scalar.Laboratory
