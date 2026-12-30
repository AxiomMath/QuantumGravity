import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimGauge

/-! Solid-angle reads of the residual displacement and their quotient jets. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap Harmonics ModeIndex
  angular readScalar sphereGradient)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFaceSolid_hasFDerivAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimSolidDerivative
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def seedPolarLieAlpha (H : Harmonics) (j : ModeIndex) (X : FlatFaceRayPoint → FlatFaceRayPoint)
    (a : QuotientPoint) : ℝ := readScalar H j (fun n => (X (a,n)).1.1)

def seedPolarLieBeta (H : Harmonics) (j : ModeIndex) (X : FlatFaceRayPoint → FlatFaceRayPoint)
    (a : QuotientPoint) : ℝ := readScalar H j (fun n => (X (a,n)).1.2)

def seedPolarLieAngularRead (H : Harmonics) (j : ModeIndex)
    (Z : FlatFaceRayPoint → Space3) (p : FlatFaceRayPoint) : ℝ :=
  ∑ i : Axis, (Z p) i * sphereGradient (H.atMode j) p.2 i

def seedPolarLieY (H : Harmonics) (j : ModeIndex) (X : FlatFaceRayPoint → FlatFaceRayPoint)
    (a : QuotientPoint) : ℝ :=
  (∫ n : Angle, seedPolarLieAngularRead H j (fun p => (X p).2) (a,n.val) ∂solid) / angular j

theorem seedPolarLie_integral_fderiv {F : FlatFaceRayPoint → ℝ} {a : QuotientPoint}
    (hF : ∀ n : Angle, ContDiffAt ℝ 1 F (a,n.val)) (v : QuotientPoint) :
    fderiv ℝ (fun q => ∫ n : Angle, F (q,n.val) ∂solid) a v =
      ∫ n : Angle, fderiv ℝ F (a,n.val) (v,0) ∂solid := by
  let J := ContinuousLinearMap.inl ℝ QuotientPoint Space3
  let L (n : Angle) := (fderiv ℝ F (a,n.val)).comp J
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  have hC : Continuous L := continuous_iff_continuousAt.mpr fun n => by
    have hx : ContinuousAt (fun w : Angle => (a,w.val)) n :=
      continuous_const.prodMk continuous_subtype_val |>.continuousAt
    have hAt : ContinuousAt (fun p => (fderiv ℝ F p).comp J) (a,n.val) :=
      (((hF n).fderiv_right (m := 0) (by simp)).clm_comp contDiffAt_const).continuousAt
    exact hAt.comp (f := fun w : Angle => (a,w.val)) hx
  have hI : Integrable L solid :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [(flatFaceSolid_hasFDerivAt hF).fderiv]
  exact ContinuousLinearMap.integral_apply hI v

theorem SeedDiamondRawInputs.polarLieCoordinate_smooth_cut
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {a : QuotientPoint}, a ∈ D.patch → ∀ {ξ : Four → Four} (m : ℕ),
      (∀ n : Angle, ContDiffAt ℝ m ξ (radialMap D.q a n.val)) →
      ∀ n : Angle, ContDiffAt ℝ m (P.polarLieCoordinate ξ) (a,n.val) := by
  intro D a ha ξ m hξ n
  have hn := mem_sphere_zero_iff_norm.mp n.property
  apply P.polarLieCoordinate_smooth ⟨ha.1,ha.2.1⟩ ha.2.2
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  change ContDiffAt ℝ m ξ (radialMap P.q a (seedBondiUnit n.val))
  rw [show seedBondiUnit n.val = n.val by simp [seedBondiUnit,hn]]
  exact hξ n

theorem seedPolarLie_scalarJets (H : Harmonics) (j : ModeIndex)
    {X : FlatFaceRayPoint → FlatFaceRayPoint} {a : QuotientPoint}
    (hX : ∀ n : Angle, ContDiffAt ℝ 1 X (a,n.val)) (v : QuotientPoint) :
    fderiv ℝ (seedPolarLieAlpha H j X) a v =
      readScalar H j (fun n => (fderiv ℝ X (a,n) (v,0)).1.1) ∧
    fderiv ℝ (seedPolarLieBeta H j X) a v =
      readScalar H j (fun n => (fderiv ℝ X (a,n) (v,0)).1.2) := by
  let F (p : FlatFaceRayPoint) := H.atMode j p.2
  have hF (n : Angle) : ContDiffAt ℝ 1 F (a,n.val) :=
    (H.smooth j.degree j.component 1).contDiffAt.comp (a,n.val) contDiffAt_snd
  have hzero (n : Angle) : fderiv ℝ F (a,n.val) (v,0) = 0 := by
    change fderiv ℝ (H.Y j.degree j.component ∘ Prod.snd) (a,n.val) (v,0) = 0
    rw [fderiv_comp (a,n.val) (H.smooth j.degree j.component 1).contDiffAt.differentiableAt_one
      differentiableAt_snd,ContinuousLinearMap.comp_apply,fderiv_snd]
    exact map_zero _
  constructor
  · unfold seedPolarLieAlpha readScalar
    rw [seedPolarLie_integral_fderiv (fun n => (hX n).fst.fst.mul (hF n))]
    apply integral_congr_ae
    exact .of_forall fun n => by
      change fderiv ℝ (fun p => (X p).1.1 * F p) (a,n.val) (v,0) =
        (fderiv ℝ X (a,n.val) (v,0)).1.1 * F (a,n.val)
      rw [fderiv_fun_mul (hX n).differentiableAt_one.fst.fst (hF n).differentiableAt_one,
        _root_.add_apply,_root_.smul_apply,_root_.smul_apply,hzero n,smul_zero,zero_add,
        (hX n).differentiableAt_one.hasFDerivAt.fst.fst.fderiv]
      exact mul_comm _ _
  · unfold seedPolarLieBeta readScalar
    rw [seedPolarLie_integral_fderiv (fun n => (hX n).fst.snd.mul (hF n))]
    apply integral_congr_ae
    exact .of_forall fun n => by
      change fderiv ℝ (fun p => (X p).1.2 * F p) (a,n.val) (v,0) =
        (fderiv ℝ X (a,n.val) (v,0)).1.2 * F (a,n.val)
      rw [fderiv_fun_mul (hX n).differentiableAt_one.fst.snd (hF n).differentiableAt_one,
        _root_.add_apply,_root_.smul_apply,_root_.smul_apply,hzero n,smul_zero,zero_add,
        (hX n).differentiableAt_one.hasFDerivAt.fst.snd.fderiv]
      exact mul_comm _ _

theorem seedPolarLie_angularJet (H : Harmonics) (j : ModeIndex)
    {X : FlatFaceRayPoint → FlatFaceRayPoint} {a : QuotientPoint}
    (hX : ∀ n : Angle, ContDiffAt ℝ 1 X (a,n.val)) (v : QuotientPoint) :
    fderiv ℝ (seedPolarLieY H j X) a v =
      (∫ n : Angle, ∑ i : Axis, ((fderiv ℝ X (a,n.val) (v,0)).2) i *
        sphereGradient (H.atMode j) n.val i ∂solid) / angular j := by
  let F := seedPolarLieAngularRead H j (fun p => (X p).2)
  let G (i : Axis) (p : FlatFaceRayPoint) := sphereGradient (H.atMode j) p.2 i
  let Z (i : Axis) (p : FlatFaceRayPoint) := (X p).2 i
  have hG₀ (n : Angle) (i : Axis) : ContDiffAt ℝ 1
      (fun y => sphereGradient (H.atMode j) y i) n.val :=
    (sphereGradient_component_smooth (H.smooth j.degree j.component 4) i
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero))).of_le (by decide)
  have hG (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (G i) (a,n.val) :=
    (hG₀ n i).comp (a,n.val) contDiffAt_snd
  have hZ (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (Z i) (a,n.val) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (a,n.val) (hX n).snd
  have hF (n : Angle) : ContDiffAt ℝ 1 F (a,n.val) :=
    ContDiffAt.sum fun i _ => (hZ n i).mul (hG n i)
  have hDZ (n : Angle) (i : Axis) : fderiv ℝ (Z i) (a,n.val) (v,0) =
      (fderiv ℝ X (a,n.val) (v,0)).2 i := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (a,n.val)
      (hX n).differentiableAt_one.hasFDerivAt.snd
    rw [show fderiv ℝ (Z i) (a,n.val) = _ from h.fderiv]
    rfl
  have hDG (n : Angle) (i : Axis) : fderiv ℝ (G i) (a,n.val) (v,0) = 0 := by
    change fderiv ℝ ((fun y => sphereGradient (H.atMode j) y i) ∘ Prod.snd) (a,n.val) (v,0) = 0
    rw [fderiv_comp (a,n.val) (hG₀ n i).differentiableAt_one differentiableAt_snd,
      ContinuousLinearMap.comp_apply,fderiv_snd]
    exact map_zero _
  have hDF (n : Angle) : fderiv ℝ F (a,n.val) (v,0) =
      ∑ i : Axis, (fderiv ℝ X (a,n.val) (v,0)).2 i * G i (a,n.val) := by
    change fderiv ℝ (fun p => ∑ i : Axis, Z i p * G i p) (a,n.val) (v,0) = _
    rw [fderiv_fun_sum (fun i _ => (hZ n i).differentiableAt_one.fun_mul (hG n i).differentiableAt_one)]
    rw [_root_.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [fderiv_fun_mul (hZ n i).differentiableAt_one (hG n i).differentiableAt_one,
        _root_.add_apply,_root_.smul_apply,_root_.smul_apply,hDG,hDZ,smul_zero,zero_add]
      exact mul_comm _ _
  change (fderiv ℝ (fun q => (∫ n : Angle, F (q,n.val) ∂solid)/angular j) a) v = _
  simp_rw [div_eq_inv_mul]
  rw [fderiv_const_mul (flatFaceSolid_hasFDerivAt hF).differentiableAt,
    _root_.smul_apply,smul_eq_mul,seedPolarLie_integral_fderiv hF v]
  simp only [hDF,G]

end QG.Scalar.Laboratory
