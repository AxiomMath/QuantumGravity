import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiCommonMove
import QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension

/-! Angular integrals of the curved normalized shear and the moved scalar. -/

noncomputable section

open Set Filter MeasureTheory Matrix QG.ScalarModel
open QG.ScalarModel.Null (Completion Param Seed Duo ModeIndex Harmonics QuotientPoint
  radialMap polarFrame movePoints angular polarA readScalar sphereHess)
open QG.Canonical.Null (polarGauge Diamond tangentBlock rawEven)
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private solidIntegral_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private flatFaceMetricPair_scale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceCommonMove
open private seedBondi_tensor_smooth_at from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiNormalizedLie
open private seedBondiUnit_smooth seedBondiUnit_norm seedBondiUnit_eq
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem seedTrace_integral_smoothAt {E : FlatFaceRayPoint → ℝ} {a : QuotientPoint}
    (m : ℕ) (hE : ∀ n : Angle, ContDiffAt ℝ m E (a,n.val)) :
    ContDiffAt ℝ m (fun p => ∫ n : Angle, E (p,n.val) ∂solid) a := by
  let A : Set FlatFaceRayPoint := {p | ContDiffAt ℝ m E p}
  let F (p : QuotientPoint × Angle) : FlatFaceRayPoint := (p.1,p.2.val)
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ hp =>
    (show ContDiffAt ℝ m E _ from hp).eventually (by simp)
  have hF : Continuous F := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hSub : ({a} : Set QuotientPoint) ×ˢ (univ : Set Angle) ⊆ F ⁻¹' A := by
    rintro ⟨p,n⟩ ⟨hp,_⟩
    have h : p = a := hp
    subst p
    exact hE n
  have hAngle : IsCompact (univ : Set Angle) := by
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    exact isCompact_univ
  obtain ⟨U,V,hU,_,h0,hUV,hUA⟩ :=
    generalized_tube_lemma isCompact_singleton hAngle (hA.preimage hF) hSub
  exact (solidIntegral_smooth m hU
    (fun p hp n => hUA (show (p,n) ∈ U ×ˢ V from ⟨hp,hUV (mem_univ n)⟩))).contDiffAt
      (hU.mem_nhds (h0 rfl))

private theorem seedTrace_hessian_smoothAt (H : Harmonics) (j : ModeIndex)
    (m : ℕ) {n : Space3} (hn : n ≠ 0) (i k : Axis) :
    ContDiffAt ℝ m (fun y => sphereHess (H.atMode j) y i k) n := by
  have hC (i : Axis) : ContDiffAt ℝ m (fun y : Space3 => y i) n :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hP (i k : Axis) : ContDiffAt ℝ m (fun y => Project y i k) n :=
    contDiffAt_const.sub (((hC i).mul (hC k)).div ((contDiffAt_norm ℝ hn).pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))
  let B (y : Space3) : Mat3 := Matrix.of fun i k => partialD (partialD (H.atMode j) i) k y
  have hB (i k : Axis) : ContDiffAt ℝ m (fun y => B y i k) n := by
    have h := (H.smooth j.degree j.component (m+2)).fderiv_right
      (m := ((m+1 : ℕ) : ℕ∞ω)) (by norm_cast)
    have hδ : ContDiff ℝ (m+1 : ℕ) (partialD (H.atMode j) i) := h.clm_apply contDiff_const
    exact ((hδ.fderiv_right (m := (m : ℕ∞ω)) (by norm_cast)).clm_apply contDiff_const).contDiffAt
  have hPB (i k : Axis) : ContDiffAt ℝ m (fun y => (Project y * B y) i k) n := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun j _ => (hP i j).mul (hB j k)
  change ContDiffAt ℝ m (fun y => TTproject y (B y) i k) n
  simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  have hPBP : ContDiffAt ℝ m (fun y => (Project y * B y * Project y) i k) n := by
    change ContDiffAt ℝ m (fun y => ∑ j, (Project y * B y) i j * Project y j k) n
    exact ContDiffAt.sum fun j _ => (hPB i j).mul (hP j k)
  exact hPBP.sub (((ContDiffAt.sum fun j _ => hPB j j).div_const 2).mul (hP i k))

private theorem seedTrace_project_shear_smoothAt {W : FlatFaceRayPoint → Mat3}
    (H : Harmonics) (j : ModeIndex) (m : ℕ) {a : QuotientPoint}
    (hW : ∀ n : Angle, ∀ i k : Axis, ContDiffAt ℝ m (fun p => W p i k) (a,n.val)) :
    ContDiffAt ℝ m (fun p => ∫ n : Angle, dot3 (W (p,n.val))
      (sphereHess (H.atMode j) n.val) ∂solid) a := by
  refine seedTrace_integral_smoothAt (E := fun p => dot3 (W p) (sphereHess (H.atMode j) p.2)) m ?_
  intro n
  have hn : n.val ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
  unfold dot3
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (hW n i k).mul
    ((seedTrace_hessian_smoothAt H j m hn i k).comp (a,n.val) contDiffAt_snd)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedTraceScreenBlock (q : QuotientPoint → QuotientPoint)
    (K : FlatFaceRayPoint → Tensor) (p : FlatFaceRayPoint) : Mat3 :=
  Matrix.of fun i k => metricPair (K p) (seedBondiScreen q (axis i) p)
    (seedBondiScreen q (axis k) p)

private theorem seedTrace_screenBlock_smoothAt
    (P : SeedDiamondRawInputs e z τ b) {K : FlatFaceRayPoint → Tensor} {a : QuotientPoint}
    (ha : a ∈ P.U ×ˢ P.S) (n : Space3) (m : ℕ) (hK : ContDiffAt ℝ m K (a,n)) (i k : Axis) :
    ContDiffAt ℝ m (fun p => seedTraceScreenBlock P.q K p i k) (a,n) := by
  have hN := (seedAxis_region_open P.open_u P.open_s).mem_nhds
    (show (a,n) ∈ seedAxis_region P.U P.S from ⟨ha,mem_univ _⟩)
  have hS (i : Axis) := (P.bondiScreen_smooth (axis i) m).contDiffAt hN
  have hCoordinate (i : Axis) (l : Index) :
      ContDiffAt ℝ m (fun p => at4 (seedBondiScreen P.q (axis i) p) l) (a,n) := by
    simpa only [Function.comp_def, QG.Scalar.Geometry.Gauge.coordinate_apply] using
      (QG.Scalar.Geometry.Gauge.coordinate l).contDiff.contDiffAt.comp (a,n) (hS i)
  simp only [seedTraceScreenBlock,Matrix.of_apply,metricPair]
  exact ContDiffAt.sum fun l _ => ContDiffAt.sum fun j _ =>
    (((seedBondi_tensor_smooth_at.mp hK) l j).mul (hCoordinate i l)).mul (hCoordinate k j)

def seedTraceAngularShear (P : SeedDiamondRawInputs e z τ b)
    (K : FlatFaceRayPoint → Tensor) (H : Harmonics) (j : ModeIndex) (r : ℝ) : ℝ :=
  ∫ n : Angle, dot3 (seedTraceScreenBlock P.q K ((0,r),n.val))
    (sphereHess (H.atMode j) n.val) ∂solid

theorem SeedDiamondRawInputs.traceAngularShear_smoothAt
    (P : SeedDiamondRawInputs e z τ b) {K : FlatFaceRayPoint → Tensor}
    (hK : ∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n))
    (H : Harmonics) (j : ModeIndex) {r : ℝ} (hr : r ∈ Icc 0 P.rim) (m : ℕ) :
    ContDiffAt ℝ m (seedTraceAngularShear P K H j) r := by
  have ha : ((0 : ℝ),r) ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc hr⟩
  exact (seedTrace_project_shear_smoothAt (W := seedTraceScreenBlock P.q K) H j m
    (a := (0,r)) (fun n i k => seedTrace_screenBlock_smoothAt P ha n.val m
      (hK (0,r) ha hr.1 n.val m) i k)).comp r (contDiffAt_const.prodMk contDiffAt_id)

theorem SeedDiamondRawInputs.traceScreenBlock_scale
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) (K : FlatFaceRayPoint → Tensor) (v : Source)
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (n : Space3)
    (hK : v.1 (radialMap P.q a n) = a.2^2 • K (a,n)) :
    tangentBlock (P.realize hχ hz) v.1 a n = a.2^4 • seedTraceScreenBlock P.q K (a,n) := by
  ext i k
  change metricPair (v.1 (radialMap P.q a n)) (polarFrame P.q a n 0 (axis i))
    (polarFrame P.q a n 0 (axis k)) = _
  rw [hK,P.bondiScreen_eq ha n (axis i),P.bondiScreen_eq ha n (axis k),flatFaceMetricPair_scale]
  rw [Matrix.smul_apply,smul_eq_mul,seedTraceScreenBlock,Matrix.of_apply,← pow_succ,← pow_succ]

theorem SeedDiamondRawInputs.traceAngularScalar_smoothAt
    (P : SeedDiamondRawInputs e z τ b) {E : FlatFaceRayPoint → ℝ}
    (hE : ∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val))
    (H : Harmonics) (j : ModeIndex) {r : ℝ} (hr : r ∈ Icc 0 P.rim) (m : ℕ) :
    ContDiffAt ℝ m (fun r => readScalar H j (fun n => E ((0,r),n))) r := by
  have hI := seedTrace_integral_smoothAt (E := fun p => E p * H.atMode j p.2)
    (a := (0,r)) m (fun n => (hE r hr n m).mul
      ((H.smooth j.degree j.component m).contDiffAt.comp ((0,r),n.val) contDiffAt_snd))
  exact hI.comp r (contDiffAt_const.prodMk contDiffAt_id)

/-- Use the vertex scalar germ of the specified displacement and the actual
moved scalar on the complete positive ray. Normalizing the direction
identifies these two expressions on a punctured neighborhood of the tip. -/
theorem SeedDiamondRawInputs.traceScalarExtension
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ {ξ : Four → Four},
        let v := movePoints D.g D.field (A-R) ξ
        polarGauge D.q D.patch ξ v →
        ∃ E : FlatFaceRayPoint → ℝ,
          (∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val)) ∧
          ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = v.2 (radialMap D.q a n) := by
  intro D J R A hR hA ξ v hGauge
  obtain ⟨hSmooth,δ,hδ,C,hC,shift,hPatch,hShift,hShiftLim,hMetric,hScalar,hBlock,hBound⟩ := hGauge
  obtain ⟨F,hF,hEq⟩ := hScalar
  let T (p : FlatFaceRayPoint) : FlatFaceRayPoint := (p.1,seedBondiUnit p.2)
  let V := seedBondiLift P.q
  let E (p : FlatFaceRayPoint) := if 0 < p.1.2 then v.2 (V (T p)) else F (T p)
  have hT (a : QuotientPoint) {n : Space3} (hn : n ≠ 0) (m : ℕ) : ContDiffAt ℝ m T (a,n) := by
    have hP : ContDiffAt ℝ m (Prod.snd : FlatFaceRayPoint → Space3) (a,n) := contDiffAt_snd
    have hN : ContDiffAt ℝ m (seedBondiUnit ∘ (Prod.snd : FlatFaceRayPoint → Space3)) (a,n) :=
      (seedBondiUnit_smooth hn m).comp (a,n) hP
    exact contDiffAt_fst.prodMk hN
  have hTeq (a : QuotientPoint) {n : Space3} (hn : ‖n‖ = 1) : T (a,n) = (a,n) := by
    rw [show T (a,n) = (a,seedBondiUnit n) from rfl,seedBondiUnit_eq hn]
  have hPositive {a : QuotientPoint} (ha : a ∈ D.patch) : 0 < a.2 :=
    (show a ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ha).2.2
  refine ⟨E,?_,?_⟩
  · intro r hr n m
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hn₀ : n.val ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    let p : FlatFaceRayPoint := ((0,r),n.val)
    have hTp : T p = p := hTeq (0,r) hn
    rcases hr.1.eq_or_lt with hzero | hpos
    · subst r
      have hZero : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
      have hFt : ContDiffAt ℝ m (F ∘ T) p :=
        (show ContDiffAt ℝ m F (T p) by rw [hTp]; exact hF n.val hn 0 hZero m).comp p
          (hT (0,0) hn₀ m)
      apply hFt.congr_of_eventuallyEq
      have hBall : ∀ᶠ p' : FlatFaceRayPoint in 𝓝 p,
          p'.1 ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ :=
        continuous_fst.continuousAt.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
          (show p.1 ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ from ⟨hZero,hZero⟩))
      have hNonzero : ∀ᶠ p' : FlatFaceRayPoint in 𝓝 p, p'.2 ≠ 0 :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (isClosed_singleton.isOpen_compl.mem_nhds (show n.val ∈ ({0}ᶜ : Set Space3) from hn₀))
      filter_upwards [hBall,hNonzero] with p' hp' hn'
      by_cases hpos : 0 < p'.1.2
      · change E p' = F (T p')
        rw [show E p' = v.2 (V (T p')) from ite_eq_left hpos]
        exact (hEq p'.1 ⟨hp'.1,hpos,hp'.2.2⟩ (seedBondiUnit p'.2) (seedBondiUnit_norm hn')).symm
      · exact ite_eq_right hpos
    · have hPatch' := D.chart.2.1 (show r ∈ Ioc 0 D.rim from ⟨hpos,hr.2⟩)
      have ha : ((0 : ℝ),r) ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc hr⟩
      let w := V p
      let O : Set Four := Prod.fst ⁻¹' D.slab
      have hw : w ∈ O := P.date (0,r) ha
      have hO : IsOpen O := D.regular.1.preimage continuous_fst
      have hΦ : ContDiffAt ℝ (m+1 : ℕ) D.field w := by
        obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date (D := D) (show w.1 ∈ D.slab from hw)
        obtain ⟨I,hI,hc,hFields⟩ := (e.regularSlices _ d hy hsize hd).smooth
        exact (contDiffOn_infty.mp hFields.scalar (m+1)).contDiffAt
          ((hI.prod isOpen_univ).mem_nhds ⟨hc (abs_le.mp ht),mem_univ _⟩)
      have hMoved : ContDiffAt ℝ m v.2 w :=
        ((((hA.1 m).2.sub (hR.1 m).2)).contDiffAt (hO.mem_nhds hw)).add
          ((hΦ.fderiv_right (by norm_cast)).clm_apply (hSmooth (0,r) hPatch' n.val hn m))
      have hQ := (seedAxis_region_open P.open_u P.open_s).mem_nhds
        (show p ∈ seedAxis_region P.U P.S from ⟨ha,mem_univ _⟩)
      have hV : ContDiffAt ℝ m V (T p) := by rw [hTp]; exact (P.bondiLift_smooth m).contDiffAt hQ
      have hMoved' : ContDiffAt ℝ m v.2 (V (T p)) := by rw [hTp]; exact hMoved
      apply (hMoved'.comp p (hV.comp p (hT (0,r) hn₀ m))).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.snd.continuousAt (x := p)).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hpos)] with p' hp'
      change 0 < p'.1.2 at hp'
      exact ite_eq_left hp'
  · intro a ha n hn
    change E (a,n) = v.2 (V (a,n))
    rw [show E (a,n) = v.2 (V (T (a,n))) from ite_eq_left (hPositive ha),hTeq a hn]

end QG.Scalar.Laboratory
