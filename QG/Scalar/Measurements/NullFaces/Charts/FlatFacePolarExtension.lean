import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
import QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The regular radial extension of the actual vacuum face read. -/

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null QG.Canonical.Null
open private solidIntegral_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem facePolar_solidContDiffAt {F : QuotientPoint × Space3 → ℝ} {q : QuotientPoint}
    (hF : ∀ n : Angle, ContDiffAt ℝ 1 F (q,n.val)) :
    ContDiffAt ℝ 1 (fun a => ∫ n : Angle, F (a,n.val) ∂solid) q := by
  let A : Set (QuotientPoint × Space3) := {p | ContDiffAt ℝ 1 F p}
  let P (p : QuotientPoint × Angle) : QuotientPoint × Space3 := (p.1,p.2.val)
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ hp =>
    (show ContDiffAt ℝ 1 F _ from hp).eventually (by simp)
  have hP : Continuous P := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hSub : ({q} : Set QuotientPoint) ×ˢ (univ : Set Angle) ⊆ P ⁻¹' A := by
    rintro ⟨a,n⟩ ⟨ha,_⟩
    have he : a = q := ha
    subst a
    exact hF n
  have hAngle : IsCompact (univ : Set Angle) := by
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    exact isCompact_univ
  obtain ⟨U,V,hU,_,h0,hUV,hUA⟩ :=
    generalized_tube_lemma isCompact_singleton hAngle (hA.preimage hP) hSub
  exact (solidIntegral_smooth 1 hU
    (fun a ha n => hUA (show (a,n) ∈ U ×ˢ V from ⟨ha,hUV (mem_univ n)⟩))).contDiffAt (hU.mem_nhds (h0 rfl))

private theorem facePolar_sphereHessContDiffAt (H : Harmonics) (m : ModeIndex)
    {n : Space3} (hn : n ≠ 0) (i j : Axis) :
    ContDiffAt ℝ 1 (fun y => sphereHess (H.atMode m) y i j) n := by
  have hC (a : Axis) : ContDiffAt ℝ 1 (fun y : Space3 => y a) n :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt
  have hP (i j : Axis) : ContDiffAt ℝ 1 (fun y => Project y i j) n :=
    contDiffAt_const.sub (((hC i).mul (hC j)).div ((contDiffAt_norm ℝ hn).pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))
  let B (y : Space3) : Mat3 := Matrix.of fun i j => partialD (partialD (H.atMode m) i) j y
  have hB (i j : Axis) : ContDiffAt ℝ 1 (fun y => B y i j) n := by
    have h := (H.smooth m.degree m.component 3).fderiv_right (m := 2) (by norm_num)
    have hδ : ContDiff ℝ 2 (partialD (H.atMode m) i) := h.clm_apply contDiff_const
    exact ((hδ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).contDiffAt
  have hPB (i j : Axis) : ContDiffAt ℝ 1 (fun y => (Project y * B y) i j) n := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hP i k).mul (hB k j)
  change ContDiffAt ℝ 1 (fun y => TTproject y (B y) i j) n
  simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  have hPBP : ContDiffAt ℝ 1 (fun y => (Project y * B y * Project y) i j) n := by
    change ContDiffAt ℝ 1 (fun y => ∑ k, (Project y * B y) i k * Project y k j) n
    exact ContDiffAt.sum fun k _ => (hPB i k).mul (hP k j)
  exact hPBP.sub
    (((ContDiffAt.sum fun k _ => hPB k k).div_const 2).mul (hP i j))

private theorem facePolar_projectContDiffAt {W : QuotientPoint × Space3 → Mat3}
    (H : Harmonics) (j : ModeIndex) {q : QuotientPoint}
    (hW : ∀ n : Angle, ∀ i k : Axis, ContDiffAt ℝ 1 (fun p => W p i k) (q,n.val)) :
    ContDiffAt ℝ 1 (fun a => ∫ n : Angle, dot3 (W (a,n.val))
      (sphereHess (H.atMode j) n.val) ∂solid) q := by
  refine facePolar_solidContDiffAt (F := fun p => dot3 (W p) (sphereHess (H.atMode j) p.2)) ?_
  intro n
  have hn : n.val ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
  unfold dot3
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (hW n i k).mul
    ((facePolar_sphereHessContDiffAt H j hn i k).comp (q,n.val) contDiffAt_snd)

private theorem facePolar_rawContDiffAt {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {D : Diamond e b (0 : Label)}
    {v : Source} (H : Harmonics) (j : ModeIndex) {r : ℝ}
    (hr : 0 < r) (hPatch : (0,r) ∈ D.patch)
    (hV : ∀ n : Angle, ∀ i k : Index, ContDiffAt ℝ 1 (fun p => v.1 p i k)
      (radialMap D.q (0,r) n.val)) :
    ContDiffAt ℝ 1 (fun s => rawEven D H v j s 0) r := by
  have hQ := ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds hPatch))
  have hBlock : ContDiffAt ℝ 1 (fun a => ∫ n : Angle,
      dot3 (tangentBlock D v.1 a n.val) (sphereHess (H.atMode j) n.val) ∂solid) (0,r) := by
    refine facePolar_projectContDiffAt (W := fun p => tangentBlock D v.1 p.1 p.2) H j ?_
    intro n i k
    have hQ' := hQ.comp ((0,r),n.val) contDiffAt_fst
    have hp : ContDiffAt ℝ 1 (fun p : QuotientPoint × Space3 => radialMap D.q p.1 p.2)
        ((0,r),n.val) := hQ'.fst.prodMk (hQ'.snd.smul contDiffAt_snd)
    let Z (a : QuotientPoint × Space3) (i : Axis) : Four :=
      (0,(D.q a.1).2 • (axis i - ⟪a.2,axis i⟫_ℝ • a.2))
    have hZ (j : Axis) : ContDiffAt ℝ 1 (fun p => Z p j) ((0,r),n.val) :=
      contDiffAt_const.prodMk (hQ'.snd.smul
        (contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd)))
    have hZeq (p : QuotientPoint × Space3) (i : Axis) :
        polarFrame D.q p.1 p.2 0 (axis i) = Z p i := by simp [polarFrame,Z]
    have hEntry (s t : Index) := (hV n s t).comp ((0,r),n.val) hp
    simp only [QG.Canonical.Null.tangentBlock, Matrix.of_apply, hZeq, metricPair]
    refine ContDiffAt.sum fun s _ => ContDiffAt.sum fun t _ => ?_
    simpa only [Function.comp_def, QG.Scalar.Geometry.Gauge.coordinate_apply] using
      ((hEntry s t).mul ((QG.Scalar.Geometry.Gauge.coordinate s).contDiff.contDiffAt.comp
        ((0,r),n.val) (hZ i))).mul
        ((QG.Scalar.Geometry.Gauge.coordinate t).contDiff.contDiffAt.comp ((0,r),n.val) (hZ k))
  have hAngular : ContDiffAt ℝ 1 (fun s => ∫ n : Angle,
      dot3 (tangentBlock D v.1 (0,s) n.val) (sphereHess (H.atMode j) n.val) ∂solid) r :=
    hBlock.comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hDenom : ContDiffAt ℝ 1 (fun s : ℝ => s^2 * (angular j * (angular j-2))) r :=
    (contDiffAt_id.pow 2).mul contDiffAt_const
  have he (s : ℝ) : rawEven D H v j s 0 =
      polarA c (angular j) * s * ((∫ n : Angle,
        dot3 (tangentBlock D v.1 (0,s) n.val) (sphereHess (H.atMode j) n.val) ∂solid) /
        (s^2 * (angular j * (angular j-2)))) := by
    simp only [QG.Canonical.Null.rawEven, Matrix.cons_val_zero, mul_assoc]
  simp_rw [he]
  by_cases hz : angular j * (angular j-2) = 0
  · simp [hz, contDiffAt_const]
  · exact (contDiffAt_const.mul contDiffAt_id).mul
      (hAngular.div hDenom (mul_ne_zero (pow_ne_zero _ hr.ne') hz))

private theorem facePolar_regularGluing {F G : ℝ → ℝ} {T P : Set ℝ}
    (hT : IsOpen T) (hP : IsOpen P) (hF : ContDiffOn ℝ 1 F T)
    (hG : ContDiffOn ℝ 1 G P) (he : EqOn F G (T ∩ P)) {R : ℝ}
    (hSub : Icc 0 R ⊆ T ∪ P) :
    ∃ Y : ℝ → ℝ, ContDiff ℝ 1 Y ∧
      (∀ r ∈ Icc 0 R, r ∈ T → Y =ᶠ[𝓝 r] F) ∧
      ∀ r ∈ Icc 0 R, r ∈ P → Y =ᶠ[𝓝 r] G := by
  classical
  let K (r : ℝ) := if r ∈ T then F r else G r
  have hKT : EqOn K F T := fun r hr => ite_eq_left hr
  have hKP : EqOn K G P := fun r hr => by
    by_cases hrt : r ∈ T
    · exact (ite_eq_left hrt).trans (he ⟨hrt,hr⟩)
    · exact ite_eq_right hrt
  have hK (r : ℝ) (hr : r ∈ T ∪ P) : ContDiffAt ℝ 1 K r := by
    rcases hr with hr | hr
    · exact (hF.contDiffAt (hT.mem_nhds hr)).congr_of_eventuallyEq
        (mem_of_superset (hT.mem_nhds hr) fun _ hs => hKT hs)
    · exact (hG.contDiffAt (hP.mem_nhds hr)).congr_of_eventuallyEq
        (mem_of_superset (hP.mem_nhds hr) fun _ hs => hKP hs)
  obtain ⟨L,hL,hKL,hLS⟩ := exists_compact_between isCompact_Icc (hT.union hP) hSub
  obtain ⟨M,hM,hKM,hML⟩ := exists_compact_between isCompact_Icc isOpen_interior hKL
  obtain ⟨ρ,hρ,_,hρSupp,hρOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (1 : ℕ∞)) isOpen_interior hM.isClosed hML
  let W (r : ℝ) := ρ r * K r
  have hW : ContDiff ℝ 1 W := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    by_cases hr : r ∈ T ∪ P
    · exact hρ.contDiffAt.mul (hK r hr)
    · have hrL : r ∉ L := fun h => hr (hLS h)
      have hz : W =ᶠ[𝓝 r] (fun _ => 0) := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hrL] with s hs
        have hzs : s ∉ Function.support ρ := fun hs' => hs (interior_subset (hρSupp ▸ hs'))
        simp [W, Function.notMem_support.mp hzs]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hρg (r : ℝ) (hr : r ∈ Icc 0 R) : ρ =ᶠ[𝓝 r] (fun _ => 1) := by
    filter_upwards [isOpen_interior.mem_nhds (hKM hr)] with s hs
    exact (hρOne s).mp (interior_subset hs)
  refine ⟨W,hW,fun r hr hrt => ?_,fun r hr hrp => ?_⟩
  · filter_upwards [hρg r hr, hT.mem_nhds hrt] with s hs hst
    change ρ s = 1 at hs
    change ρ s * K s = F s
    rw [hs,hKT hst,one_mul]
  · filter_upwards [hρg r hr, hP.mem_nhds hrp] with s hs hsp
    change ρ s = 1 at hs
    change ρ s * K s = G s
    rw [hs,hKP hsp,one_mul]

private theorem facePolar_moveFlatContDiffAt {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {D : Diamond e b (0 : Label)}
    {J R A : Source} {ξ : Four → Four}
    (hR : Green c D.g D.field D.slab J R true)
    (hA : Green c D.g D.field D.slab J A false) {p : Four} (hp : p.1 ∈ D.slab)
    (hξ : ContDiffAt ℝ 2 ξ p) :
    let v := movePoints D.g D.field (A-R) ξ
    (∀ i k : Index, ContDiffAt ℝ 1 (fun q => v.1 q i k) p) ∧ ContDiffAt ℝ 1 v.2 p := by
  intro v
  have hU := (D.regular.1.preimage continuous_fst).mem_nhds hp
  have hFields := seedVacuum_diamondFields D rfl
  have hx (i : Index) : ContDiffAt ℝ 2 (fun q => at4 (ξ q) i) p := by
    simpa only [Function.comp_def, QG.Scalar.Geometry.Gauge.coordinate_apply] using
      (QG.Scalar.Geometry.Gauge.coordinate i).contDiff.contDiffAt.comp p hξ
  refine ⟨fun i k => ?_, ?_⟩
  · have hA' := QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp ((hA.1 1).1.contDiffAt hU) i k
    have hR' := QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp ((hR.1 1).1.contDiffAt hU) i k
    have hLie : ContDiffAt ℝ 1 (fun q => lie D.g ξ q i k) p := by
      rw [hFields.1]
      simp only [lie, Matrix.of_apply]
      refine ContDiffAt.sum fun a _ => ?_
      have hd (j : Index) : ContDiffAt ℝ 1 (fun q => d4 (fun s => at4 (ξ s) a) j q) p :=
        ((hx a).fderiv_right (by norm_num)).clm_apply contDiffAt_const
      have hc : (fun q : Four => d4 (fun _ => vacuumTensor i k) a q) = fun _ => 0 := by
        funext q
        simp [d4]
      simp only [hc, mul_zero, zero_add]
      exact (contDiffAt_const.mul (hd i)).add (contDiffAt_const.mul (hd k))
    exact (hA'.sub hR').add hLie
  · have hv : v.2 = A.2 - R.2 := by
      funext q
      simp [v, movePoints, hFields.2.1, Pi.sub_apply]
    rw [hv]
    exact ((hA.1 1).2.contDiffAt hU).sub ((hR.1 1).2.contDiffAt hU)

private theorem facePolar_scalarContDiffAt {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {D : Diamond e b (0 : Label)}
    {v : Source} (H : Harmonics) (j : ModeIndex) {r : ℝ}
    (hPatch : (0,r) ∈ D.patch)
    (hV : ∀ n : Angle, ContDiffAt ℝ 1 v.2 (radialMap D.q (0,r) n.val)) :
    ContDiffAt ℝ 1 (fun s => rawEven D H v j s 1) r := by
  have hQ := ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds hPatch))
  have hProject : ContDiffAt ℝ 1 (fun a =>
      readScalar H j (fun n => v.2 (radialMap D.q a n))) (0,r) := by
    refine facePolar_solidContDiffAt (F := fun p =>
      v.2 (radialMap D.q p.1 p.2) * H.atMode j p.2) ?_
    intro n
    have hQ' := hQ.comp ((0,r),n.val) contDiffAt_fst
    have hp : ContDiffAt ℝ 1 (fun p : QuotientPoint × Space3 => radialMap D.q p.1 p.2)
        ((0,r),n.val) := hQ'.fst.prodMk (hQ'.snd.smul contDiffAt_snd)
    exact ((hV n).comp ((0,r),n.val) hp).mul
      ((H.smooth j.degree j.component 1).contDiffAt.comp ((0,r),n.val) contDiffAt_snd)
  exact contDiffAt_id.mul (hProject.comp r (contDiffAt_const.prodMk contDiffAt_id))

/-- The vertex part of the certified polar gauge supplies a cubic
extension of the first even coefficient. On the full positive ray the
extension and its derivative agree with the actual original-coordinate
Green read, including the marked rim. -/
theorem SeedDiamondRawInputs.vacuum_rawEven_germ
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v →
      ∀ (H : Harmonics) (j : ModeIndex), 2 ≤ j.degree →
      ∃ Y : ℝ → ℝ, ContDiff ℝ 1 Y ∧ Y 0 = 0 ∧ deriv Y 0 = 0 ∧
        ∀ r ∈ Ioc 0 D.rim, rawEven D H v j r 0 = Y r ∧
          (deriv (rawEven D H v j) r) 0 = deriv Y r ∧ Y =ᶠ[𝓝 r] fun s => rawEven D H v j s 0 := by
  classical
  intro D J R A hR hA ξ v hGauge H j hj
  obtain ⟨hSmooth,δ,hδ,C,hC,shift,hPatch,hShift,hShiftLim,hv₁,hv₂,hBlock,hBound⟩ := hGauge
  choose W hW hEq using hBlock
  let Q (p : QuotientPoint × Space3) : Mat3 := Matrix.of fun i k => W i k p
  let F (r : ℝ) := (polarA c (angular j)/(angular j*(angular j-2))) * r^3 *
    ∫ n : Angle, dot3 (Q ((0,r),n.val)) (sphereHess (H.atMode j) n.val) ∂solid
  let G (r : ℝ) := rawEven D H v j r 0
  have hGerm : ContDiffAt ℝ 1 (fun r => ∫ n : Angle,
      dot3 (Q ((0,r),n.val)) (sphereHess (H.atMode j) n.val) ∂solid) 0 := by
    have hg := facePolar_projectContDiffAt (W := Q) H j (q := (0,0)) (fun n i k =>
      hW i k n.val (mem_sphere_zero_iff_norm.mp n.property) 0
        ⟨neg_lt_zero.mpr hδ,hδ⟩ 1)
    exact hg.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hF₀ : ContDiffAt ℝ 1 F 0 := (contDiffAt_const.mul (contDiffAt_id.pow 3)).mul hGerm
  have hJr : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  have hAngular : 6 ≤ angular j := by
    unfold angular
    nlinarith [mul_nonneg (sub_nonneg.mpr hJr) (show 0 ≤ (j.degree : ℝ)+3 by positivity)]
  have hAngular₀ : angular j ≠ 0 := by linarith
  have hAngular₂ : angular j - 2 ≠ 0 := by linarith
  let T : Set ℝ := {r | ContDiffAt ℝ 1 F r} ∩ Ioo (-δ) (min δ D.rim)
  let S : Set ℝ := Ioi 0 ∩ (fun r => ((0,r) : QuotientPoint)) ⁻¹' D.patch
  have hT : IsOpen T := (isOpen_iff_mem_nhds.mpr fun _ hp =>
    (show ContDiffAt ℝ 1 F _ from hp).eventually (by simp)).inter isOpen_Ioo
  have hS : IsOpen S := isOpen_Ioi.inter (D.chart.1.preimage (continuous_const.prodMk continuous_id))
  have hT₀ : 0 ∈ T := ⟨hF₀,neg_lt_zero.mpr hδ,lt_min hδ D.regular.2.2.2.2.2.1⟩
  have hOn (r : ℝ) (hr : r ∈ S) (n : Angle) :
      (∀ i k : Index, ContDiffAt ℝ 1 (fun p => v.1 p i k) (radialMap D.q (0,r) n.val)) ∧
        ContDiffAt ℝ 1 v.2 (radialMap D.q (0,r) n.val) :=
    facePolar_moveFlatContDiffAt hR hA ((D.upper.oriented (0,r) hr.2).1)
      (hSmooth (0,r) hr.2 n.val (mem_sphere_zero_iff_norm.mp n.property) 2)
  have hGn (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ 1 G r :=
    facePolar_rawContDiffAt H j hr.1 hr.2 (fun n => (hOn r hr n).1)
  have he : EqOn F G (T ∩ S) := by
    intro r hr
    have hrpos : 0 < r := hr.2.1
    have hrδ := (lt_min_iff.mp hr.1.2.2).1
    have hrD := (lt_min_iff.mp hr.1.2.2).2
    have haq : ((0,r) : QuotientPoint) ∈ Ioo (-δ) δ ×ˢ Ioo 0 δ :=
      ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,hrpos,hrδ⟩
    have hScale (n : Angle) : tangentBlock D v.1 (0,r) n.val =
        r^4 • Q ((0,r),n.val) := by
      ext i k
      have hm := hEq i k (0,r) haq n.val (mem_sphere_zero_iff_norm.mp n.property)
      change Q ((0,r),n.val) i k = tangentBlock D v.1 (0,r) n.val i k / r^4 at hm
      rw [Matrix.smul_apply,hm,smul_eq_mul]
      field_simp [hrpos.ne']
    have hI : (∫ n : Angle,
        dot3 (tangentBlock D v.1 (0,r) n.val) (sphereHess (H.atMode j) n.val) ∂solid) =
        r^4 * ∫ n : Angle, dot3 (Q ((0,r),n.val)) (sphereHess (H.atMode j) n.val) ∂solid := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun n => by
        dsimp only
        rw [hScale n]
        simp only [dot3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    simp only [F, G, QG.Canonical.Null.rawEven, Matrix.cons_val_zero, hI]
    field_simp [hAngular₀,hAngular₂,hrpos.ne']
  have hSub : Icc 0 D.rim ⊆ T ∪ S := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · exact Or.inl (h ▸ hT₀)
    · exact Or.inr ⟨h, D.chart.2.1 ⟨h,hr.2⟩⟩
  obtain ⟨Y,hY,hYeq,hYg⟩ := facePolar_regularGluing hT hS
    (fun r hr => (show ContDiffAt ℝ 1 F r from hr.1).contDiffWithinAt) (fun r hr => (hGn r hr).contDiffWithinAt)
    he hSub
  have hY₀ : Y 0 = 0 := by
    rw [(hYeq 0 ⟨le_rfl,D.regular.2.2.2.2.2.1.le⟩ hT₀).eq_of_nhds]
    simp [F]
  have hSlope : HasDerivAt Y 0 0 := by
    have hI := (contDiffAt_const (c := polarA c (angular j)/(angular j*(angular j-2))).mul hGerm).differentiableAt_one.hasDerivAt
    have hF' := ((hasDerivAt_id (0 : ℝ)).pow 3).mul hI
    have hFzero : HasDerivAt F 0 0 := by
      convert hF' using 1
      · funext r
        simp only [F, Pi.mul_apply, Pi.pow_apply, id_eq]
        ring
      · norm_num
    exact hFzero.congr_of_eventuallyEq (hYeq 0 ⟨le_rfl,D.regular.2.2.2.2.2.1.le⟩ hT₀)
  refine ⟨Y,hY,hY₀,hSlope.deriv,fun r hr => ?_⟩
  have hrs : r ∈ S := ⟨hr.1,D.chart.2.1 hr⟩
  have hLoc := hYg r (Ioc_subset_Icc_self hr) hrs
  have hScalar := facePolar_scalarContDiffAt H j hrs.2 (fun n => (hOn r hrs n).2)
  have hDuo : DifferentiableAt ℝ (rawEven D H v j) r := by
    apply differentiableAt_pi.mpr
    intro k
    fin_cases k
    · exact (hGn r hrs).differentiableAt (by simp)
    · exact hScalar.differentiableAt (by simp)
  have hDeriv := (hasDerivAt_pi.mp hDuo.hasDerivAt 0).deriv
  exact ⟨hLoc.eq_of_nhds.symm, hDeriv.symm.trans hLoc.deriv_eq.symm, hLoc⟩


/-- The extension agrees in value and ordinary radial derivative up to
and including the marked rim. -/
theorem SeedDiamondRawInputs.vacuum_rawEven_extension
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v →
      ∀ (H : Harmonics) (j : ModeIndex), 2 ≤ j.degree →
      ∃ Y : ℝ → ℝ, ContDiff ℝ 1 Y ∧ Y 0 = 0 ∧ deriv Y 0 = 0 ∧
        ∀ r ∈ Ioc 0 D.rim, rawEven D H v j r 0 = Y r ∧
          (deriv (rawEven D H v j) r) 0 = deriv Y r := by
  intro D J R A hR hA ξ v hGauge H j hj
  obtain ⟨Y,hY,h₀,hd₀,hRead⟩ := P.vacuum_rawEven_germ hχ hz hR hA hGauge H j hj
  exact ⟨Y,hY,h₀,hd₀,fun r hr => ⟨(hRead r hr).1,(hRead r hr).2.1⟩⟩

end QG.Scalar.Laboratory
