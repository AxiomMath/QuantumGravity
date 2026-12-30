import QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
import QG.Scalar.Measurements.NullFaces.Charts.FaceADMRawFlux

/-! Attach the signed reads to the actual Ward perturbations and matched charts. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open NativePilotAdmission PilotGrazingNewtonMargin

open private extend_radial_interval from QG.Scalar.Measurements.NullFaces.Charts.FaceSignedChartJet
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private reference_areal_strictMono from QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedCuts
open private matched_radialTangents matchedNormal_value from QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedNormals
open private seed_metric_reflection from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Common open rectangle for the signed chart and the original ADM dates.
The radial interval includes the entire marked face, including both cuts. -/
structure FaceWardSignedReadChart (q : QuotientPoint → QuotientPoint) (slab : Set ℝ) (R : ℝ) where
  U : Set ℝ
  I : Set ℝ
  openU : IsOpen U
  openI : IsOpen I
  convexI : Convex ℝ I
  transverse : (0 : ℝ) ∈ U
  radial : Icc 0 R ⊆ I
  smooth : ContDiffOn ℝ 4 q (U ×ˢ I)
  dates : ∀ a ∈ U ×ˢ I, (q a).1 ∈ slab
  axis : ∀ u ∈ U, (q (u,0)).2 = 0

private theorem signedReadChart_of_marked {q : QuotientPoint → QuotientPoint}
    {slab : Set ℝ} (hslab : IsOpen slab) {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ r ∈ Icc 0 R, ContDiffAt ℝ 4 q (0,r))
    (hdates : ∀ r ∈ Icc 0 R, (q (0,r)).1 ∈ slab)
    (haxis : ∀ᶠ u in 𝓝 (0 : ℝ), (q (u,0)).2 = 0) :
    Nonempty (FaceWardSignedReadChart q slab R) := by
  let O : Set QuotientPoint := {a | ContDiffAt ℝ 4 q a ∧ (q a).1 ∈ slab}
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    exact (ha.1.eventually (by norm_num)).and
      (ha.1.continuousAt.fst.preimage_mem_nhds (hslab.mem_nhds ha.2))
  obtain ⟨U,S,hU,hS,h0,hRS,hUS⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) isCompact_Icc hO
      (show {0} ×ˢ Icc 0 R ⊆ O from by
        rintro ⟨u,r⟩ ⟨hu,hr⟩
        have hu' : u = 0 := hu
        subst u
        exact ⟨hq r hr,hdates r hr⟩)
  obtain ⟨I,hI,hconv,hIR,hIS⟩ := extend_radial_interval hR hS hRS
  let V := U ∩ interior {u : ℝ | (q (u,0)).2 = 0}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hV0 : (0 : ℝ) ∈ V := ⟨h0 rfl,mem_interior_iff_mem_nhds.mpr haxis⟩
  have hSub : V ×ˢ I ⊆ O := (prod_mono inter_subset_left hIS).trans hUS
  exact ⟨⟨V,I,hV,hI,hconv,hV0,hIR,
    fun a ha => (hSub ha).1.contDiffWithinAt, fun a ha => (hSub ha).2,
    fun u hu => (show u ∈ {s : ℝ | (q (s,0)).2 = 0} from interior_subset hu.2)⟩⟩

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}

/-- The canonical upper areal chart has the common signed rectangle of
physical readout, using its proper-time vertex extension. -/
theorem faceWard_futureReadChart (D : QG.Canonical.Null.Diamond e b z) :
    Nonempty (FaceWardSignedReadChart D.q D.slab D.rim) := by
  obtain ⟨δ,hδ,_,hSmooth,hAxis⟩ := D.upper.vertex
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hR := D.regular.2.2.2.2.2.1
  refine signedReadChart_of_marked D.regular.1 hR.le (fun r hr => ?_) (fun r hr => ?_) ?_
  · rcases hr.1.eq_or_lt with h | h
    · subst r
      exact ((hSmooth 4).1.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h0,h0⟩))
    · have hp := D.chart.2.1 ⟨h,hr.2⟩
      exact ((D.chart.2.2.1 4).1.contDiffAt (D.chart.1.mem_nhds hp))
  · rcases hr.1.eq_or_lt with h | h
    · subst r
      exact (hAxis 0 h0).2.1
    · exact (D.upper.oriented (0,r) (D.chart.2.1 ⟨h,hr.2⟩)).1
  · filter_upwards [isOpen_Ioo.mem_nhds h0] with u hu
    exact (hAxis u hu).1

/-- Retain the original outgoing ADM chart in the matched witness so its
signed vertex jets remain available. -/
theorem faceWard_pastMatchedReadChart (D : QG.Canonical.Null.Diamond e b z)
    {χ : Test} (hχ : Completion χ) {p : Param} (hz : Seed c χ p z) :
    ∃ (A : FacePastArealADMChart D)
      (hEinstein : ∀ r ∈ Ioo 0 A.rim,
        HasDerivAt (fun s => s * (A.negTimeTime s / A.k s)) (A.k r) r),
      Nonempty (FaceWardSignedReadChart A.q D.slab A.rim) ∧
      (∀ r ∈ Icc 0 D.rim, A.q (0,r) = (-(D.q (0,r)).1,(D.q (0,r)).2)) ∧
      ∀ r ∈ Ioc 0 D.rim, ∀ n : Space3, ‖n‖ = 1 →
        let U := polarFrame D.q (0,r) n ((D.k (0,r))⁻¹, -(D.V (0,r)/r) / (2 * D.k (0,r))) 0
        polarFrame A.q (0,r) n (0,1) 0 = reflectADML (polarFrame D.q (0,r) n (0,1) 0) ∧
        HasDerivAt (fun s : ℝ => faceArealCartesianADM A.q
          (faceCanonicalPastNormalChart (A.toCanonical hEinstein) (s,r • n))) (reflectADML U) 0 := by
  let F := facePast_sphericalReflectedTube (facePast_sphericalFields_of_seed D hχ hz) hz
  have hTip := facePast_tip_eq_neg_future (D := D) (fun q hq _ v => seed_metric_reflection hz q hq v)
  obtain ⟨R,hR⟩ := facePast_reference_of_tip_eq_with_hit F hTip
  obtain ⟨A,hA⟩ := facePast_arealADMChart_exists_with_hit R
  have hEinstein (r : ℝ) (hr : r ∈ Ioo 0 A.rim) := A.angularEinstein hr
  let G := A.toCanonical hEinstein
  have hMatch (r : ℝ) (hr : r ∈ Icc 0 D.rim) :
      G.q (0,r) = (-(D.q (0,r)).1,(D.q (0,r)).2) := by
    rcases hr.1.eq_or_lt with h | h
    · subst r
      rw [G.ends.1,D.ends.2.2.1,hTip]
    · have hr' : r ∈ Ioc 0 D.rim := ⟨h,hr.2⟩
      obtain ⟨ht,hRay,hRadius⟩ := hA r (A.rim_eq ▸ hr')
      obtain ⟨hu,hRef,hRefRadius⟩ := hR r hr'
      let q := A.q (0,r)
      let u := (-pilotBondiTime D r,pilotBondiRadius D r)
      change q.1 ∈ Ioc D.past 0 at ht
      change u.1 ∈ Ioc D.past 0 at hu
      change q.2 = R.ray q.1 at hRay
      change R.ray u.1 = u.2 at hRef
      change facePast_radius R.adm q = r at hRadius
      change facePast_radius R.adm u = r at hRefRadius
      have hFirst : q.1 = u.1 := (reference_areal_strictMono R).injOn
        (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hu) (by
          rw [← hRay, hRef]
          exact hRadius.trans hRefRadius.symm)
      exact Prod.ext hFirst (hRay.trans (hFirst ▸ hRef))
  refine ⟨A,hEinstein,?_,hMatch,?_⟩
  · refine signedReadChart_of_marked D.regular.1 A.rim_pos.le
      (fun r hr => A.q_smooth r (A.radial_subset hr)) (fun r hr => ?_) (A.proper_time.mono fun _ h => h.1)
    apply D.regular.2.1
    rcases hr.1.eq_or_lt with h | h
    · subst r
      rw [A.ends.1]
      exact ⟨le_rfl,D.regular.2.2.1.le.trans D.regular.2.2.2.1.le⟩
    · have ht := (hA r ⟨h,hr.2⟩).1
      exact ⟨ht.1.le,ht.2.trans D.regular.2.2.2.1.le⟩
  · intro r hr n hn
    have hFrame := (faceCanonicalPastNormalChart_normal_deriv G (A.rim_eq ▸ hr) hn).1
    exact ⟨matched_radialTangents G A.rim_eq hMatch hr n, hFrame.congr_deriv
      (matchedNormal_value G A.rim_eq hMatch hz hr ((hA r (A.rim_eq ▸ hr)).1) hn)⟩

private theorem wardBackground_smooth (D : QG.Canonical.Null.Diamond e b z) (i j : Index) :
    ContDiffOn ℝ ∞ (fun p => D.g p i j) (Prod.fst ⁻¹' D.slab) := by
  intro p hp
  obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date hp
  obtain ⟨J,hJ,hc,hSmooth⟩ := (e.regularSlices _ d hy hsize hd).smooth
  exact ((hSmooth.metric c i j).contDiffAt ((hJ.prod isOpen_univ).mem_nhds
    ⟨hc (abs_le.mp ht),mem_univ _⟩)).contDiffWithinAt

private theorem wardBackground_invertible (D : QG.Canonical.Null.Diamond e b z)
    (p : Four) (hp : p ∈ Prod.fst ⁻¹' D.slab) : (D.g p).det ≠ 0 := by
  obtain ⟨d,hd,hy,hsize,ht⟩ := diamond_regular_date hp
  obtain ⟨hb,hs,_⟩ := (e.evolution _ d hy hsize hd).1.2 p.1 (abs_le.mp ht)
  obtain ⟨_,_,_,hdet⟩ := (e.constrained _ hb hs).1.margins p.2
  exact (show (D.g p).det < 0 by simpa only [Pi.zero_apply, add_zero, liftMetric,
    QG.Canonical.Null.Diamond.g, QG.Canonical.waitMetric, QG.Canonical.segment, metricPath] using hdet).ne

/-- The normalized original Ward variation gives the three jointly C³
unweighted reads with zero vertex values in the very same chart. The
smoothness and symmetry assumptions concern the original Ward wave. -/
theorem faceWard_matchedObserverReads {q : QuotientPoint → QuotientPoint} {R : ℝ}
    (Q : FaceWardSignedReadChart q D.slab R) (hR : 0 ≤ R) (v : Label)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => (faceWardVariation D v).1 p i j) (Prod.fst ⁻¹' D.slab))
    (hs : ∀ t ∈ D.slab, ((faceWardVariation D v).1 (t,0)).IsSymm)
    (H : Harmonics) (m : ModeIndex) (hl : 0 < m.degree) :
    let w := movePoints D.g D.field (faceWardVariation D v)
      (faceWardObserverDisplacement D.g (faceWardVariation D v))
    ∃ ρ, ContDiffOn ℝ 3 ρ (Q.U ×ˢ Q.I) ∧
      (∀ a ∈ Q.U ×ˢ Q.I, (q a).2 = a.2 * ρ a) ∧
      ContDiffOn ℝ 3 (faceWardRadialRead q w.1 H m) (Q.U ×ˢ Q.I) ∧
      ContDiffOn ℝ 3 (faceWardMixedRead q ρ w.1 H m) (Q.U ×ˢ Q.I) ∧
      ContDiffOn ℝ 3 (faceWardTraceRead q ρ w.1 H m) (Q.U ×ˢ Q.I) ∧
      ∀ u ∈ Q.U, faceWardRadialRead q w.1 H m (u,0) = 0 ∧
        faceWardMixedRead q ρ w.1 H m (u,0) = 0 ∧ faceWardTraceRead q ρ w.1 H m (u,0) = 0 := by
  intro w
  have h0 := Q.radial ⟨le_rfl,hR⟩
  obtain ⟨ρ,hρ,hFactor⟩ := faceWardChartRadius_factor Q.openU Q.openI Q.convexI h0 Q.smooth Q.axis
  let S : Set Four := Prod.fst ⁻¹' D.slab
  have hS : IsOpen S := D.regular.1.preimage continuous_fst
  have hW (i j : Index) : ContDiffOn ℝ 3 (fun p => w.1 p i j) S :=
    ((faceWardObserverDisplacement_metric_smooth (φ := D.field) hS (wardBackground_smooth D)
      hh (wardBackground_invertible D) i j).mono (fun p hp => ⟨hp,hp⟩)).of_le (by simp)
  obtain ⟨hRad,hMix,hTrace⟩ := faceWardReads_smooth (Q.openU.prod Q.openI) hS Q.smooth
    hρ hW (fun a ha _ => Q.dates a ha) H m
  refine ⟨ρ,hρ,hFactor,hRad,hMix,hTrace,fun u hu => ?_⟩
  have ht := Q.dates (u,0) ⟨hu,h0⟩
  have hAxis := (faceWardObserverDisplacement_normalizes (φ := D.field) hS (wardBackground_smooth D)
    hh (wardBackground_invertible D) (show ((q (u,0)).1, (0 : Space3)) ∈ S from ht)
    (original_symm ((q (u,0)).1,0) ht) (hs _ ht)).2.2
  exact faceWardReads_vertex_zero (Q.axis u hu) hAxis H m hl

/-- The spacetime metric zero germs at the individual rim points give
one common angular collar. -/
theorem faceWard_matchedRimZero {q : QuotientPoint → QuotientPoint}
    {R b₀ : ℝ} {w : Source} (hq : ContinuousAt q (0,R)) (hRim : q (0,R) = (0,b₀))
    (hzero : ∀ n : Angle, ZeroPerturbationGerm w (0,b₀ • n.val)) :
    ∀ᶠ a in 𝓝 ((0,R) : QuotientPoint), ∀ n : Angle, w.1 (radialMap q a n.val) = 0 := by
  let Z : Set (QuotientPoint × Angle) := {p | w.1 (radialMap q p.1 p.2.val) = 0}
  have hSub : ({(0,R)} : Set QuotientPoint) ×ˢ (univ : Set Angle) ⊆ interior Z := by
    rintro ⟨a,n⟩ ⟨ha,_⟩
    have ha' : a = (0,R) := ha
    subst a
    let P (p : QuotientPoint × Angle) := radialMap q p.1 p.2.val
    have hQ := hq.comp (f := Prod.fst) (x := ((0,R),n)) continuous_fst.continuousAt
    have hN : ContinuousAt (fun p : QuotientPoint × Angle => p.2.val) ((0,R),n) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt
    have hP : ContinuousAt P ((0,R),n) := hQ.fst.prodMk (hQ.snd.smul hN)
    have hAt : P ((0,R),n) = (0,b₀ • n.val) := by simp [P,radialMap,hRim]
    have hNear : {y : Four | w.1 y = 0} ∈ 𝓝 (P ((0,R),n)) := by
      rw [hAt]
      exact (hzero n).1
    exact mem_interior_iff_mem_nhds.mpr (hP.preimage_mem_nhds hNear)
  have hAngle : IsCompact (univ : Set Angle) :=
    by
      let : CompactSpace Angle :=
        isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
      exact isCompact_univ
  obtain ⟨U,V,hU,_,h0,hUV,hUZ⟩ :=
    generalized_tube_lemma isCompact_singleton hAngle isOpen_interior hSub
  exact mem_of_superset (hU.mem_nhds (h0 rfl)) fun a ha n =>
    (show (a,n) ∈ Z from interior_subset (hUZ ⟨ha,hUV (mem_univ n)⟩))

private def polarMode (l : ℕ) (j : Fin (2*l+1)) (hl : 2 ≤ l) : ModeIndex where
  type := .polar
  degree := l
  component := j
  high := fun _ => hl

/-- The actual normalized Ward wave gives the vertex consumer its three
factored physical forcings and its uniform Cartesian gauge jets. -/
theorem faceWard_matchedVertexGauge {q : QuotientPoint → QuotientPoint} {R : ℝ}
    (Q : FaceWardSignedReadChart q D.slab R) (hR : 0 ≤ R) (v : Label)
    (hh : ∀ i j, ContDiffOn ℝ ∞ (fun p => (faceWardVariation D v).1 p i j) (Prod.fst ⁻¹' D.slab))
    (hs : ∀ t ∈ D.slab, ((faceWardVariation D v).1 (t,0)).IsSymm)
    (l : ℕ) (j : Fin (2*l+1)) (hl : 2 ≤ l) {k : QuotientPoint → ℝ}
    (hk : ContDiffOn ℝ 2 k (Q.U ×ˢ Q.I)) (hkn : ∀ a ∈ Q.U ×ˢ Q.I, k a ≠ 0) :
    let w := movePoints D.g D.field (faceWardVariation D v)
      (faceWardObserverDisplacement D.g (faceWardVariation D v))
    let m := polarMode l j hl
    let Y := QG.Scalar.Barriers.modes
    ∃ ρ H M T : QuotientPoint → ℝ,
      ContDiffOn ℝ 3 ρ (Q.U ×ˢ Q.I) ∧
      (∀ a ∈ Q.U ×ˢ Q.I, (q a).2 = a.2 * ρ a) ∧
      ContDiffOn ℝ 2 H (Q.U ×ˢ Q.I) ∧ ContDiffOn ℝ 2 M (Q.U ×ˢ Q.I) ∧
      ContDiffOn ℝ 2 T (Q.U ×ˢ Q.I) ∧
      (∀ a ∈ Q.U ×ˢ Q.I, faceWardRadialRead q w.1 Y m a = a.2 * H a ∧
        a.2 * faceWardMixedRead q ρ w.1 Y m a = a.2^2 * M a ∧
        faceWardTraceRead q ρ w.1 Y m a = a.2 * T a) ∧
      ∃ C ≥ 0, ∀ r ∈ Ioc 0 R, ∀ n : Angle,
        FaceMoveDisplacementCoordinateBound (faceVertexFixedHarmonicCartesian l j k H M T)
          (0,r • n.val) (C*r^2) (C*r) C := by
  intro w m Y
  obtain ⟨ρ,hρ,hFactor,hRad,hMix,hTrace,hZero⟩ :=
    faceWard_matchedObserverReads Q hR v hh hs Y m (by change 0 < l; omega)
  obtain ⟨H,M,T,hH,hM,hT,hForcing,hJet⟩ :=
    faceVertexFixedHarmonicCartesian_of_zero_reads l j hR Q.openU Q.transverse Q.openI Q.convexI
      Q.radial hk hRad hMix hTrace hkn hZero
  exact ⟨ρ,H,M,T,hρ,hFactor,hH,hM,hT,hForcing,hJet⟩

/-- The original compact variation gives the rim consumer its exact
unweighted reads and a common zero germ at the geometrically matched rim. -/
theorem faceWard_matchedRimGauge {q : QuotientPoint → QuotientPoint} {R : ℝ}
    (Q : FaceWardSignedReadChart q D.slab R) (hR : 0 < R) (w : Source)
    (hh : ∀ i j, ContDiffOn ℝ 3 (fun p => w.1 p i j) (Prod.fst ⁻¹' D.slab))
    (hRim : q (0,R) = (0,b)) (hzero : ∀ n : Angle, ZeroPerturbationGerm w (0,b • n.val))
    (l : ℕ) (j : Fin (2*l+1)) (hl : 2 ≤ l) {k : QuotientPoint → ℝ}
    (hk : ContDiffOn ℝ 2 k (Q.U ×ˢ Q.I)) (hkn : ∀ a ∈ Q.U ×ˢ Q.I, k a ≠ 0) :
    ∃ ρ : QuotientPoint → ℝ, ContDiffOn ℝ 3 ρ (Q.U ×ˢ Q.I) ∧
      (∀ a ∈ Q.U ×ˢ Q.I, (q a).2 = a.2 * ρ a) ∧
      let m := polarMode l j hl
      let Y := QG.Scalar.Barriers.modes
      let X := faceRimFixedHarmonicCartesian l j R (Function.curry k)
        (Function.curry (faceWardRadialRead q w.1 Y m))
        (Function.curry (faceWardMixedRead q ρ w.1 Y m))
        (Function.curry (faceWardTraceRead q ρ w.1 Y m))
      (∀ n : Angle, X =ᶠ[𝓝 ((0 : ℝ),R • n.val)] 0) ∧
      ∃ C ≥ 0, ∀ r ∈ Ioo 0 R, r ≤ 1 → ∀ n : Angle,
        FaceMoveDisplacementCoordinateBound X (0,r • n.val) C (C/r) (C/r^2) := by
  have h0 := Q.radial (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl,hR.le⟩)
  obtain ⟨ρ,hρ,hFactor⟩ := faceWardChartRadius_factor Q.openU Q.openI Q.convexI h0 Q.smooth Q.axis
  let S : Set Four := Prod.fst ⁻¹' D.slab
  have hS : IsOpen S := D.regular.1.preimage continuous_fst
  let Y := QG.Scalar.Barriers.modes
  let m := polarMode l j hl
  obtain ⟨hRad,hMix,hTrace⟩ := faceWardReads_smooth (Q.openU.prod Q.openI) hS Q.smooth
    hρ hh (fun a ha _ => Q.dates a ha) Y m
  have hR' := Q.radial (show R ∈ Icc 0 R from ⟨hR.le,le_rfl⟩)
  have hQR : ContinuousAt q (0,R) := (Q.smooth.contDiffAt ((Q.openU.prod Q.openI).mem_nhds
    (show (0,R) ∈ Q.U ×ˢ Q.I from ⟨Q.transverse,hR'⟩))).continuousAt
  have hG := faceWardReads_zero_germ (ρ := ρ) Y m (faceWard_matchedRimZero hQR hRim hzero)
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp (Q.openU.mem_nhds Q.transverse)
  have hIcc : Icc (-(δ/2)) (δ/2) ⊆ Q.U := by
    intro u hu
    exact hδU (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  refine ⟨ρ,hρ,hFactor,fun n => ?_,?_⟩
  · exact faceRimFixedHarmonicCartesian_zero_germ l j hR hG n
  · exact faceRimFixedHarmonicCartesian_of_smooth_forcing l j hR Q.openU Q.openI
      Q.convexI.ordConnected hIcc Q.radial ⟨by linarith,by linarith⟩ hk
      (hRad.of_le (by norm_num)) (hMix.of_le (by norm_num)) (hTrace.of_le (by norm_num)) hkn

end QG.Scalar.Laboratory
