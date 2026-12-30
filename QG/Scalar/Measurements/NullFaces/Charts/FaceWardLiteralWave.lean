import QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
import QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential
import QG.Scalar.Fields.Peierls.WaitChartFamily
import QG.Scalar.Geometry.Dirichlet.Buffers
import QG.Scalar.Geometry.Dirichlet.StrongBounds

/-! Regularity of the two original localized Ward waves. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open QG.Canonical.BH.RegularFlow QG.Canonical.TangentBuffer
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private translated_family_coordinates from QG.Scalar.Fields.Peierls.WaitChartFamily
open private parameterRate_contDiffAt from QG.Scalar.Fields.Peierls.WaitAffineCanonicalPotential

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z}

private theorem wardEnergy_ray (z v : Label) (a : ℝ) :
    energyData c (z + a • v) = energyData c z + a • energyData c v := by
  rw [show energyData c (z + a • v) = energyData c z + energyData c (a • v) from by
    funext k
    simp only [energyData, amplitude_add_label, toEnergy, weightedAmp, Pi.add_apply, smul_add],
    energyData_smul]

private theorem wardFlow_near (v : Label) {t : ℝ} (ht : t ∈ D.slab) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (0,t) ∈ O ∧
      (∀ a ∈ O, inBall e.radius (e.flow (energyData c (z + a.1 • v)) a.2) ∧
        SmoothEnergy (e.flow (energyData c (z + a.1 • v)) a.2)) ∧
      ∀ m, ContDiffOn ℝ ∞ (fun a : ℝ × ℝ =>
        coordinates m (e.flow (energyData c (z + a.1 • v)) a.2)) O := by
  obtain ⟨d, hd, _, hsize, htime⟩ := diamond_regular_date ht
  have hstart : QG.Canonical.restart e [(z,0)] 0 = energyData c z := by
    simp [QG.Canonical.restart, QG.Canonical.follow]
  let y (a : ℝ) := energyData c (z + a • v)
  have hy : SmoothFamily y univ := by
    simpa only [y, wardEnergy_ray, add_comm] using
      smoothFamily_kick (smoothFamily_ray (QG.Canonical.CarrierLabels.smoothLabels c v))
        (QG.Canonical.CarrierLabels.smoothLabels c z)
  have hy₀ : xNorm 6 (y 0) ≤ d := by simpa [hstart, y] using hsize
  obtain ⟨N⟩ := familyBuffer e isOpen_univ (mem_univ (0 : ℝ)) hy hy₀ hd
  refine ⟨N.domain ×ˢ Ioo (-N.horizon) N.horizon, N.openDomain.prod isOpen_Ioo,
    ⟨N.centre, N.publicTime htime⟩, ?_, N.planes⟩
  intro a ha
  exact ((N.equation a.1 ha.1).2.2.1.2 a.2 (Ioo_subset_Icc_self ha.2)).imp_right And.left

private def wardChartRearrange (p : ℝ × Four) : (ℝ × ℝ) × Space3 := ((p.1,p.2.1),p.2.2)

private theorem wardChartRearrange_smooth : ContDiff ℝ ∞ wardChartRearrange :=
  (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)

private theorem wardChartRearrange_near {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    {p : Four} (hp : (0,p.1) ∈ O) : O ×ˢ (univ : Set Space3) ∈ 𝓝 (wardChartRearrange (0,p)) :=
  (hO.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩

/-- The scalar on the original parameter ray is smooth through every date
of the diamond slab. The flow buffer supplies an open neighbourhood. -/
theorem faceWardVariation_scalar_contDiffAt (v : Label) {p : Four} (hp : p.1 ∈ D.slab) :
    ContDiffAt ℝ ∞ (faceWardVariation D v).2 p := by
  obtain ⟨O,hO,hpO,hy,hcoords⟩ := wardFlow_near v hp
  let y (a : ℝ × ℝ) := e.flow (energyData c (z + a.1 • v)) a.2
  let Q (a : (ℝ × ℝ) × Space3) := coordinates 2 (DS.translate (-a.2) (y a.1))
  let ev := (BoundedContinuousFunction.evalCLM ℝ (0 : Space3)).comp strongReadingScalar
  have hQ : ContDiffOn ℝ ∞ Q (O ×ˢ univ) :=
    translated_family_coordinates (fun a ha => (hy a ha).2) hcoords 2
  have hS : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × Space3 => position (y a.1) sc a.2) (O ×ˢ univ) := by
    apply (ev.contDiff.comp_contDiffOn hQ).congr
    intro a ha
    change position (y a.1) sc a.2 = strongReadingScalar (Q a) 0
    dsimp only [Q]
    rw [strongReadingScalar_eq (smoothEnergy_translate (hy a.1 ha.1).2 (-a.2)),
      position_translate_neg, zero_add]
  have h := (hS.contDiffAt (wardChartRearrange_near hO hpO)).comp (0,p)
    wardChartRearrange_smooth.contDiffAt
  exact parameterRate_contDiffAt (by simpa only [Function.comp_def, wardChartRearrange, y, scalarPath] using h)

/-- The metric on the original parameter ray is smooth when its lift is
the analytic stationary graph and the central slice lies in its ball. -/
theorem faceWardVariation_metric_contDiffAt (B : StationaryEnergy c)
    (hLift : e.lift = B.lift) (v : Label) {p : Four} (hp : p.1 ∈ D.slab)
    (hCentral : inBall B.radius (e.flow (energyData c z) p.1)) (i j : Index) :
    ContDiffAt ℝ ∞ (fun q => (faceWardVariation D v).1 q i j) p := by
  obtain ⟨O,hO,hpO,hy,hcoords⟩ := wardFlow_near v hp
  let y (a : ℝ × ℝ) := e.flow (energyData c (z + a.1 • v)) a.2
  let normSq (a : ℝ × ℝ) := ∑ k : Component, ‖coordinates 2 (y a) k‖ ^ 2
  have hNorm (a : ℝ × ℝ) (ha : a ∈ O) : normSq a = xNorm 2 (y a) ^ 2 :=
    (xNorm_sq (hy a ha).1.1).symm
  have hCoord : ContinuousOn (fun a => coordinates 2 (y a)) O := (hcoords 2).continuousOn
  have hNormC : ContinuousOn normSq O := by
    apply continuousOn_finsetSum
    intro k _
    exact ((continuous_apply k).comp_continuousOn hCoord).norm.pow 2
  let P := O ∩ {a | normSq a < B.radius ^ 2}
  have hP : IsOpen P := hNormC.isOpen_inter_preimage hO isOpen_Iio
  have hCent : (0,p.1) ∈ P := by
    refine ⟨hpO,?_⟩
    change normSq (0,p.1) < B.radius ^ 2
    rw [hNorm _ hpO]
    apply (sq_lt_sq₀ (xNorm_nonneg _ _) B.positive.le).mpr
    simpa [y] using hCentral.2
  have hBall (a : ℝ × ℝ) (ha : a ∈ P) : inBall B.radius (y a) ∧ SmoothEnergy (y a) := by
    refine ⟨⟨(hy a ha.1).1.1,?_⟩,(hy a ha.1).2⟩
    have ha' : normSq a < B.radius ^ 2 := ha.2
    rw [hNorm _ ha.1] at ha'
    exact (sq_lt_sq₀ (xNorm_nonneg _ _) B.positive.le).mp ha'
  let M (a : ℝ × Four) := metricPath c e.lift (e.flow (energyData c (z + a.1 • v))) a.2
  let S := wardChartRearrange ⁻¹' (P ×ˢ (univ : Set Space3))
  have hS : IsOpen S := (hP.prod isOpen_univ).preimage wardChartRearrange_smooth.continuous
  have hpS : ((0 : ℝ),p) ∈ S := ⟨hCent,mem_univ _⟩
  have hM (k l : Index) : ContDiffOn ℝ ∞ (fun a => M a k l) S := by
    simpa only [Function.comp_def, wardChartRearrange, y, M, metricPath, hLift] using
      ((stationarySlice_family_contDiffOn B hBall
        (fun m => (hcoords m).mono inter_subset_left)).1 k l).comp
        wardChartRearrange_smooth.contDiffOn (mapsTo_preimage _ _)
  have hEntry := parameterRate_contDiffAt ((hM i j).contDiffAt (hS.mem_nhds hpS))
  apply hEntry.congr_of_eventuallyEq
  have hDate : ∀ᶠ q : Four in 𝓝 p, ((0 : ℝ),q) ∈ S :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hS.mem_nhds hpS)
  filter_upwards [hDate] with q hq
  have hD : HasDerivAt (fun a : ℝ => M (a,q))
      (Matrix.of fun k l => deriv (fun a : ℝ => M (a,q) k l) 0) 0 := by
    apply tensor_hasDerivAt_of_entries
    intro k l
    exact (((hM k l).contDiffAt (hS.mem_nhds hq)).comp 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasDerivAt
  exact congrArg (fun T : Tensor => T i j) hD.deriv

/-- The original differentiated metric is symmetric on the whole slab.
Only the smooth energy of nearby solved slices is needed for symmetry. -/
theorem faceWardVariation_metric_symm (v : Label) {p : Four} (hp : p.1 ∈ D.slab) :
    ((faceWardVariation D v).1 p).IsSymm := by
  obtain ⟨O,hO,hpO,hy,_⟩ := wardFlow_near v hp
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, (a,p.1) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hpO)
  let M (a : ℝ) := metricPath c e.lift (e.flow (energyData c (z + a • v))) p
  let L : Tensor →L[ℝ] Tensor :=
    (Matrix.transposeLinearEquiv Index Index ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hSym : L ∘ M =ᶠ[𝓝 0] M := by
    filter_upwards [hNear] with a ha
    let y := e.flow (energyData c (z + a • v)) p.1
    let A := e.lift y
    have hSpatial : (spatialMetric c y A p.2).IsSymm := by
      apply Matrix.IsSymm.ext
      intro k l
      simp only [spatialMetric, Matrix.of_apply]
      rw [(QG.Canonical.Energy.tensor_fields_symm (hy (a,p.1) ha).2 k l).1,
        show kr k l = kr l k by simp [kr, eq_comm]]
    exact (ADM.assemble_symm _ _ _ hSpatial).eq
  change (deriv M 0).IsSymm
  by_cases hM : DifferentiableAt ℝ M 0
  · exact ((L.hasFDerivAt.comp_hasDerivAt 0 hM.hasDerivAt).deriv.symm.trans hSym.deriv_eq)
  · rw [deriv_zero_of_not_differentiableAt hM]
    exact Matrix.isSymm_zero

/-- Smoothness and symmetry of the actual signed compact wave follow from
the original two Green witnesses in the diamond slab. -/
theorem faceWard_greenDifference_regular {J R A : Source}
    (hR : Green c D.g D.field D.slab J R true)
    (hA : Green c D.g D.field D.slab J A false) :
    (∀ i j, ContDiffOn ℝ ∞ (fun p => (A - R).1 p i j) (Prod.fst ⁻¹' D.slab)) ∧
    ContDiffOn ℝ ∞ (A - R).2 (Prod.fst ⁻¹' D.slab) ∧
    ∀ p : Four, p.1 ∈ D.slab → ((A - R).1 p).IsSymm := by
  have hAM : ContDiffOn ℝ ∞ A.1 (Prod.fst ⁻¹' D.slab) :=
    contDiffOn_infty.mpr fun n => (hA.1 n).1
  have hRM : ContDiffOn ℝ ∞ R.1 (Prod.fst ⁻¹' D.slab) :=
    contDiffOn_infty.mpr fun n => (hR.1 n).1
  refine ⟨fun i j => ?_, ?_, fun p hp => ?_⟩
  · intro p hp
    have hOpen : IsOpen (Prod.fst ⁻¹' D.slab : Set Four) := D.regular.1.preimage continuous_fst
    exact (ADM.contDiffAt_metric_iff.mp
      ((hAM.sub hRM).contDiffAt (hOpen.mem_nhds hp)) i j).contDiffWithinAt
  · apply contDiffOn_infty.mpr
    intro n
    exact (hA.1 n).2.sub (hR.1 n).2
  · exact (hA.2 p hp).1.sub (hR.2 p hp).1


/-- On one signed chart the observer-normalized probe and the signed compact
wave use the same factored radius and the same angular read maps. -/
def FaceWardLiteralReads {q : QuotientPoint → QuotientPoint} {r : ℝ}
    (Q : FaceWardSignedReadChart q D.slab r) (v : Label) (w : Source)
    (H : Harmonics) (m : ModeIndex) : Prop :=
  let u := movePoints D.g D.field (faceWardVariation D v)
    (faceWardObserverDisplacement D.g (faceWardVariation D v))
  let S := Q.U ×ˢ Q.I
  ∃ ρ : QuotientPoint → ℝ,
    ContDiffOn ℝ 3 ρ S ∧ (∀ a ∈ S, (q a).2 = a.2 * ρ a) ∧
    (∀ h ∈ ({u.1,w.1} : Set Metric4),
      ContDiffOn ℝ 3 (faceWardRadialRead q h H m) S ∧
      ContDiffOn ℝ 3 (faceWardMixedRead q ρ h H m) S ∧
      ContDiffOn ℝ 3 (faceWardTraceRead q ρ h H m) S) ∧
    ∀ a ∈ Q.U, faceWardRadialRead q u.1 H m (a,0) = 0 ∧
      faceWardMixedRead q ρ u.1 H m (a,0) = 0 ∧ faceWardTraceRead q ρ u.1 H m (a,0) = 0

/-- A stationary graph containing the public evolution ball contains every
central slice used in the literal projected reads. -/
theorem faceWard_stationaryBall_of_radius (B : StationaryEnergy c) (hRadius : e.radius ≤ B.radius)
    {t : ℝ} (ht : t ∈ D.slab) : inBall B.radius (e.flow (energyData c z) t) := by
  obtain ⟨O,_,hO,hy,_⟩ := wardFlow_near 0 ht
  have hIn := (hy (0,t) hO).1
  simpa using (show inBall B.radius (e.flow (energyData c (z + (0 : ℝ) • (0 : Label))) t) from
    ⟨hIn.1,hIn.2.trans_le hRadius⟩)

/-- The literal label variation and the original advanced-minus-retarded
variation satisfy the projected-read regularity on a signed chart. -/
theorem faceWard_literalReads {q : QuotientPoint → QuotientPoint} {r : ℝ}
    (Q : FaceWardSignedReadChart q D.slab r) (hr : 0 ≤ r)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift)
    (hCentral : ∀ t ∈ D.slab, inBall B.radius (e.flow (energyData c z) t))
    (v : Label) {J R A : Source}
    (hR : Green c D.g D.field D.slab J R true) (hA : Green c D.g D.field D.slab J A false)
    (H : Harmonics) (m : ModeIndex) (hm : 0 < m.degree) :
    FaceWardLiteralReads Q v (A - R) H m := by
  have hMetric (i j : Index) : ContDiffOn ℝ ∞ (fun p => (faceWardVariation D v).1 p i j)
      (Prod.fst ⁻¹' D.slab) := by
    intro p hp
    exact (faceWardVariation_metric_contDiffAt B hLift v hp (hCentral p.1 hp) i j).contDiffWithinAt
  obtain ⟨ρ,hρ,hFactor,hRad,hMix,hTrace,hZero⟩ := faceWard_matchedObserverReads Q hr v hMetric
    (fun t ht => faceWardVariation_metric_symm v (p := (t,0)) ht) H m hm
  have hGreen := faceWardReads_smooth (Q.openU.prod Q.openI) (D.regular.1.preimage continuous_fst)
    Q.smooth hρ (fun i j => ((faceWard_greenDifference_regular hR hA).1 i j).of_le (by simp))
    (fun a ha _ => Q.dates a ha) H m
  refine ⟨ρ,hρ,hFactor,?_,hZero⟩
  intro h hh
  rcases (mem_insert_iff.mp hh) with rfl | hh
  · exact ⟨hRad,hMix,hTrace⟩
  · rw [mem_singleton_iff.mp hh]
    exact hGreen

/-- Both existing matched ADM charts carry the projected reads of the
literal probes and the original Green representatives returned by the
inverse. The upper and lower charts retain their matched radial and
normalized transverse tangent identities. -/
theorem faceWard_literalReads_on_trace {H : Harmonics} {positive : Bool} {C : ℝ}
    (V : Inverse H D positive C) {χ : Test} (hχ : Completion χ) {p : Param} (hz : Seed c χ p z)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift)
    (hCentral : ∀ t ∈ D.slab, inBall B.radius (e.flow (energyData c z) t))
    (J : Source) (hJ : completeIn D J) :
    ∃ (R A : Source) (F : FacePastArealADMChart D)
      (Qupper : FaceWardSignedReadChart D.q D.slab D.rim)
      (Qlower : FaceWardSignedReadChart F.q D.slab F.rim),
      Green c D.g D.field D.slab J R true ∧ Green c D.g D.field D.slab J A false ∧
      NullData D H positive (A - R) (V.read J) ∧
      (∀ r ∈ Icc 0 D.rim, F.q (0,r) = (-(D.q (0,r)).1,(D.q (0,r)).2)) ∧
      (∀ r ∈ Ioc 0 D.rim, ∀ n : Space3, ‖n‖ = 1 →
        let U := polarFrame D.q (0,r) n ((D.k (0,r))⁻¹, -(D.V (0,r)/r) / (2 * D.k (0,r))) 0
        polarFrame F.q (0,r) n (0,1) 0 = reflectADML (polarFrame D.q (0,r) n (0,1) 0) ∧
        HasDerivAt (fun s : ℝ => faceArealCartesianADM F.q
          (faceCanonicalPastNormalChart (F.toCanonical (fun _ hr => F.angularEinstein hr)) (s,r • n)))
          (reflectADML U) 0) ∧
      ∀ v : Label, ∀ m : ModeIndex, 0 < m.degree →
        FaceWardLiteralReads Qupper v (A - R) H m ∧
        FaceWardLiteralReads Qlower v (A - R) H m := by
  obtain ⟨R,A,hR,hA,hData,_⟩ := (V.trace J hJ).2.1
  obtain ⟨Qupper⟩ := faceWard_futureReadChart D
  obtain ⟨F,_,⟨Qlower⟩,hMatch,hJets⟩ := faceWard_pastMatchedReadChart D hχ hz
  exact ⟨R,A,F,Qupper,Qlower,hR,hA,hData,hMatch,hJets,fun v m hm =>
    ⟨faceWard_literalReads Qupper D.regular.2.2.2.2.2.1.le B hLift hCentral v hR hA H m hm,
      faceWard_literalReads Qlower F.rim_pos.le B hLift hCentral v hR hA H m hm⟩⟩

end QG.Scalar.Laboratory
