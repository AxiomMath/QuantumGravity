import QG.Scalar.Measurements.Stations.Optics.PrescribedBall
import QG.Scalar.Measurements.Stations.Optics.SeedBracket
import QG.Scalar.Measurements.Stations.Optics.SpeedDeficit
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredStrictChronology

/-! One registered family for the positive face, the vacuum and the early
rank tests. The raw charts are kept for the polar reconstruction. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingNewtonMargin
open QG.Scalar.Laboratory.PilotGrazingSelectedRimJet QG.Scalar.Laboratory.PilotGrazingChronologicalRank
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private strict_of_polar_bounds from QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredStrictChronology

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {b τ a : ℝ}

/-- The witness before the inverse is constructed. The literal seed on the
open set V permits differentiation at the boundary of the closed prior. -/
structure SeedBox (e : Canonical.Background x) (hχ : Completion χ) (b τ : ℝ)
    (center : Param) where
  r : ℝ
  positive : 0 < r ∧ r < center.1 ∧ r < center.2
  z : Param → Label
  D : ∀ θ, Canonical.Null.Diamond e b (z θ)
  V : Set Param
  opened : IsOpen V
  reference : (0,center.2) ∈ V
  covers : closedBall center r ⊆ V
  label : ∀ θ ∈ V, z θ = seedLabel c χ θ
  tube : IncomingTube
  tracks : ∀ θ ∈ V, tube.Tracks hχ τ θ (D θ)
  spans : tube.Spans b V
  deficit : ∃ d > (0 : ℝ), ∀ θ ∈ closedBall center r,
    ∀ t ∈ Icc 0 (2*b), ∀ s ∈ Icc 0 b, incomingSpeed e (z θ) (t,s) ≤ 1 - d * θ.1
  slab : ∀ θ, (D θ).slab = Ioo (-τ) τ
  B₀ : ℝ
  affine : 0 < B₀ ∧ ∀ θ ∈ V, B₀ ≤ (D θ).B
  C : ℝ
  strict : 4 ≤ C ∧ ∀ θ ∈ closedBall center r, Canonical.Null.Strict (D θ) C true
  rank : ∀ θ ∈ closedBall center r,
    let f := fun y => ScalarModel.Stations.faceSlopes (D y).g b
    DifferentiableAt ℝ f θ ∧ (fderiv ℝ f θ).ker = ⊥
  past : ∀ θ ∈ closedBall center r,
    ∃ P : FaceCanonicalPastArealChart (D θ), P.rim = (D θ).rim
  A : ∀ θ, PilotRadialADM (D θ)
  spherical : ∀ θ, ∃ S : FacePastSphericalFields (D θ), A θ = facePast_sphericalADM S
  F : ∀ θ, PilotBondiFace (A θ)
  T : ℝ
  cap : 0 < T ∧ ∀ θ, (F θ).time = T
  radius : ContDiffOn ℝ ∞ (fun y : Param × ℝ => (F y.1).radius y.2)
    ((V ∩ {θ | 0 < θ.1}) ×ˢ ball 0 T)
  speeds : ∃ O : Set (Param × Param), IsOpen O ∧
    ContDiffOn ℝ 2 (fun q => (A q.1).lightSpeed q.2 + (A q.1).shift q.2) O ∧
    ∀ θ ∈ closedBall center r, (θ,(0,b)) ∈ O
  chronology :
    let v := fun (θ : Param) t s => (A θ).lightSpeed (t,s)
    let u := fun (θ : Param) t s => (A θ).shift (t,s)
    let d := incomingSensitivity v u (fun θ => (F θ).radius)
    let d' := incomingSensitivityTime (fun θ q => v θ q.1 q.2 + u θ q.1 q.2)
      (fun θ => (F θ).radius)
    let γ := 40 * (center.1-r) * (completionMoment χ 3 * b / 6)
    ∃ t₀ > 0, t₀ ≤ T ∧ 0 < γ ∧ ∀ θ ∈ closedBall center r,
      (∀ t ∈ Icc 0 t₀, HasDerivAt (d θ) (d' θ t) t) ∧
      ContinuousOn (d' θ) (Icc 0 t₀) ∧
      (∀ s ∈ Icc 0 t₀, ∀ t ∈ Icc 0 t₀, γ ≤ rowDet (d θ s) (d' θ t)) ∧
      ∀ s ∈ Icc 0 t₀, ∀ t ∈ Icc s t₀, γ * (t-s) ≤ rowDet (d θ s) (d θ t)
  certified : ∀ θ ∈ V, FacePolarCertified (D θ)

/-- The registered realization behind each member of the signed family. -/
theorem SeedBox.raw {hχ : Completion χ} {center : Param} (B : SeedBox e hχ b τ center)
    (θ : Param) (hθ : θ ∈ B.V) :
    ∃ (R : SeedDiamondRawInputs e (B.z θ) τ b) (hs : Seed c χ θ (B.z θ)),
      R.realize hχ hs = B.D θ := by
  obtain ⟨R,hs,hD,_⟩ := (B.tracks θ hθ).chart
  exact ⟨R,hs,hD⟩

private theorem uniform_strict {center : Param} {r d : ℝ}
    (hr : r < center.1) (hd : 0 < d) {z : Param → Label}
    (D : ∀ θ, Canonical.Null.Diamond e b (z θ))
    (hLower : ∀ θ ∈ closedBall center r, center.1 - r ≤ θ.1)
    (hPolar : ∀ θ ∈ closedBall center r, let η := (rimStrengthToAmplitude c θ).1
      FacePolarCertified (D θ) ∧
        (0 < θ.1 → FaceLowPolarBound (D θ) (min (|η| * d) (η^2 * d)))) :
    ∃ C ≥ (4 : ℝ), ∀ θ ∈ closedBall center r, Canonical.Null.Strict (D θ) C true := by
  have hG := mul_pos Real.pi_pos c.gravity
  let η₀ := Real.sqrt ((center.1 - r) / (Real.pi*c.G))
  have hη₀ : 0 < η₀ := Real.sqrt_pos.2 (div_pos (sub_pos.mpr hr) hG)
  let m := min (η₀ * d) (η₀^2 * d)
  have hm : 0 < m := lt_min (mul_pos hη₀ hd) (mul_pos (sq_pos_of_pos hη₀) hd)
  refine ⟨max 4 m⁻¹, le_max_left .., ?_⟩
  intro θ hθ
  have hθ₁ := hLower θ hθ
  let η := (rimStrengthToAmplitude c θ).1
  have hη : η₀ ≤ η := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hθ₁ hG.le)
  have hM : m ≤ min (|η| * d) (η^2 * d) := by
    rw [abs_of_pos (hη₀.trans_le hη)]
    exact le_min ((min_le_left ..).trans (mul_le_mul_of_nonneg_right hη hd.le))
      ((min_le_right ..).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hη₀.le hη 2) hd.le))
  obtain ⟨high,low⟩ := hPolar θ hθ
  apply strict_of_polar_bounds hm high
  intro s hs
  obtain ⟨hR,hU,hW⟩ := low ((sub_pos.mpr hr).trans_le hθ₁) s hs
  exact ⟨hM.trans hR, hM.trans hU, (mul_le_mul_of_nonneg_right hM (pow_nonneg hs.1 _)).trans hW⟩

/-- At each prescribed centre select the strictness constant and time
interval together. The radius is arbitrarily small at this centre. -/
theorem prescribed_seed_boxes (hχ : Completion χ)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hτ : 0 < τ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r := by
  let s := (completionMoment χ 3 / 2) / completionMoment χ 5
  have hs : 0 < s := div_pos (half_pos (completionMoment_pos hχ 3)) (completionMoment_pos hχ 5)
  have hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2 :=
    (div_mul_cancel₀ _ (completionMoment_pos hχ 5).ne').le
  filter_upwards [Ioo_mem_nhdsGT hs,incomingSpeed_deficit hχ G hFlow hLift] with a ha hDef
  obtain ⟨d₀,hd₀,hNear⟩ := hDef
  obtain ⟨d,hd,hRaw⟩ := seedRegistered_rawPolarLow e G hFlow hLift hχ ha.1 hτ
  obtain ⟨tube,hε,hTube⟩ := IncomingTube.retain hRaw
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε),
    seedRegistered_eventually_jointFaces_of_raw e hχ a _ hTube,
    rimSpherical_registered_eventually_commonRank (e := e) hχ ha.1 ha.2 hSmall
      G hFlow hLift hSize,hNear] with b hb hFaces hRank hSpeed
  obtain ⟨T,hT,B₀,hB₀,V,hV,hRef,z,D,A,F,hCap,hSlab,hAffine,hLabel,hPolar,
    hSphere,hRadius,hSmoothRadius⟩ := hFaces
  obtain ⟨V',hV',hRef',hb',hWide,d',hd',hBrackets⟩ := IncomingTube.spans_near_zero
    hb.1 (by linarith [hb.2] : 2*b < tube.ε)
    ((hLabel _ hRef).trans (seedLabel_zero_strength χ a)) (hPolar _ hRef).2
  have hVevent : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,a) : Param), p ∈ V ∩ V' :=
    nhdsWithin_le_nhds ((hV.inter hV').mem_nhds ⟨hRef,hRef'⟩)
  have hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,a) : Param), Seed c χ p (z p) := by
    filter_upwards [hVevent] with p hp
    rw [hLabel p hp.1]
    exact seedLabel_spec c χ p
  obtain ⟨O,hO,hSmooth,hRows⟩ := hRank z D A hSeed (Eventually.of_forall hSphere)
  filter_upwards [eventually_prescribed_closedBall c ha.1 (hVevent.and hRows),
    eventually_prescribed_closedBall c ha.1 hSpeed] with η hη hη'
  let center : Param := (Real.pi*c.G*η^2,a)
  obtain ⟨R,hR,hR₁,hR₂,hBall⟩ := hη
  obtain ⟨R',hR',_,_,hSpeed'⟩ := hη'
  filter_upwards [Ioo_mem_nhdsGT hR,Ioo_mem_nhdsGT hR'] with r hr hr'
  have hr₁ : r < center.1 := hr.2.trans hR₁
  have hBox (θ : Param) (hθ : θ ∈ closedBall center r) := hBall θ (closedBall_subset_closedBall hr.2.le hθ)
  have hLower (θ : Param) (hθ : θ ∈ closedBall center r) : center.1 - r ≤ θ.1 := by
    have h := mem_closedBall.mp hθ
    rw [Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le] at h
    linarith only [h.1.1]
  obtain ⟨C,hC,hStrict⟩ := uniform_strict hr₁ hd D hLower
    (fun θ hθ => (hPolar θ (hBox θ hθ).1.1).1)
  refine ⟨⟨r,⟨hr.1,hr₁,hr.2.trans hR₂⟩,z,D,V ∩ V',hV.inter hV',⟨hRef,hRef'⟩,
    fun θ hθ => (hBox θ hθ).1,fun θ hθ => hLabel θ hθ.1,tube,
    fun θ hθ => (hPolar θ hθ.1).2,⟨hb',hWide,d',hd',fun θ hθ => hBrackets θ hθ.2⟩,
    ⟨d₀,hd₀,?_⟩,hSlab,B₀,
    ⟨hB₀,fun θ hθ => hAffine θ hθ.1⟩,C,⟨hC,hStrict⟩,?_,?_,A,hSphere,F,T,⟨hT,hCap⟩,
    hSmoothRadius.mono (fun _ hp => ⟨⟨hp.1.1.1,hp.1.2⟩,hp.2⟩),
    ⟨O,hO,hSmooth,fun θ hθ => (hBox θ hθ).2.1⟩,?_,
    fun θ hθ => (hPolar θ hθ.1).1.1⟩,rfl⟩
  · intro θ hθ
    rw [hLabel θ (hBox θ hθ).1.1]
    exact hSpeed' θ (closedBall_subset_closedBall hr'.2.le hθ)
  · intro θ hθ
    obtain ⟨_,_,_,hStat,hKer,_⟩ := hBox θ hθ
    exact ⟨hStat,hKer⟩
  · intro θ hθ
    obtain ⟨S,_⟩ := hSphere θ
    exact facePast_canonicalArealChart_of_sphericalSeed S (hBox θ hθ).2.2.1
  · have hg : 0 < completionMoment χ 3 * b / 6 :=
      div_pos (mul_pos (completionMoment_pos hχ 3) hb.1) (by norm_num)
    exact selectedBondiSensitivity_chronological_on_compact (isCompact_closedBall _ _)
      (sub_pos.mpr hr₁) hLower A F hO hT hg hSmooth
      (fun θ _ => (hCap θ).ge) (hRadius.mono (fun p hp => ⟨(hBox p.1 hp.1).1.1,hp.2⟩))
      (fun θ hθ => (hBox θ hθ).2.1) (fun θ hθ => (hBox θ hθ).2.2.2.2.2.2)

end QG.Scalar.Measurements.Stations
