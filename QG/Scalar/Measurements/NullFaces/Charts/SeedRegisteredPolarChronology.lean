import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredPolarFaces
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimChronological

/-! Chronological pilot rank and stationary face rank on the same registered diamonds. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient (seedLabel seedLabel_spec)
open NativePilotAdmission PilotGrazingNewtonMargin PilotGrazingSelectedRimJet
open PilotGrazingChronologicalRank

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- For every sufficiently small positive mark, select one closed positive
parameter ball on the actual signed seed flow. The stationary face and
the chronological incoming rows have full rank there. The interval and
its determinant margin are uniform on that ball, before the choice of
station banks. -/
theorem seedRegistered_eventually_certifiedChronological_of_raw {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShape : 0 < shape) (hRange : shape < s)
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) {τ : ℝ}
    (P : ∀ (_θ : Param) {b : ℝ} {z : Label}, QG.Canonical.Null.Diamond e b z → Prop)
    (hRaw : SeedRegisteredRawFamily e hχ shape τ P) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∃ center : Param, ∃ r : ℝ, 0 < r ∧ r < center.1 ∧ r < center.2 ∧
        ∃ T > 0, ∃ B₀ > (0 : ℝ), ∃ (z : Param → Label) (D : ∀ θ, QG.Canonical.Null.Diamond e b (z θ))
          (A : ∀ θ, PilotRadialADM (D θ)) (F : ∀ θ, PilotBondiFace (A θ)),
          let K := closedBall center r
          (∀ θ, (F θ).time = T ∧ (D θ).slab = Ioo (-τ) τ) ∧
          (∀ θ ∈ K, B₀ ≤ (D θ).B) ∧
          (∀ θ ∈ K, Seed c χ θ (z θ) ∧
            let f := fun y => ScalarModel.Stations.faceSlopes (D y).g b
            DifferentiableAt ℝ f θ ∧ (fderiv ℝ f θ).ker = ⊥) ∧
          (∀ θ ∈ K, P θ (D θ)) ∧
          (∀ θ ∈ K, ∃ P : FaceCanonicalPastArealChart (D θ), P.rim = (D θ).rim) ∧
          ContDiffOn ℝ ∞ (fun y : Param × ℝ => (F y.1).radius y.2) (K ×ˢ ball 0 T) ∧
          let v := fun (θ : Param) t r => (A θ).lightSpeed (t,r)
          let V := fun (θ : Param) t r => (A θ).shift (t,r)
          let d := incomingSensitivity v V (fun θ => (F θ).radius)
          let d' := incomingSensitivityTime (fun θ q => v θ q.1 q.2 + V θ q.1 q.2)
            (fun θ => (F θ).radius)
          let γ := 40 * (center.1 - r) * (completionMoment χ 3 * b / 6)
          ∃ t₀ > 0, t₀ ≤ T ∧ 0 < γ ∧ ∀ θ ∈ K,
            (∀ t ∈ Icc 0 t₀, HasDerivAt (d θ) (d' θ t) t) ∧
            ContinuousOn (d' θ) (Icc 0 t₀) ∧
            (∀ s ∈ Icc 0 t₀, ∀ t ∈ Icc 0 t₀, γ ≤ rowDet (d θ s) (d' θ t)) ∧
            ∀ s ∈ Icc 0 t₀, ∀ t ∈ Icc s t₀, γ * (t-s) ≤ rowDet (d θ s) (d θ t) := by
  filter_upwards [self_mem_nhdsWithin,seedRegistered_eventually_jointFaces_of_raw e hχ shape P hRaw,
    rimSpherical_registered_eventually_commonRank (e := e) hχ hShape hRange hSmall
      G hFlow hLift hSize] with b hb hFaces hRank
  obtain ⟨T,hT,B₀,hB₀,V,hV,hRef,z,D,A,F,hCap,hSlab,hAffine,hLabel,hPolar,hSphere,hRadius,hRadiusSmooth⟩ := hFaces
  have hVevent : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param), p ∈ V :=
    nhdsWithin_le_nhds (hV.mem_nhds hRef)
  have hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param), Seed c χ p (z p) := by
    filter_upwards [hVevent] with p hp
    rw [hLabel p hp]
    exact seedLabel_spec c χ p
  obtain ⟨O,hO,hSmooth,hRows⟩ := hRank z D A hSeed (Eventually.of_forall hSphere)
  obtain ⟨center,r,hr,hr₁,hr₂,hBox⟩ :=
    exists_positive_closedBall_of_eventually hShape (hVevent.and hRows)
  have hLower (θ : Param) (hθ : θ ∈ closedBall center r) : center.1 - r ≤ θ.1 := by
    have h := Metric.mem_closedBall.mp hθ
    rw [Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le] at h
    linarith only [h.1.1]
  have hg : 0 < completionMoment χ 3 * b / 6 :=
    div_pos (mul_pos (completionMoment_pos hχ 3) (show 0 < b from hb)) (by norm_num)
  refine ⟨center,r,hr,hr₁,hr₂,T,hT,B₀,hB₀,z,D,A,F,fun θ => ⟨hCap θ,hSlab θ⟩,
    (fun θ hθ => hAffine θ (hBox θ hθ).1),?_,
    (fun θ hθ => hPolar θ (hBox θ hθ).1),?_,?_,?_⟩
  · intro θ hθ
    obtain ⟨_,_,hSeedθ,hStat,hKer,_,_⟩ := hBox θ hθ
    exact ⟨hSeedθ,hStat,hKer⟩
  · intro θ hθ
    obtain ⟨S,_⟩ := hSphere θ
    exact facePast_canonicalArealChart_of_sphericalSeed S (hBox θ hθ).2.2.1
  · exact hRadiusSmooth.mono (fun a ha =>
      ⟨⟨(hBox a.1 ha.1).1,(sub_pos.mpr hr₁).trans_le (hLower a.1 ha.1)⟩,ha.2⟩)
  · exact selectedBondiSensitivity_chronological_on_compact (isCompact_closedBall _ _)
      (sub_pos.mpr hr₁) hLower A F hO hT hg hSmooth
      (fun θ _ => (hCap θ).ge) (hRadius.mono (fun a ha => ⟨(hBox a.1 ha.1).1,ha.2⟩))
      (fun θ hθ => (hBox θ hθ).2.1) (fun θ hθ => (hBox θ hθ).2.2.2.2.2.2)

theorem seedRegistered_eventually_polarChronological {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShape : 0 < shape) (hRange : shape < s)
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∃ center : Param, ∃ r : ℝ, 0 < r ∧ r < center.1 ∧ r < center.2 ∧
        ∃ T > 0, ∃ B₀ > (0 : ℝ), ∃ (z : Param → Label) (D : ∀ θ, QG.Canonical.Null.Diamond e b (z θ))
          (A : ∀ θ, PilotRadialADM (D θ)) (F : ∀ θ, PilotBondiFace (A θ)),
          let K := closedBall center r
          (∀ θ, (F θ).time = T ∧ (D θ).slab = Ioo (-τ) τ) ∧
          (∀ θ ∈ K, B₀ ≤ (D θ).B) ∧
          (∀ θ ∈ K, Seed c χ θ (z θ) ∧
            let f := fun y => ScalarModel.Stations.faceSlopes (D y).g b
            DifferentiableAt ℝ f θ ∧ (fderiv ℝ f θ).ker = ⊥) ∧
          (∀ θ ∈ K, FacePolarCertified (D θ)) ∧
          (∀ θ ∈ K, ∃ P : FaceCanonicalPastArealChart (D θ), P.rim = (D θ).rim) ∧
          ContDiffOn ℝ ∞ (fun y : Param × ℝ => (F y.1).radius y.2) (K ×ˢ ball 0 T) ∧
          let v := fun (θ : Param) t r => (A θ).lightSpeed (t,r)
          let V := fun (θ : Param) t r => (A θ).shift (t,r)
          let d := incomingSensitivity v V (fun θ => (F θ).radius)
          let d' := incomingSensitivityTime (fun θ q => v θ q.1 q.2 + V θ q.1 q.2)
            (fun θ => (F θ).radius)
          let γ := 40 * (center.1 - r) * (completionMoment χ 3 * b / 6)
          ∃ t₀ > 0, t₀ ≤ T ∧ 0 < γ ∧ ∀ θ ∈ K,
            (∀ t ∈ Icc 0 t₀, HasDerivAt (d θ) (d' θ t) t) ∧
            ContinuousOn (d' θ) (Icc 0 t₀) ∧
            (∀ s ∈ Icc 0 t₀, ∀ t ∈ Icc 0 t₀, γ ≤ rowDet (d θ s) (d' θ t)) ∧
            ∀ s ∈ Icc 0 t₀, ∀ t ∈ Icc s t₀, γ * (t-s) ≤ rowDet (d θ s) (d θ t) := by
  exact seedRegistered_eventually_certifiedChronological_of_raw hχ hShape hRange hSmall G hFlow hLift
    hSize (fun _ {_} {_} D => FacePolarCertified D) (seedRegistered_jointRawPolarInputs e G hFlow hLift hχ shape hτ)

end QG.Scalar.Laboratory
