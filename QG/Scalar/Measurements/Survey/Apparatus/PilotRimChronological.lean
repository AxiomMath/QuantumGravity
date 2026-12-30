import QG.Scalar.Measurements.Survey.Apparatus.PilotRimCommonRank

/-! Chronological rank on a common signed collar of the original face. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open NativePilotAdmission PilotGrazingSelectedRimJet PilotGrazingChronologicalRank

/-- A continuous family of literal Bondi face graphs with one time cap
and the registered rim margin has a common interval of quantitative
chronological rank. Compactness keeps the full prior in the joint speed
domain. The resulting lower bound is proportional to the time gap. -/
theorem selectedBondiSensitivity_chronological_on_compact
    {κ : Constants} {x : Realized κ} {e : QG.Canonical.Background x}
    {b : ℝ} {z : Param → Label} {diamonds : ∀ θ, QG.Canonical.Null.Diamond e b (z θ)}
    {K : Set Param} (hK : IsCompact K) {m : ℝ} (hm : 0 < m)
    (hLower : ∀ θ ∈ K, m ≤ θ.1) (A : ∀ θ, PilotRadialADM (diamonds θ))
    (F : ∀ θ, PilotBondiFace (A θ))
    {O : Set (Param × Param)} (hO : IsOpen O) {T g : ℝ} (hT : 0 < T) (hg : 0 < g)
    (hSmooth : ContDiffOn ℝ 2
      (fun q : Param × Param => (A q.1).lightSpeed q.2 + (A q.1).shift q.2) O)
    (hCap : ∀ θ ∈ K, T ≤ (F θ).time)
    (hRadius : ContinuousOn (fun y : Param × ℝ => (F y.1).radius y.2)
      (K ×ˢ ball (0 : ℝ) T))
    (hRim : ∀ θ ∈ K, (θ,(0,b)) ∈ O)
    (hRank : ∀ θ ∈ K,
      let S := fun (p q : Param) => (A p).lightSpeed q + (A p).shift q
      let q := (θ,(0,b))
      80 * θ.1 * g ≤ rowDet (fixedSensitivity S q)
        (fixedSensitivityTime S q - S θ q.2 • fixedSensitivityRadius S q)) :
    let v := fun (θ : Param) t r => (A θ).lightSpeed (t,r)
    let V := fun (θ : Param) t r => (A θ).shift (t,r)
    let R := fun θ => (F θ).radius
    let D := incomingSensitivity v V R
    let D' := incomingSensitivityTime (fun θ q => v θ q.1 q.2 + V θ q.1 q.2) R
    let γ := 40 * m * g
    ∃ τ > 0, τ ≤ T ∧ 0 < γ ∧ ∀ θ ∈ K,
      (∀ t ∈ Icc 0 τ, HasDerivAt (D θ) (D' θ t) t) ∧ ContinuousOn (D' θ) (Icc 0 τ) ∧
      (∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, γ ≤ rowDet (D θ s) (D' θ t)) ∧
      ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc s τ, γ * (t-s) ≤ rowDet (D θ s) (D θ t) := by
  intro v V R D D' γ
  let path (y : Param × ℝ) : Param × Param := (y.1,(y.2,R y.1 y.2))
  have hγ : 0 < γ := mul_pos (mul_pos (by norm_num) hm) hg
  have hPath : ContinuousOn path (K ×ˢ ball (0 : ℝ) T) :=
    continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk hRadius)
  have hTube : path ⁻¹' O ∈ 𝓝ˢ[K ×ˢ ball (0 : ℝ) T] (K ×ˢ ({0} : Set ℝ)) := by
    apply nhdsSetWithin_mono_left (s' := (K ×ˢ ball (0 : ℝ) T) ∩ path ⁻¹' O) _
      (hPath.preimage_mem_nhdsSetWithin_of_mem_nhdsSet (hO.mem_nhdsSet.mpr Subset.rfl))
    rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    change t = 0 at ht
    subst t
    refine ⟨⟨hθ,mem_ball_self hT⟩,?_⟩
    change (θ,(0,(F θ).radius 0)) ∈ O
    rw [(F θ).initial_radius]
    exact hRim θ hθ
  obtain ⟨U,hU,hMap⟩ := generalized_tube_lemma_right
    hK isCompact_singleton hTube
  have hU' : U ∈ 𝓝 (0 : ℝ) := by
    rwa [nhdsSetWithin_singleton, nhdsWithin_eq_nhds.mpr (ball_mem_nhds 0 hT)] at hU
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp hU'
  let T' := min T δ
  have hT' : 0 < T' := lt_min hT hδ
  have hSub : ball (0 : ℝ) T' ⊆ ball 0 T := ball_subset_ball (min_le_left _ _)
  have hImage : MapsTo path (K ×ˢ ball (0 : ℝ) T') O := by
    intro y hy
    exact hMap ⟨hy.1,hδU (ball_subset_ball (min_le_right _ _) hy.2)⟩
  have hStrict θ (hθ : θ ∈ K) :
      let S := fun (p q : Param) => (A p).lightSpeed q + (A p).shift q
      let q := (θ,(0,b))
      γ < 1 * rowDet (fixedSensitivity S q)
        (fixedSensitivityTime S q - S θ q.2 • fixedSensitivityRadius S q) := by
    have hθLower := hLower θ hθ
    have hHalf : 40 * m * g < 80 * m * g := by
      nlinarith only [mul_pos hm hg]
    have hDouble : 80 * m * g ≤ 80 * θ.1 * g := by gcongr
    simpa only [γ,one_mul] using (hHalf.trans_le (hDouble.trans (hRank θ hθ)))
  obtain ⟨τ,hτ,hτ',h⟩ := selectedBondiSensitivity_early_on_compact hK A F hO hT' hSmooth
    (fun θ hθ => (min_le_left _ _).trans (hCap θ hθ))
    (hRadius.mono (fun _ hp => ⟨hp.1,hSub hp.2⟩)) hImage hStrict
  refine ⟨τ,hτ,hτ'.trans (min_le_left _ _),hγ,fun θ hθ => ?_⟩
  obtain ⟨hDeriv,hCont,hRank'⟩ := h θ hθ
  have hOrientation s (hs : s ∈ Icc 0 τ) t (ht : t ∈ Icc 0 τ) :
      γ ≤ rowDet (D θ s) (D' θ t) := by
    simpa only [one_mul] using hRank' s hs t ht
  refine ⟨hDeriv,hCont,hOrientation,fun s hs t ht => ?_⟩
  have hst : Icc s t ⊆ Icc 0 τ := fun _ hq => ⟨hs.1.trans hq.1,hq.2.trans ht.2⟩
  simpa only [one_mul] using signed_rowDet_of_derivative (σ := 1) ht.1
    (fun q hq => hDeriv q (hst hq)) (hCont.mono hst) (fun q hq => hRank' s hs q (hst hq))

/-- A continuous family of literal Bondi face graphs with one time cap
and the registered rim margin has a common interval of quantitative
chronological rank. Compactness keeps the full prior in the joint speed
domain. The resulting lower bound is proportional to the time gap. -/
theorem selectedBondiSensitivity_chronological {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
    (P : Prior e χ b H) (A : ∀ θ, PilotRadialADM (P.D θ))
    (F : ∀ θ, PilotBondiFace (A θ))
    {O : Set (Param × Param)} (hO : IsOpen O) {T g : ℝ} (hT : 0 < T) (hg : 0 < g)
    (hSmooth : ContDiffOn ℝ 2
      (fun q : Param × Param => (A q.1).lightSpeed q.2 + (A q.1).shift q.2) O)
    (hCap : ∀ θ ∈ P.box, T ≤ (F θ).time)
    (hRadius : ContinuousOn (fun y : Param × ℝ => (F y.1).radius y.2)
      (P.box ×ˢ ball (0 : ℝ) T))
    (hRim : ∀ θ ∈ P.box, (θ,(0,b)) ∈ O)
    (hRank : ∀ θ ∈ P.box,
      let S := fun (p q : Param) => (A p).lightSpeed q + (A p).shift q
      let q := (θ,(0,b))
      80 * θ.1 * g ≤ rowDet (fixedSensitivity S q)
        (fixedSensitivityTime S q - S θ q.2 • fixedSensitivityRadius S q)) :
    let v := fun (θ : Param) t r => (A θ).lightSpeed (t,r)
    let V := fun (θ : Param) t r => (A θ).shift (t,r)
    let R := fun θ => (F θ).radius
    let D := incomingSensitivity v V R
    let D' := incomingSensitivityTime (fun θ q => v θ q.1 q.2 + V θ q.1 q.2) R
    let γ := 40 * (P.center.1 - P.radius) * g
    ∃ τ > 0, τ ≤ T ∧ 0 < γ ∧ ∀ θ ∈ P.box,
      (∀ t ∈ Icc 0 τ, HasDerivAt (D θ) (D' θ t) t) ∧ ContinuousOn (D' θ) (Icc 0 τ) ∧
      (∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, γ ≤ rowDet (D θ s) (D' θ t)) ∧
      ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc s τ, γ * (t-s) ≤ rowDet (D θ s) (D θ t) := by
  exact selectedBondiSensitivity_chronological_on_compact (isCompact_closedBall _ _)
    (sub_pos.mpr P.positive.2.1) (fun _ hθ => (priorStrengthBounds P hθ).2.1)
    A F hO hT hg hSmooth hCap hRadius hRim hRank

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
