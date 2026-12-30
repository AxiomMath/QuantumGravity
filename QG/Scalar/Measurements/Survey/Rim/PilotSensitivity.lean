import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart

/-! Uniform early sensitivity and its time derivative on the closed seed box. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingSelectedRimJet
open QG.Scalar.Laboratory.PilotGrazingChronologicalRank
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open scoped Classical InnerProductSpace Topology
variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

theorem SeedBox.pilot_sensitivity (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (J : SeedPilotAnnulus B) :
    let v := fun (θ : Param) t s => (B.A θ).lightSpeed (t,s)
    let u := fun (θ : Param) t s => (B.A θ).shift (t,s)
    let d := incomingSensitivity v u (fun θ => (B.F θ).radius)
    let d' := incomingSensitivityTime (fun θ q => v θ q.1 q.2 + u θ q.1 q.2)
      (fun θ => (B.F θ).radius)
    ∃ t₀ > (0:ℝ), t₀ ≤ J.T ∧ ∃ γ > (0:ℝ), ∃ M ≥ (1:ℝ),
      ∀ θ ∈ closedBall center B.r,
        (∀ t ∈ Icc 0 t₀, HasDerivAt (d θ) (d' θ t) t) ∧
        ContinuousOn (d' θ) (Icc 0 t₀) ∧
        (∀ s ∈ Icc 0 t₀, ∀ t ∈ Icc 0 t₀, γ ≤ rowDet (d θ s) (d' θ t)) ∧
        ∀ t ∈ Icc 0 t₀, ‖d θ t‖ ≤ M := by
  intro v u d d'
  obtain ⟨t₁, ht₁, _, hγ, hChron⟩ := B.chronology
  let t₀ := min t₁ J.T
  let X := closedBall center B.r
  let Q := X ×ˢ Icc 0 t₀
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ (Ioo (-τ) τ ×ˢ Ioi (0 : ℝ))
  let s (θ q : Param) := v θ q.1 q.2 + u θ q.1 q.2
  let R (q : Param × ℝ) := (B.F q.1).radius q.2
  let eval (q : Param × ℝ) : Param × Param := (q.1,q.2,R q)
  have ht₀ : 0 < t₀ := lt_min ht₁ J.posTime
  have htT : t₀ ≤ J.T := min_le_right _ _
  have ht₁' : t₀ ≤ t₁ := min_le_left _ _
  have hOpen : IsOpen U :=
    (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod (isOpen_Ioo.prod isOpen_Ioi)
  obtain ⟨hv, hu⟩ := B.pilot_radial_contDiffOn hτ V hI E hLift hRadius
  have hs : ContDiffOn ℝ 2 (fun q : Param × Param => s q.1 q.2) U :=
    (hv.add hu).of_le (by simp)
  have hR : ContinuousOn R Q := B.radius.continuousOn.mono (by
    intro q hq
    refine ⟨⟨B.covers hq.1, B.pilot_positive hq.1⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hq.2.1]
    exact hq.2.2.trans_lt (htT.trans_lt (J.cap.trans_le (min_le_left _ _))))
  have hEval : ContinuousOn eval Q := continuousOn_fst.prodMk (continuousOn_snd.prodMk hR)
  have hMap : MapsTo eval Q U := by
    intro q hq
    have ht : q.2 ∈ Icc (-J.T) J.T :=
      ⟨(neg_nonpos.mpr J.posTime.le).trans hq.2.1, hq.2.2.trans htT⟩
    have hFace := (J.faceRadius q.1 hq.1 q.2 ht).1
    refine ⟨⟨B.covers hq.1, B.pilot_positive hq.1⟩, ⟨?_, ?_⟩, J.posRadius.trans hFace⟩
    · exact (neg_lt_zero.mpr hτ).trans_le hq.2.1
    · exact ht.2.trans_lt ((J.cap.trans_le (min_le_right _ _)).trans (half_lt_self hτ))
  have hd : ContinuousOn (fun q : Param × ℝ => d q.1 q.2) Q :=
    (fixedSensitivity_contDiffOn hOpen hs).continuousOn.comp hEval hMap
  obtain ⟨M, hM⟩ := (show IsCompact Q from (isCompact_closedBall _ _).prod isCompact_Icc)
    |>.exists_bound_of_continuousOn hd
  refine ⟨t₀, ht₀, htT, _, hγ, max 1 M, le_max_left _ _, ?_⟩
  intro θ hθ
  have hSub : Icc 0 t₀ ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht₁'
  obtain ⟨hDer, hCont, hOrient, _⟩ := hChron θ hθ
  exact ⟨fun t ht => hDer t (hSub ht), hCont.mono hSub,
    fun s hs' t ht => hOrient s (hSub hs') t (hSub ht),
    fun t ht => (hM (θ,t) ⟨hθ,ht⟩).trans (le_max_right _ _)⟩

end QG.Scalar.Measurements.Stations
