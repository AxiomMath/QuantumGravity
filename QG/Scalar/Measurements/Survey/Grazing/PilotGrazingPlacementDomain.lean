import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart
import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiCausalDomain

/-! The geometric annulus lies inside the original two-tip causal domain. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Fields (reflectADML)
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel_spec)

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center}

theorem SeedPilotAnnulus.face_strictAnti (J : SeedPilotAnnulus B)
    {θ : Param} (hθ : θ ∈ closedBall center B.r) :
    StrictAntiOn (B.F θ).radius (Icc 0 J.T) := by
  have hD (t : ℝ) (ht : t ∈ Icc 0 J.T) :
      HasDerivAt (B.F θ).radius
        (-((B.A θ).lightSpeed (t,(B.F θ).radius t) + (B.A θ).shift (t,(B.F θ).radius t))) t := by
    apply (B.F θ).deriv_radius
    rw [B.cap.2]
    exact ⟨(neg_lt_zero.mpr B.cap.1).trans_le ht.1,ht.2.trans_lt
      (J.cap.trans_le (min_le_left _ _))⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  have h := interior_subset ht
  rw [(hD t h).deriv]
  have ht' : t ∈ Icc (-J.T) J.T := ⟨(neg_nonpos.mpr J.posTime.le).trans h.1,h.2⟩
  have hS := J.shift θ hθ t ht' _ (Ioo_subset_Icc_self (J.faceRadius θ hθ t ht'))
  linarith only [(abs_lt.mp hS).1]

/-- Inside the annulus, the reflection of the same future face gives the
past-tip attachment. The chosen later face bounds the inside radial band. -/
theorem SeedPilotAnnulus.domain_of_radial (J : SeedPilotAnnulus B)
    {θ : Param} (hθ : θ ∈ closedBall center B.r) {u t : ℝ} {q : Space3}
    (hu : u < J.T) (ht : t ∈ Ioo 0 u)
    (hGap : (B.F θ).radius u < ‖q‖ ∧ ‖q‖ < (B.F θ).radius t) :
    (t,q) ∈ (B.D θ).domain := by
  let G := B.D θ
  let A := B.A θ
  let F := B.F θ
  have hu₀ := ht.1.trans ht.2
  have hτ : 0 < τ := by
    have h := (J.posTime.trans J.cap).trans_le (min_le_right _ _)
    linarith
  have hDate (s : ℝ) (hs : s ∈ Ioo (-J.T) J.T) : s ∈ Ioo (-F.time) F.time := by
    have hT := J.cap.trans_le (min_le_left _ _)
    rw [show F.time = B.T from B.cap.2 θ]
    exact ⟨(neg_lt_neg hT).trans hs.1,hs.2.trans hT⟩
  let A' : PilotRadialADM G :=
    { A with
      region := A.region ∩ (univ ×ˢ Ioo J.lo J.hi)
      open_region := A.open_region.inter (isOpen_univ.prod isOpen_Ioo)
      rim_mem := ⟨A.rim_mem,mem_univ _,J.rim⟩
      ψ_pos := fun p hp => A.ψ_pos p hp.1
      lapse_pos := fun p hp => A.lapse_pos p hp.1
      ψ_smooth := A.ψ_smooth.mono inter_subset_left
      lapse_smooth := A.lapse_smooth.mono inter_subset_left
      shift_smooth := A.shift_smooth.mono inter_subset_left
      metric := fun s y hs hy => A.metric s y hs.1 hy }
  let F' : PilotBondiFace A' :=
    { time := J.T
      time_pos := J.posTime
      parameter := F.parameter
      radius := F.radius
      initial_parameter := F.initial_parameter
      initial_radius := F.initial_radius
      graph := fun s hs => F.graph s (hDate s hs)
      original_face := fun s hs => F.original_face s ⟨hs.1,
        (hDate s ⟨(neg_lt_zero.mpr J.posTime).trans_le hs.1,hs.2⟩).2⟩
      inside := fun s hs => ⟨F.inside s (hDate s hs),mem_univ _,
        J.faceRadius θ hθ s (Ioo_subset_Icc_self hs)⟩
      deriv_radius := fun s hs => F.deriv_radius s (hDate s hs) }
  have hSlab : Icc (-u) u ⊆ G.slab := by
    have h := (hu.trans J.cap).trans_le (min_le_right _ _)
    have h' := h.trans (half_lt_self hτ)
    intro s hs
    rw [show G.slab = Ioo (-τ) τ from B.slab θ]
    exact ⟨(neg_lt_neg h').trans_le hs.1,hs.2.trans_lt h'⟩
  have hTube : Icc (-u) u ×ˢ Ioo J.lo J.hi ⊆ A'.region := by
    rintro ⟨s,r⟩ ⟨hs,hr⟩
    exact ⟨by change (s,r) ∈ (B.A θ).region; rw [B.pilot_region]; exact ⟨B.slab θ ▸ hSlab hs,mem_univ _⟩,
      mem_univ _,hr⟩
  have hS (s : ℝ) (hs : s ∈ Icc (-u) u) (r : ℝ) (hr : (s,r) ∈ A'.region) :
      |A'.shift (s,r)| ≤ A'.lightSpeed (s,r) :=
    (J.shift θ hθ s ⟨(neg_le_neg hu.le).trans hs.1,hs.2.trans hu.le⟩ r
      (Ioo_subset_Icc_self hr.2.2)).le
  let lower (s : ℝ) := F.radius (-s)
  have hLower : ContinuousOn lower (Icc (-u) 0) := by
    intro s hs
    have h : -s ∈ Ioo (-J.T) J.T :=
      ⟨(neg_lt_zero.mpr J.posTime).trans_le (neg_nonneg.mpr hs.2),
        (neg_le_neg hs.1).trans_lt (by simpa using hu)⟩
    exact (((F.deriv_radius (-s) (hDate (-s) h)).continuousAt).comp
      continuous_neg.continuousAt).continuousWithinAt
  have hTip : G.past = -G.future := by
    obtain ⟨raw,hs,he⟩ := B.raw θ (B.covers hθ)
    change (B.D θ).past = -(B.D θ).future
    rw [← he]
    rfl
  have hSeed : Seed c χ θ (B.z θ) := B.label θ (B.covers hθ) ▸ seedLabel_spec c χ θ
  have hPast (s : ℝ) (hs : s ∈ Icc (-u) 0) (n : Space3) (hn : ‖n‖ = 1) :
      Reaches G.g G.slab (G.past,0) (s,lower s • n) := by
    have hs' : -s ∈ Ico 0 F.time :=
      ⟨neg_nonneg.mpr hs.2,(neg_le_neg hs.1).trans_lt (by
        rw [show F.time = B.T from B.cap.2 θ]; simpa using hu.trans (J.cap.trans_le (min_le_left _ _)))⟩
    have hReflect (s : ℝ) (hs : s ∈ G.slab) : -s ∈ G.slab := by
      rw [show G.slab = Ioo (-τ) τ from B.slab θ] at hs ⊢
      exact ⟨neg_lt_neg hs.2,by simpa using neg_lt_neg hs.1⟩
    have hr := seedArrival_reaches_reflection hReflect
      (fun w hw v => seedArrival_waitMetric_reflection hSeed (G.regular.2.2.2.2.2.2.2 w.1 hw) w.2 v)
      (F.futureBoundary hs' hn).1
    rw [hTip]
    change Reaches (Canonical.waitMetric e [(B.z θ,0)] 0) G.slab
      (-(B.D θ).future,0) (s,lower s • n)
    simpa only [Fields.reflectADML_apply, neg_neg, lower] using hr
  have hLim : ‖q‖ ∈ Ioo J.lo J.hi := by
    have hu' : u ∈ Icc (-J.T) J.T := ⟨(neg_lt_zero.mpr J.posTime).le.trans hu₀.le,hu.le⟩
    have ht' : t ∈ Icc (-J.T) J.T := ⟨(neg_lt_zero.mpr J.posTime).le.trans ht.1.le,ht.2.le.trans hu.le⟩
    exact ⟨(J.faceRadius θ hθ u hu').1.trans hGap.1,
      hGap.2.trans (J.faceRadius θ hθ t ht').2⟩
  have hB : F.radius t ≤ b := by
    exact ((J.face_strictAnti hθ ⟨le_rfl,J.posTime.le⟩
      ⟨ht.1.le,ht.2.le.trans hu.le⟩ ht.1).le).trans_eq F.initial_radius
  refine pilotBondi_radialBand_subset_domain F'
    (neg_nonpos.mpr hu₀.le) hu J.posRadius.le hSlab hTube hS lower hLower
    (by simpa [lower] using F.initial_radius) hPast ht hLim ?_ (lt_min (hGap.2.trans_le hB) hGap.2)
  simpa [lower,F'] using hGap.1

end QG.Scalar.Measurements.Stations
