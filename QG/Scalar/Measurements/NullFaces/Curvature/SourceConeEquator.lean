import QG.Scalar.Measurements.Stations.Optics.SourceGreenSupport

/-! The entire equatorial frontier is the marked sphere. The closed
two-tip diamond is compact on the signed seed slab. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Null Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedRadius_extend from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondCausal

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ : ℝ} {χ : Test} {θ : Param} {D : Diamond e b z}

/-- An exterior point at date zero cannot reach the tip. Every interior
radius occurs on the same incoming ray strictly after date zero. -/
theorem station_equatorial_radii (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := E.realize hχ hz
    (∀ y : Space3, Reaches D.g D.slab (0,y) (D.future,0) → ‖y‖ ≤ b) ∧
    ∀ y : Space3, ‖y‖ < b →
      ∃ t ∈ Ioc 0 D.future, Reaches D.g D.slab (t,y) (D.future,0) := by
  intro D
  let ψ := singletonPsi e z
  let N := singletonLapse e z
  let V := singletonShift e z
  let v := seedUpper_speed ψ N V
  have hTime : Icc 0 E.future ⊆ D.slab :=
    fun _ ht => E.tips_subset ⟨(neg_nonpos.mpr E.future_mem.1.le).trans ht.1,ht.2⟩
  obtain ⟨hψ,hN,hV,_,_,_,hPos,_⟩ := seedRaw_regularFields hχ hz E.regular
  have hMetric (t : ℝ) (ht : t ∈ Icc 0 E.future) (y : Space3) (hy : 0 < ‖y‖) :
      D.g (t,y) = pilotRadialADM (ψ (t,‖y‖)) (N (t,‖y‖)) (V (t,‖y‖)) (grazingUnitRadius y) :=
    facePast_radialMetric_of_regular hχ hz (E.regular t (hTime ht)) hy
  obtain ⟨J,hJ,hArc,R,hR,h₀,hEnd,hPositive,hDer,hGraph,_⟩ :=
    seedIncoming_markedDateGraph E.open_u E.open_s E.zero_u E.rim_pos E.arc
      E.smooth E.tip E.equator (fun a ha h => (E.fields.orientation a ha h).1)
      (v := v) (fun a ha => (E.ray a ha).2)
  obtain ⟨P,hP,hPR⟩ := seedRadius_extend hJ hArc (hR.of_le (by simp))
  have he (t : ℝ) (ht : t ∈ Icc 0 E.future) : P t = R t := (hPR t ht).eq_of_nhds
  have he₀ : P 0 = b := (he 0 ⟨le_rfl,E.future_mem.1.le⟩).trans h₀
  have heT : P E.future = 0 := (he E.future ⟨E.future_mem.1.le,le_rfl⟩).trans hEnd
  have hPosP (t : ℝ) (ht : t ∈ Ico 0 E.future) : 0 < P t := by
    rw [he t (Ico_subset_Icc_self ht)]
    exact hPositive _ ht
  have hdP (t : ℝ) (ht : t ∈ Icc 0 E.future) : HasDerivAt P (-v (t,P t)) t := by
    rw [he t ht]
    exact (hDer t (hArc ht)).congr_of_eventuallyEq (hPR t ht)
  constructor
  · intro y hy
    by_contra! h
    have hn := norm_pos_iff.mp (E.radius_pos.trans h)
    have hex := pilotRadialArrival_incoming_excludes (I := D.slab) D.regular.1 hTime hMetric
      (fun t ht r => (hPos (t,r) ⟨ht,mem_univ _⟩).1)
      (fun t ht r => (hPos (t,r) ⟨ht,mem_univ _⟩).2)
      (hψ.of_le (by simp)) (hN.of_le (by simp)) (hV.of_le (by simp))
      hP.continuous heT hPosP hdP ⟨le_rfl,E.future_mem.1⟩
      (show P 0 < ‖y‖ by rwa [he₀]) (grazingUnitRadius_norm hn)
    rw [grazingUnitRadius_scale hn] at hex
    exact hex hy
  · intro y hy
    by_cases hn : y = 0
    · subst y
      exact ⟨E.future,⟨E.future_mem.1,le_rfl⟩,.refl⟩
    obtain ⟨t,ht,hPt⟩ := intermediate_value_Icc' E.future_mem.1.le hP.continuous.continuousOn
      (show ‖y‖ ∈ Icc (P E.future) (P 0) by rw [heT,he₀]; exact ⟨norm_nonneg _,hy.le⟩)
    have htpos : 0 < t := lt_of_le_of_ne ht.1 fun h =>
      hy.ne ((hPt.symm.trans (congrArg P h.symm)).trans he₀)
    obtain ⟨s,hs,hqs⟩ := hGraph t ht
    rw [← he t ht,hPt] at hqs
    have hspos : 0 < s := lt_of_le_of_ne hs.1 fun h => by
      rw [← h,E.tip] at hqs
      exact (norm_pos_iff.mpr hn).ne (congrArg Prod.snd hqs)
    have hface := (D.upper.face s ⟨hspos,hs.2⟩ _ (grazingUnitRadius_norm hn)).1
    change Reaches D.g D.slab (radialMap E.q (0,s) (grazingUnitRadius y)) (D.future,0) at hface
    refine ⟨t,⟨htpos,ht.2⟩,?_⟩
    simpa only [radialMap,hqs,grazingUnitRadius_scale hn] using hface

/-- The time switch only meets the frontier inside a prescribed rim
collar if its transition interval is sufficiently short. -/
theorem station_cone_compact (h : StationConeControl D)
    (hz : Seed c χ θ z) (hI : D.slab = Ioo (-τ) τ) (hT : D.past = -D.future)
    (hR : (∀ y : Space3, Reaches D.g D.slab (0,y) (D.future,0) → ‖y‖ ≤ b) ∧
      ∀ y : Space3, ‖y‖ < b →
        ∃ t ∈ Ioc 0 D.future, Reaches D.g D.slab (t,y) (D.future,0)) :
    IsCompact (closure D.domain) ∧ ∀ p ∈ frontier D.domain, p.1 = 0 → p ∈ rimSphere b := by
  obtain ⟨hout,hin⟩ := hR
  have h₀ : (0 : ℝ) ∈ D.slab := (stationConeWait D).time_mem
  have hpos (p : Four) (hp : p ∈ D.domain) (ht : 0 ≤ p.1) : ‖p.2‖ ≤ b := by
    have hd := D.regular.2.1 (stationPrior_domain_dates D (subset_closure hp))
    rw [D.diamond] at hp
    exact hout p.2 ((h.vert h₀ hd ht p.2).trans (interior_subset hp).2)
  have hall : closure D.domain ⊆ {p : Four | ‖p.2‖ ≤ b} := by
    have hclosed : IsClosed {p : Four | ‖p.2‖ ≤ b} :=
      isClosed_le (continuous_snd (X := ℝ) (Y := Space3)).norm continuous_const
    apply closure_minimal _ hclosed
    intro p hp
    rcases le_total 0 p.1 with ht | ht
    · exact hpos p hp ht
    · have hm := hpos (reflectADML p) ((stationCone_reflect hz hI hT).1 hp)
        (neg_nonneg.mpr ht)
      rw [show (reflectADML p).2 = p.2 from rfl] at hm
      exact hm
  have hK : IsCompact (Icc D.past D.future ×ˢ closedBall (0 : Space3) b) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hset : closure D.domain ⊆ Icc D.past D.future ×ˢ closedBall (0 : Space3) b := by
    intro p hp
    exact ⟨stationPrior_domain_dates D hp,mem_closedBall_zero_iff.mpr (hall hp)⟩
  refine ⟨hK.of_isClosed_subset isClosed_closure hset,?_⟩
  rintro ⟨t,y⟩ hp he
  change t = 0 at he
  subst t
  rw [(stationCone_open D).frontier_eq] at hp
  change (0 : ℝ) = 0 ∧ ‖y‖ = b
  have hy := hall hp.1
  change ‖y‖ ≤ b at hy
  refine ⟨rfl,le_antisymm hy ?_⟩
  apply le_of_not_gt
  intro hlt
  apply hp.2
  obtain ⟨s,hs,hsr⟩ := hin y hlt
  have hd : s ∈ D.slab := D.regular.2.1 ⟨D.regular.2.2.1.le.trans hs.1.le,hs.2⟩
  exact h.upper (p := (0,y)) hz hI hT h₀ le_rfl (h.earlier (p := (s,y)) hd hsr h₀ hs.1)

end QG.Scalar.Measurements.Stations
