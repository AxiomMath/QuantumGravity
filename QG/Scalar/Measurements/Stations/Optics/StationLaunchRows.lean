import QG.Scalar.Measurements.Stations.Optics.StationLaunchPast
import QG.Scalar.Measurements.Stations.Optics.StationLaunchFits
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSpeed
import QG.Scalar.Measurements.Stations.Optics.StationLaunchMargins
import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalArray

/-! Physical source sites at the early writer and the reserved reader dates. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Classical Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations Canonical.StationPlacement
open Canonical.StationRows (Group)
open ScalarModel.Stations (Record)
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 3072

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {χ : Test} {hχ : Completion χ} {b τ C₀ : ℝ} {p : Param}
    {N : ℕ} {k : Scale N} {w : Field x} {S : History → Tangent}

/-- A collar of the actual tile and the fixed angular support. The nearby
point on the face need not itself be in the open diamond. -/
def stationLaunchNear (D : Diamond e b z) (I : Cell) (g : Function3) (N : ℕ) : Set Four :=
  {q | ∃ v ∈ hits D I, ∃ n ∈ tsupport g,
    ‖n‖ = 1 ∧ dist q (radialMap D.q (0,v) n) ≤ b/N}

/-- A row is an actual compact dual on its marked member. -/
def StationLaunchOrigin (D : Diamond e b z) (I : Cell) (g : Function3) (N : ℕ)
    (f : Amp) : Prop :=
  Amplitude f ∧ ∃ J : Source, completeIn D J ∧ initialDual D J f ∧
    locus J ⊆ stationLaunchNear D I g N

/-- The two physical row profiles belong to the smaller closed tile on
each member, including every programmed estimate. -/
theorem StationPhysicalArray.leaves {P : Prior e χ b modes}
    {a d E : ℝ} {M : StationOddMenu k P.disks} {f : P.box → Cell → Bool → ℝ → ℝ}
    (A : StationPhysicalArray P f a d E M)
    (hf : ∀ (θ : P.box) (I : Cell), I.range ⊆ P.layer.range →
      I.lower + I.upper = 2*I.center → ∀ s,
        ContDiff ℝ ∞ (f θ I s) ∧ tsupport (f θ I s) ⊆ Ioo I.lower I.upper)
    {L C : ℝ} (T : PilotPlan w P N L C) (r : Record) (i : Group k A.slots.layout.rows) :
    rowLeaves A.slots T A.cell r i := by
  intro j hj s
  obtain ⟨_,hDisk,hRow⟩ := (A.slots.layout.mem_group j i).mp hj
  let θ := T.estimate r
  let I := A.cell i.2.2
  have hLayer := A.inside i.2.2
  have hI : closure I.range ⊆ Ioo 0 (P.D θ.val).B :=
    (closure_mono hLayer).trans (P.interior θ.val θ.property)
  obtain ⟨hSmooth,hs⟩ := hf θ I hLayer (A.midpoint i.2.2) s
  have hc : HasCompactSupport (f θ I s) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self)
  obtain ⟨hg,hgc,hgo⟩ := M.supported i.2.1 (j.1.2,j.2.1)
  rw [A.raw]
  simp only [StationOddMenu.row, StationOddMenu.column,hDisk,hRow]
  exact (stationOddColumn_patch (P.D θ.val) true hI hg hgc hgo hSmooth hc
    (hs.trans Ioo_subset_Icc_self)).1

private theorem launchUnused (D : Diamond e b z) {C : ℝ} (V : Inverse modes D true C)
    (S : History → Tangent) (L t σ : ℝ) (h : StationConeControl D)
    (hz : Seed c χ p z) (hI : D.slab = Ioo (-τ) τ) (hT : D.past = -D.future)
    (ht : 0 ≤ t-σ) (hs : Icc (t-σ) (t+σ) ⊆ D.slab) :
    Nonempty (CompactAxis D S L t σ) := by
  have h₀ : locus (0 : Source) = ∅ := by simp [locus]
  have hJ : completeIn D 0 := by
    refine ⟨⟨⟨by simp [HasCompactSupport], fun _ => contDiff_const, fun _ => ?_⟩,
      by simp [HasCompactSupport],fun _ => contDiff_const,by rw [h₀]; simp,?_⟩, by rw [h₀]; simp⟩
    · exact Matrix.isSymm_zero
    · intro q _ j
      simp [d4]
  obtain ⟨hD,_,hDual⟩ := V.trace 0 hJ
  obtain ⟨U,_⟩ := stationLaunchPast_axis h hz hI hT V hJ (V.norm _ hD.1).1
    hDual ht hs (by simp [h₀]) S L
  exact ⟨U⟩

/-- Both menus can use the same compact representatives on the same
prior. The writer has an early clearance interval, the reader keeps
the additional b/N margin needed for true-member transfer. -/
theorem stationLaunchRows (G : QG.Scalar.Geometry.EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hRadius : e.radius ≤ G.base.radius) (htime : e.time ≤ G.time)
    (hτ : 0 < τ) (S : History → Tangent) :
    ∃ δ > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {p : Param}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ {j : ℕ} (Z : ∀ d, StationAngularCutoff (P.disks d) j) (C : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} {l A u D K ε : ℝ} {W : ℕ → ℝ}
      (M : StationAngularMenu Z l A u D K W ε k)
      {f : P.box → Cell → Bool → ℝ → ℝ} {d w₀ E : ℝ}
      (X : StationPhysicalArray P f d w₀ E M.menu)
      (g : P.box → X.slots.layout.Ports → Bool → Amp),
      (∀ θ i s, StationLaunchOrigin (P.D θ.val) (X.cell i.1.1)
        (M.menu.test i.2.2 (i.1.2,i.2.1)) N (g θ i s)) →
      ∀ {L : ℝ},
      (∀ (θ : P.box) {σ : ℝ}, 0 < σ → 3*σ ≤ b/24 → 3*σ < P.time →
        ∃ F : X.slots.layout.Ports → Bool → CompactAxis (P.D θ.val) S L (2*σ) σ,
          (∀ i s, StationLaunchClearance (F i s)) ∧
          ∀ i s, (F i s).axis = dilate L ((S [(P.z θ.val,2*σ)]).direct (g θ i s))) ∧
      ∀ {w : Field x} (T : PilotPlan w P N L C) {a d₀ : ℝ},
      StationReservedGeometry T X.cell a d₀ (b/24) → 8*(a+4) ≤ C →
      6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d₀ →
      ∃ date₀ : Record → Group k X.slots.layout.rows → ℝ, ∃ σ > (0:ℝ),
        2*σ = stationReaderWidth k b ∧ reserved X.cell date₀ σ T ∧
        (∀ r i, date₀ r i ∈ Ioo 0 P.time) ∧
        (∀ r ∈ T.records, ∀ i, ∃ v : ℝ,
          let D := P.D (T.estimate r).val
          StationReservedCentre D (X.cell i.2.2) v ∧
          date₀ r i = date D v - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i) ∧
        ∃ F : RowSources X.slots S T date₀ σ,
          ∀ r ∈ T.records, ∀ i j s,
            let θ := T.estimate r
            let D := P.D θ.val
            (F r i j s).axis = dilate L ((S [(P.z θ.val,date₀ r i)]).direct (g θ j.val s)) ∧
            fits D D.domain (hits D (X.cell i.2.2)) (P.disks i.2.1) (C*b/N-b/N)
              (Icc (date₀ r i-σ) (date₀ r i+σ)) (F r i j s).footprint := by
  obtain ⟨δ,hδ,_,hSpeed⟩ := stationLaunchSpeed G hFlow hLift htime hτ
  refine ⟨δ,hδ.1,?_⟩
  intro χ hχ b p B hSize C₀ V I hI P j Z C
  have hb := B.spans.1
  have hCone (θ : P.box) := hSpeed (P.D θ.val) (B.slab θ.val) (hSize θ.val θ.property)
  have hTips (θ : P.box) : (P.D θ.val).past = -(P.D θ.val).future := by
    obtain ⟨R,hz,hD⟩ := B.raw θ.val (B.covers θ.property)
    change (B.D θ.val).past = -(B.D θ.val).future
    rw [← hD]
    rfl
  obtain ⟨ρ₀,hρ₀,hRadius₀⟩ := B.station_launchRadius G.base hLift hRadius hτ V I hI
  obtain ⟨ρ₁,hρ₁,hAngular⟩ := stationLaunchAngular Z
  let ρ := min ρ₀ ρ₁
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  have hsmall : Tendsto (fun N : ℕ => b/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmul (v : ℝ) : Tendsto (fun N : ℕ => v*(b/N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul v
  have hmin : 0 < min (ρ/2) (ρ^2/4) := by positivity
  have h24 : 0 < b/24 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ), hsmall.eventually (gt_mem_nhds h24),
    (hmul C).eventually (gt_mem_nhds hmin),
    (hmul (C/2+1)).eventually (gt_mem_nhds h24)] with N hN hLate hWidth hAdvance
  intro k l A u D K ε W M f d w₀ E X g hOrigin L
  constructor
  · intro θ σ hσ hEarly hEnd
    have ht : 0 ≤ 2*σ-σ := by linarith
    have hs : Icc (2*σ-σ) (2*σ+σ) ⊆ (P.D θ.val).slab :=
      (Icc_subset_Icc ht (by linarith only [hEnd])).trans (P.future.2 θ.val θ.property)
    have hAxis (i : X.slots.layout.Ports) (s : Bool) :
        ∃ U : CompactAxis (P.D θ.val) S L (2*σ) σ,
          StationLaunchClearance U ∧
          U.axis = dilate L ((S [(P.z θ.val,2*σ)]).direct (g θ i s)) := by
      obtain ⟨hf,J,hJ,hDual,hNear⟩ := hOrigin θ i s
      have hAfter (q : Four) (hq : q ∈ locus J) : 2*σ+σ < q.1 := by
        obtain ⟨r,hr,n,_,_,hDist⟩ := hNear hq
        have hDate := (B.hit_date_bounds (B.covers θ.property) (Ioo_subset_Ioc_self hr.1)
          ((X.inside i.1.1 hr.2).2.le.trans hI)).1
        rw [Prod.dist_eq,max_le_iff,Real.dist_eq] at hDist
        have hOffset := (abs_le.mp hDist.1).1
        change -(b/(N:ℝ)) ≤ q.1 - date (B.D θ.val) r at hOffset
        linarith only [hDate,hOffset,hEarly,hLate]
      obtain ⟨U,he,_,hc,_⟩ := stationLaunchPast_axis (hCone θ).1
        (P.seed θ.val θ.property) (B.slab θ.val) (hTips θ) (V θ.val θ.property)
        hJ hf hDual ht hs hAfter S L
      exact ⟨U,hc,he⟩
    choose F hClear hAxis using hAxis
    exact ⟨F,hClear,hAxis⟩
  intro w T a d₀ hGeometry hC hScale
  obtain ⟨hit,t,σ,hσ,hPulse,hRes,hIn,hHit,hDate,hIdle⟩ :=
    stationReserved_of_geometry T X.cell hGeometry hN
      (by linarith only [hGeometry.nonnegative,hC])
      (by linarith only [hGeometry.nonnegative,hC]) hAdvance hScale
  have hTimes (r : Record) (hr : r ∈ T.records) (i : Group k X.slots.layout.rows) :
      ∃ v : ℝ, let D := P.D (T.estimate r).val
        StationReservedCentre D (X.cell i.2.2) v ∧
        t r i = date D v - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i := by
    have hNormal : stationReserved_record T r = r := by
      unfold stationReserved_record
      exact ite_eq_left hr
    let Q (r' : Record) := StationReservedCentre (P.D (T.estimate r').val)
      (X.cell i.2.2) (hit r i.2.2) ∧
      t r i = date (P.D (T.estimate r').val) (hit r i.2.2) - C*b/(2*(N:ℝ)) +
        stationRowOffset (stationReaderWidth k b) i
    have hQ : Q (stationReserved_record T r) := ⟨hHit r i.2.2,hDate r i⟩
    exact ⟨hit r i.2.2,Eq.mp (congrArg Q hNormal) hQ⟩
  refine ⟨t,σ,hσ,hPulse,hRes,hIn,hTimes,?_⟩
  have hFinish : 0 < T.finish :=
    ((T.limits.1.trans (T.limits.2.2 0 0).1).trans_lt (T.arms 0 0).forward).trans_le
      (T.limits.2.2 0 0).2.1
  have hInterval (r : Record) (i : Group k X.slots.layout.rows) :
      0 ≤ t r i-σ ∧ t r i+σ ≤ P.time := by
    have hActive (r : Record) (hr : r ∈ T.records) :
        0 ≤ t r i-σ ∧ t r i+σ ≤ P.time := by
      have h := (hRes.2.2.2.2 r hr).1 i
      exact ⟨(hFinish.trans h.1).le,h.2.1.le⟩
    by_cases hr : r ∈ T.records
    · exact hActive r hr
    rw [hIdle r hr]
    exact hActive 0 (stationReserved_zero_record T)
  have hRow (r : Record) (i : Group k X.slots.layout.rows)
      (j : ↥(X.slots.layout.group i)) (s : Bool) :
      let θ := T.estimate r
      let Y := P.D θ.val
      ∃ U : CompactAxis Y S L (t r i) σ, r ∈ T.records →
        U.axis = dilate L ((S [(P.z θ.val,t r i)]).direct (g θ j.val s)) ∧
        fits Y Y.domain (hits Y (X.cell i.2.2)) (P.disks i.2.1) (C*b/N-b/N)
          (Icc (t r i-σ) (t r i+σ)) U.footprint := by
    intro θ Y
    obtain ⟨ht,hEnd⟩ := hInterval r i
    have hs : Icc (t r i-σ) (t r i+σ) ⊆ Y.slab :=
      (Icc_subset_Icc ht hEnd).trans (P.future.2 θ.val θ.property)
    by_cases hr : r ∈ T.records
    · obtain ⟨v,hCentre,hAt⟩ := hTimes r hr i
      obtain ⟨hf,J,hJ,hDual,hNear⟩ := hOrigin θ j.val s
      obtain ⟨_,hDisk,hCell⟩ := (X.slots.layout.mem_group j.val i).mp j.property
      rw [hDisk,hCell] at hNear
      have hAfter (q : Four) (hq : q ∈ locus J) : t r i+σ < q.1 := by
        obtain ⟨v',hv',n,_,_,hClose⟩ := hNear hq
        exact stationLaunchAfter T X.cell hGeometry hN hC hScale r hr i v (t r i) σ
          hCentre hAt hPulse q ⟨v',hv',n,hClose⟩
      obtain ⟨U,he,hFoot,hClear,_⟩ := stationLaunchPast_axis (hCone θ).1
        (P.seed θ.val θ.property) (B.slab θ.val) (hTips θ) (V θ.val θ.property)
        hJ hf hDual ht hs hAfter S L
      refine ⟨U,fun _ => ⟨he,stationLaunchFits T X.cell hGeometry hN hC hScale hρ
        hWidth r hr i v (t r i) σ hCentre hAt hPulse U.footprint hClear ?_⟩⟩
      intro t' _ y hy
      rw [hFoot] at hy
      obtain ⟨q,hq,hSpeed⟩ := stationLaunchPast_speed (hCone θ).2
        (show (t',y) ∈ stationLaunchPast Y J from hy)
      obtain ⟨v',hv',n,hn,hu',hClose⟩ := hNear hq
      exact ⟨q,hSpeed,v',hv',n,hu',
        (ball_subset_ball (min_le_right _ _)).trans (hAngular M _ _ n hn),
        (min_le_left _ _).trans (hRadius₀ θ _ (X.inside i.2.2) v' hv'),hClose⟩
    · obtain ⟨U⟩ := launchUnused Y (V θ.val θ.property) S L (t r i) σ
        (hCone θ).1 (P.seed θ.val θ.property) (B.slab θ.val) (hTips θ) ht hs
      exact ⟨U,fun h => (hr h).elim⟩
  choose F hF using hRow
  exact ⟨F,fun r hr i j s => hF r i j s hr⟩

end QG.Scalar.Measurements.Stations
