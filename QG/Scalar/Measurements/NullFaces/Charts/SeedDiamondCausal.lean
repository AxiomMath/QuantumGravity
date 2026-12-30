import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingDateGraph
import QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields
import QG.Scalar.Measurements.NullFaces.Charts.SeedArrivalReflection
import QG.Scalar.Measurements.Survey.Apparatus.PilotRadialArrivalFrontier
import QG.Scalar.Measurements.NullFaces.Charts.SeedEquatorFrontier
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Causal tests derived from the original signed ADM seed. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Canonical QG.Canonical.BH.FractionSymbol NativePilotAdmission PilotGrazingNewtonMargin
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedRaw_regularDate from QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem seedRadius_extend {J : Set ℝ} (hJ : IsOpen J) {b : ℝ} (hArc : Icc 0 b ⊆ J)
    {R : ℝ → ℝ} (hR : ContDiffOn ℝ 1 R J) :
    ∃ P : ℝ → ℝ, ContDiff ℝ 1 P ∧ ∀ t ∈ Icc 0 b, P =ᶠ[𝓝 t] R := by
  obtain ⟨V,hV,hInside,hClosure⟩ := normal_exists_closure_subset isClosed_Icc hJ hArc
  obtain ⟨W,hW,hVW,hWJ⟩ := normal_exists_closure_subset isClosed_closure hJ hClosure
  obtain ⟨cut,hCut,_,hSupport,hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (1 : ℕ∞)) hW isClosed_closure hVW
  let P := fun t => cut t * R t
  refine ⟨P,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro t
    by_cases ht : t ∈ J
    · exact hCut.contDiffAt.mul (hR.contDiffAt (hJ.mem_nhds ht))
    · have hOutside : t ∈ (closure W)ᶜ := fun h => ht (hWJ h)
      have hc : ContDiffAt ℝ 1 (fun _ : ℝ => (0 : ℝ)) t := contDiffAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hOutside] with s hs
      have hs' : s ∉ Function.support cut := by
        rw [hSupport]
        exact fun hs' => hs (subset_closure hs')
      simp [P,Function.notMem_support.mp hs']
  · intro t ht
    filter_upwards [hV.mem_nhds (hInside ht)] with s hs
    simp [P,(hOne s).mp (subset_closure hs)]

private theorem seedShift_zero_at_equator {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {χ : Test} {p : Param}
    (hz : Seed c χ p z) (hReg : Regular e [(z,0)]) (r : ℝ) : singletonShift e z (0,r) = 0 := by
  obtain ⟨d,hd,_,hSize,hTime⟩ := seedRaw_regularDate hReg
  have hSize' : xNorm 6 (energyData c z) ≤ d := by
    simpa [QG.Canonical.restart,QG.Canonical.follow] using hSize
  have h := (rimSeed_adm_dateParity e hz hd hSize' hTime).2.2
  simp only [neg_zero] at h
  have hAxis := congrFun (congrFun h (0 : Axis)) (radialPoint r)
  simp only [Pi.neg_apply] at hAxis
  have hZero : (e.lift (e.flow (energyData c z) 0)).2.2 0 (radialPoint r) = 0 := by
    linarith only [hAxis]
  simpa [singletonShift,QG.Canonical.segment,QG.Canonical.restart,QG.Canonical.follow] using hZero

/-- The raw signed incoming areal chart supplies all canonical causal
frontier tests. The past tip is the reflected future tip on the same
regular singleton, and the vertical patch follows from zero equatorial
shift and positivity of the lapse. -/
theorem seedDiamond_causal_of_raw {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {χ : Test} {p : Param}
    (hχ : Completion χ) (hz : Seed c χ p z)
    {I : Set ℝ} (hI : IsOpen I) (hSymm : ∀ t ∈ I, -t ∈ I)
    (hReg : ∀ t ∈ I, Regular e [(z,t)]) {tip rim b : ℝ}
    (hTip : 0 < tip) (hRim : 0 < rim) (hb : 0 < b) (hSlab : Icc (-tip) tip ⊆ I)
    {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S) (hU₀ : 0 ∈ U) (hArc : Icc 0 rim ⊆ S)
    {q : QuotientPoint → QuotientPoint} (hq : ContDiffOn ℝ ∞ q (U ×ˢ S))
    (hCentre : q (0,0) = (tip,0)) (hEquator : q (0,rim) = (0,b))
    (hRad : ∀ a ∈ U ×ˢ S, 0 < a.2 → 0 < (q a).2)
    (hRay : ∀ a ∈ U ×ˢ S, ∃ d > 0, HasDerivAt (fun r => q (a.1,r))
      (-d,seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z) (q a)*d) a.2) :
    SeedDiamondCausalTests e z I (-tip) tip b rim q := by
  let ψ := singletonPsi e z
  let α := singletonLapse e z
  let β := singletonShift e z
  let v := seedUpper_speed ψ α β
  let g := QG.Canonical.waitMetric e [(z,0)] 0
  obtain ⟨hψC,hαC,hβC,_,_,_,hPos,_,_,_⟩ := seedRaw_regularFields hχ hz hReg
  have hTipSlab : Icc 0 tip ⊆ I := fun _ ht => hSlab ⟨(neg_nonpos.mpr hTip.le).trans ht.1,ht.2⟩
  have h0I : (0 : ℝ) ∈ I := hTipSlab ⟨le_rfl,hTip.le⟩
  have hMetric (t : ℝ) (ht : t ∈ Icc 0 tip) (y : Space3) (hy : 0 < ‖y‖) :
      g (t,y) = pilotRadialADM (ψ (t,‖y‖)) (α (t,‖y‖)) (β (t,‖y‖)) (grazingUnitRadius y) :=
    facePast_radialMetric_of_regular hχ hz (hReg _ (hTipSlab ht)) hy
  have hψ (t : ℝ) (ht : t ∈ I) (r : ℝ) : 0 < ψ (t,r) := (hPos _ ⟨ht,mem_univ _⟩).1
  have hα (t : ℝ) (ht : t ∈ I) (r : ℝ) : 0 < α (t,r) := (hPos _ ⟨ht,mem_univ _⟩).2
  have hψ1 : ContDiffOn ℝ 1 ψ (I ×ˢ univ) := hψC.of_le (by simp)
  have hα1 : ContDiffOn ℝ 1 α (I ×ˢ univ) := hαC.of_le (by simp)
  have hβ1 : ContDiffOn ℝ 1 β (I ×ˢ univ) := hβC.of_le (by simp)
  have hReflect (w : Four) (hw : w.1 ∈ I) (u : Four) :
      metricPair (g (reflectADML w)) (-reflectADML u) (-reflectADML u) = metricPair (g w) u u :=
    seedArrival_waitMetric_reflection hz (hReg _ hw) w.2 u
  obtain ⟨J,hJ,hJArc,R,hR,hR₀,hEnd,hRPos,hRD,_,hRBack⟩ :=
    seedIncoming_markedDateGraph hU hS hU₀ hRim hArc hq hCentre hEquator hRad hRay
  obtain ⟨P,hPC,hPE⟩ := seedRadius_extend hJ hJArc (hR.of_le (by simp))
  have hEq (t : ℝ) (ht : t ∈ Icc 0 tip) : P t = R t := (hPE t ht).eq_of_nhds
  have hP₀ : P 0 = b := (hEq 0 ⟨le_rfl,hTip.le⟩).trans hR₀
  have hPEnd : P tip = 0 := (hEq tip ⟨hTip.le,le_rfl⟩).trans hEnd
  have hPPos (t : ℝ) (ht : t ∈ Ico 0 tip) : 0 < P t := by
    rw [hEq t (Ico_subset_Icc_self ht)]
    exact hRPos t ht
  have hPD (t : ℝ) (ht : t ∈ Icc 0 tip) : HasDerivAt P (-v (t,P t)) t := by
    rw [hEq t ht]
    exact (hRD t (hJArc ht)).congr_of_eventuallyEq (hPE t ht)
  have hUpper (s : ℝ) (hs : s ∈ Ico 0 tip) (n : Space3) (hn : ‖n‖ = 1) :
      QG.Canonical.Null.nullBoundary g I (s,P s • n) (tip,0) :=
    pilotRadialArrival_incoming_nullBoundary hI hTipSlab hTipSlab hMetric hψ hα hψ1 hα1 hβ1
      hPC hPEnd hPPos hPD hs hn
  have hOut (r : ℝ) (hr : b < r) (n : Space3) (hn : ‖n‖ = 1) :
      ¬ Reaches g I (0,r • n) (tip,0) :=
    pilotRadialArrival_incoming_excludes hI hTipSlab hMetric hψ hα hψ1 hα1 hβ1
      hPC.continuous hPEnd hPPos hPD ⟨le_rfl,hTip⟩ (by rwa [hP₀]) hn
  refine ⟨?_,?_,?_⟩
  · rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t = 0 at ht
    change ‖y‖ = b at hy
    subst t
    have hy₀ : y ≠ 0 := norm_pos_iff.mp (hy.symm ▸ hb)
    let n := grazingUnitRadius y
    have hn : ‖n‖ = 1 := grazingUnitRadius_norm hy₀
    have hs : P 0 • n = y := by rw [hP₀,← hy]; exact grazingUnitRadius_scale hy₀
    have hUp := hUpper 0 ⟨le_rfl,hTip⟩ n hn
    rw [hs] at hUp
    exact ⟨by simpa using seedArrival_nullBoundary_reflection hSymm hReflect hUp,hUp⟩
  · intro r hr n hn
    obtain ⟨ht,hBack⟩ := hRBack r ⟨hr.1.le,hr.2⟩
    have hLess : (q (0,r)).1 < tip := by
      refine lt_of_le_of_ne ht.2 fun h => ?_
      have hρ := hRad (0,r) ⟨hU₀,hArc ⟨hr.1.le,hr.2⟩⟩ hr.1
      rw [← hBack,h,hEnd] at hρ
      exact (lt_irrefl _) hρ
    have hUp := hUpper (q (0,r)).1 ⟨ht.1,hLess⟩ n hn
    rw [hEq _ ht,hBack] at hUp
    exact hUp
  · have h0 := show ((0,b) : ℝ × ℝ) ∈ I ×ˢ univ from ⟨h0I,mem_univ _⟩
    have hOpen : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
    have hBase := hOpen.mem_nhds h0
    have hαAt := (hα1.contDiffAt hBase).continuousAt
    have hψAt := (hψ1.contDiffAt hBase).continuousAt
    have hβAt := (hβ1.contDiffAt hBase).continuousAt
    have hZero : β (0,b) = 0 := seedShift_zero_at_equator hz (hReg _ h0I) b
    have hLight : 0 < α (0,b) / ψ (0,b)^2 := div_pos (hα _ h0I _) (sq_pos_of_pos (hψ _ h0I _))
    have hGap : |β (0,b)| < α (0,b) / ψ (0,b)^2 := by simpa [hZero] using hLight
    have hNear := hβAt.abs.eventually_lt (hαAt.div (hψAt.pow 2) (pow_ne_zero 2 (hψ _ h0I _).ne')) hGap
    obtain ⟨ε,hε,hBox⟩ := Metric.mem_nhds_iff.mp hNear
    let δ := min (tip/2) (ε/2)
    let a := b - min (b/2) δ
    have hδ : 0 < δ := lt_min (half_pos hTip) (half_pos hε)
    have hδTip : δ ≤ tip := (min_le_left _ _).trans (half_le_self hTip.le)
    have hδε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have ha : 0 ≤ a := sub_nonneg.mpr ((min_le_left _ _).trans (half_le_self hb.le))
    have hab : a < b := sub_lt_self _ (lt_min (half_pos hb) hδ)
    have hδSlab : Icc (-δ) δ ⊆ I := fun _ ht => hSlab ⟨(neg_le_neg hδTip).trans ht.1,ht.2.trans hδTip⟩
    apply seedDiamond_equator_outward hχ hz ha hab hδ hδSlab (fun _ ht => hReg _ (hδSlab ht))
      hPC.continuous.continuousOn hP₀ (by simpa [v,seedUpper_speed,hP₀] using hPD 0 ⟨le_rfl,hTip.le⟩)
      (by simpa [β,hZero] using hLight)
    · intro t ht r hr
      have htε : |t| < ε := (abs_le.mpr ht).trans_lt hδε
      have hrε : |r-b| < ε := by
        rw [abs_of_neg (sub_neg.mpr hr.2)]
        have : b - r < min (b/2) δ := by dsimp [a] at hr; linarith [hr.1]
        linarith [this.trans_le (min_le_right (b/2) δ),hδε]
      have hB : (t,r) ∈ Metric.ball ((0,b) : ℝ × ℝ) ε := by
        rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero]
        exact max_lt htε hrε
      exact ⟨hψ _ (hδSlab ht) _,(hBox hB).le⟩
    · intro t ht n hn
      have hBound : t < tip := ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hTip))
      simpa using seedArrival_reaches_reflection hSymm hReflect (hUpper t ⟨ht.1.le,hBound⟩ n hn).1
    · intro t ht n hn
      have hBound : t < tip := ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hTip))
      exact (hUpper t ⟨ht.1.le,hBound⟩ n hn).1
    · exact hOut

end QG.Scalar.Laboratory
