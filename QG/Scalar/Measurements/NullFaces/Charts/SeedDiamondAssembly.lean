import QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

/-! Assemble the canonical singleton diamond from the raw incoming chart. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Canonical
open private primitive_deriv from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

/-- The causal interior of the original singleton between the two tips. -/
def seedDiamond_domain (e : QG.Canonical.Background x) (z : Label) (I : Set ℝ) (past future : ℝ) : Set Four :=
  interior {p | Reaches (QG.Canonical.waitMetric e [(z,0)] 0) I (past,0) p ∧
    Reaches (QG.Canonical.waitMetric e [(z,0)] 0) I p (future,0)}

/-- The causal tests on the original singleton consumed by the diamond
constructor. Both equatorial arrivals, the upper face and the equatorial
frontier use the same tips, slab, marked sphere and chart. -/
structure SeedDiamondCausalTests (e : QG.Canonical.Background x) (z : Label) (I : Set ℝ)
    (past future b rim : ℝ) (q : QuotientPoint → QuotientPoint) : Prop where
  arrivals : ∀ p ∈ QG.Canonical.Null.rimSphere b,
    QG.Canonical.Null.nullBoundary (QG.Canonical.waitMetric e [(z,0)] 0) I (past,0) p ∧
      QG.Canonical.Null.nullBoundary (QG.Canonical.waitMetric e [(z,0)] 0) I p (future,0)
  face : ∀ r ∈ Ioc 0 rim, ∀ n : Space3, ‖n‖ = 1 →
    QG.Canonical.Null.nullBoundary (QG.Canonical.waitMetric e [(z,0)] 0) I (radialMap q (0,r) n) (future,0)
  outward : ∀ n : Space3, ‖n‖ = 1 → (0,b • n) ∈ frontier (seedDiamond_domain e z I past future)

/-- The actual affine parameter is the primitive of the mixed coefficient
on the marked incoming ray. -/
private theorem seedDiamond_integralClock {U S : Set ℝ} (hS : IsOpen S) (hConv : Convex ℝ S)
    (hU₀ : 0 ∈ U) {rim : ℝ} (hRim : 0 < rim) (hArc : Icc 0 rim ⊆ S)
    {K : QuotientPoint → ℝ} (hK : ContDiffOn ℝ ∞ K (U ×ˢ S))
    (hPos : ∀ a ∈ U ×ˢ S, 0 < K a) :
    let affine (r : ℝ) := ∫ s in 0..r, K (0,s)
    0 < affine rim ∧ ContinuousOn affine (Icc 0 rim) ∧
      StrictMonoOn affine (Icc 0 rim) ∧ ∀ r ∈ S, HasDerivAt affine (K (0,r)) r := by
  let affine (r : ℝ) := ∫ s in 0..r, K (0,s)
  have hC : ContinuousOn (fun r : ℝ => K (0,r)) S :=
    hK.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨hU₀,hr⟩)
  have hD (r : ℝ) (hr : r ∈ S) : HasDerivAt affine (K (0,r)) r :=
    primitive_deriv hS hConv.ordConnected hC (hArc ⟨le_rfl,hRim.le⟩) hr
  have hAffC : ContinuousOn affine (Icc 0 rim) :=
    fun r hr => (hD r (hArc hr)).continuousAt.continuousWithinAt
  have hMono : StrictMonoOn affine (Icc 0 rim) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hAffC
    intro r hr
    have hs := hArc (interior_subset hr)
    rw [(hD r hs).deriv]
    exact hPos _ ⟨hU₀,hs⟩
  have hAff₀ : affine 0 = 0 := by simp [affine]
  have hAffPos : 0 < affine rim := by
    have h := hMono ⟨le_rfl,hRim.le⟩ ⟨hRim.le,le_rfl⟩ hRim
    rwa [hAff₀] at h
  exact ⟨hAffPos,hAffC,hMono,hD⟩

/-- Assemble the literal `Canonical.Null.Diamond` from the incoming chart,
its signed Bondi fields and the causal tests in the original singleton. -/
def seedDiamond_ofRaw {e : QG.Canonical.Background x} {z : Label} {I : Set ℝ} {b past future rim : ℝ}
    (hI : IsOpen I) (hSlab : Icc past future ⊆ I) (hPast : past < 0) (hFuture : 0 < future)
    (hb : 0 < b) (hRim : 0 < rim) (hRegular : ∀ t ∈ I, QG.Canonical.Regular e [(z,t)])
    (hCentre : ∀ t ∈ Icc past future, metricPair (QG.Canonical.waitMetric e [(z,0)] 0 (t,0)) (1,0) (1,0) < 0)
    {U S : Set ℝ} (hU : IsOpen U) (hU₀ : 0 ∈ U) (hS : IsOpen S) (hConv : Convex ℝ S)
    (hArc : Icc 0 rim ⊆ S) {q : QuotientPoint → QuotientPoint}
    (hq : ContDiffOn ℝ ∞ q (U ×ˢ S)) (hInjective : InjOn q (U ×ˢ S))
    (hDates : ∀ a ∈ U ×ˢ S, (q a).1 ∈ I)
    (hTip : q (0,0) = (future,0)) (hHit : q (0,rim) = (0,b))
    (F : SeedUpperBondiFields (QG.Canonical.waitMetric e [(z,0)] 0) (QG.Canonical.waitScalar e [(z,0)] 0) q U S)
    (hCausal : SeedDiamondCausalTests e z I past future b rim q) :
    QG.Canonical.Null.Diamond e b z := by
  let P := U ×ˢ (S ∩ Ioi (0 : ℝ))
  let affine (r : ℝ) := ∫ s in 0..r, F.k (0,s)
  have hP : IsOpen P := hU.prod (hS.inter isOpen_Ioi)
  have hSub : P ⊆ U ×ˢ S := fun _ ha => ⟨ha.1,ha.2.1⟩
  have hS₀ : (0 : ℝ) ∈ S := hArc ⟨le_rfl,hRim.le⟩
  have hVertex : QG.Canonical.Null.UpperCone (QG.Canonical.waitMetric e [(z,0)] 0) I b past future rim
      q F.k F.V F.φ P := by
    refine ⟨hCentre,hCausal.arrivals,hCausal.face,?_,hInjective.mono hSub,?_⟩
    · intro a ha
      exact ⟨hDates a (hSub ha),F.orientation a (hSub ha) ha.2.2⟩
    · obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp ((hU.inter hS).mem_nhds ⟨hU₀,hS₀⟩)
      have hNear : Ioo (-δ) δ ⊆ U ∩ S := by
        intro a ha
        apply hBall
        simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using ha
      have hSigned : Ioo (-δ) δ ×ˢ Ioo (-δ) δ ⊆ U ×ˢ S :=
        fun _ ha => ⟨(hNear ha.1).1,(hNear ha.2).2⟩
      refine ⟨δ,hδ,?_,?_,?_⟩
      · intro a ha
        exact ⟨(hNear ha.1).1,⟨(hNear ⟨(neg_lt_zero.mpr hδ).trans ha.2.1,ha.2.2⟩).2,ha.2.1⟩⟩
      · intro m
        exact ⟨(hq.of_le (by simp)).mono hSigned,(F.smooth.1.of_le (by simp)).mono hSigned,
          (F.smooth.2.1.of_le (by simp)).mono hSigned,(F.smooth.2.2.of_le (by simp)).mono hSigned⟩
      · intro u hu
        have huU : u ∈ U := (hNear hu).1
        have hDate := hDates (u,0) ⟨huU,hS₀⟩
        obtain ⟨hRadius,hNeg,hUnit,hk,hv⟩ := F.vertex u huU
        exact ⟨hRadius,hDate,hNeg,hUnit,hk,hv⟩
  obtain ⟨hAffPos,hAffC,hAffMono,hAffD⟩ :=
    seedDiamond_integralClock hS hConv hU₀ hRim hArc F.smooth.1 F.k_pos
  have hLimit : Tendsto (fun r => F.k (0,r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hK0 := (F.vertex 0 hU₀).2.2.2.1
    have hC : ContinuousAt (fun r : ℝ => F.k (0,r)) 0 :=
      (F.smooth.1.contDiffAt ((hU.prod hS).mem_nhds
        (show ((0,0) : QuotientPoint) ∈ U ×ˢ S from ⟨hU₀,hS₀⟩))).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    have ht : Tendsto (fun r : ℝ => F.k (0,r)) (𝓝 0) (𝓝 (F.k (0,0))) := hC
    exact hK0 ▸ ht.mono_left nhdsWithin_le_nhds
  refine {
    future := future
    past := past
    B := affine rim
    rim := rim
    slab := I
    regular := ⟨hI,hSlab,hPast,hFuture,hb,hRim,hAffPos,hRegular⟩
    domain := seedDiamond_domain e z I past future
    diamond := rfl
    q := q
    k := F.k
    V := F.V
    φ := F.φ
    affine := affine
    ends := ⟨by simp [affine],rfl,hTip,hHit⟩
    outward := hCausal.outward
    patch := P
    chart := ?_
    upper := hVertex
    affineClock := ⟨hAffC,hAffMono,hLimit⟩ }
  refine ⟨hP,fun r hr => ⟨hU₀,hArc ⟨hr.1.le,hr.2⟩,hr.1⟩,?_,?_⟩
  · intro m
    exact ⟨(hq.of_le (by simp)).mono hSub,(F.smooth.1.of_le (by simp)).mono hSub,
      (F.smooth.2.2.of_le (by simp)).mono hSub⟩
  · intro a ha
    refine ⟨F.k_pos a (hSub ha),ha.2.2,(F.radialEinstein a (hSub ha) ha.2.2).deriv,?_,
      F.metric a (hSub ha) ha.2.2⟩
    intro h
    have ha' : a = (0,a.2) := Prod.ext h rfl
    rw [ha']
    exact hAffD a.2 ha.2.1

end QG.Scalar.Laboratory
