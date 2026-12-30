import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingRegistered
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimRegularSlab
import QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondAssembly
import QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields
import QG.Scalar.Geometry.Spacetime.HarmonicDevelopments

/-! The registered seed supplies the raw canonical diamond inputs on one regular slab. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private singletonPsi singletonConformal singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The original singleton chart and fields on the symmetric slab
`(-τ,τ)`. The past tip has date `-future`. -/
structure SeedDiamondRawInputs {c : Constants} {x : Realized c} (e : QG.Canonical.Background x)
    (z : Label) (τ b : ℝ) where
  future : ℝ
  rim : ℝ
  U : Set ℝ
  S : Set ℝ
  q : QuotientPoint → QuotientPoint
  future_mem : future ∈ Ioo 0 τ
  radius_pos : 0 < b
  rim_pos : 0 < rim
  areal_rim : rim = singletonPsi e z (0,b)^2 * b
  regular : ∀ t ∈ Ioo (-τ) τ, QG.Canonical.Regular e [(z,t)]
  centre : ∀ t ∈ Ioo (-τ) τ,
    metricPair (QG.Canonical.waitMetric e [(z,0)] 0 (t,0)) (1,0) (1,0) < 0
  open_u : IsOpen U
  zero_u : 0 ∈ U
  open_s : IsOpen S
  convex_s : Convex ℝ S
  arc : Icc 0 rim ⊆ S
  smooth : ContDiffOn ℝ ∞ q (U ×ˢ S)
  injective : InjOn q (U ×ˢ S)
  date : ∀ a ∈ U ×ˢ S, (q a).1 ∈ Ioo (-τ) τ
  tip : q (0,0) = (future,0)
  equator : q (0,rim) = (0,b)
  ray : ∀ a ∈ U ×ˢ S,
    let v := seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
    0 < v (q a) ∧ ∃ d > 0,
      HasDerivAt (fun r => q (a.1,r)) (-d,v (q a)*d) a.2
  fields : SeedUpperBondiFields (QG.Canonical.waitMetric e [(z,0)] 0)
    (QG.Canonical.waitScalar e [(z,0)] 0) q U S

namespace SeedDiamondRawInputs

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- The whole closed interval between the original tips lies in the open regular slab. -/
theorem tips_subset (D : SeedDiamondRawInputs e z τ b) :
    Icc (-D.future) D.future ⊆ Ioo (-τ) τ :=
  fun _ ht => ⟨(neg_lt_neg D.future_mem.2).trans_le ht.1,ht.2.trans_lt D.future_mem.2⟩

/-- Supply the causal tests to build the literal canonical diamond. -/
def toDiamond (D : SeedDiamondRawInputs e z τ b)
    (hCausal : SeedDiamondCausalTests e z (Ioo (-τ) τ) (-D.future) D.future b D.rim D.q) :
    QG.Canonical.Null.Diamond e b z :=
  seedDiamond_ofRaw isOpen_Ioo D.tips_subset (neg_lt_zero.mpr D.future_mem.1) D.future_mem.1
    D.radius_pos D.rim_pos D.regular (fun t ht => D.centre t (D.tips_subset ht))
    D.open_u D.zero_u D.open_s D.convex_s D.arc D.smooth D.injective
    D.date D.tip D.equator D.fields hCausal

end SeedDiamondRawInputs

/-- At fixed shape and prescribed positive `τ`, seeds of sufficiently small
strength and positive marked radius sufficiently near zero admit the full
original signed chart and Bondi fields on the regular slab `(-τ,τ)`. -/
theorem seedRegistered_eventually_rawInputs {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ w : Param × ℝ in 𝓝 ((0,shape),0), 0 < w.2 →
      Nonempty (SeedDiamondRawInputs e (seedLabel c χ w.1) τ w.2) := by
  let J := Ioo (-τ) τ
  let ψ := seedIncoming_signedPsi e χ
  let α := seedIncoming_signedLapse e χ
  let β := seedIncoming_signedShift e χ
  obtain ⟨O,hO,hOrigin,hψ,hα,hβ,hψPos,hαPos,hβZero⟩ :=
    seedIncoming_registeredProfiles e G hFlow hLift χ shape
  let O' := O ∩ (fun a : Param × ℝ × ℝ => a.2.1) ⁻¹' J
  have hO' : IsOpen O' := hO.inter (isOpen_Ioo.preimage continuous_snd.fst)
  have hOrigin' : ((0,shape),0,0) ∈ O' := ⟨hOrigin,neg_lt_zero.mpr hτ,hτ⟩
  have hTube := seedIncoming_rawTube hO' hOrigin' ψ α β
    (hψ.mono inter_subset_left) (hα.mono inter_subset_left) (hβ.mono inter_subset_left)
    (fun _ ha => hψPos _ ha.1) (fun _ ha => hαPos _ ha.1) hβZero
  let reparam (w : Param × ℝ) := (rimStrengthToAmplitude c w.1,w.2)
  have hReparam : Continuous reparam := by
    unfold reparam rimStrengthToAmplitude
    fun_prop
  have hReparam0 : reparam ((0,shape),0) = ((0,shape),0) := by
    simp [reparam,rimStrengthToAmplitude]
  have hTube' := (hReparam0 ▸ hReparam.continuousAt.tendsto).eventually hTube
  have hReg := (continuous_fst.continuousAt :
    ContinuousAt (Prod.fst : Param × ℝ → Param) ((0,shape),0)).tendsto.eventually
    (rimSeed_eventually_regularSlab e χ shape hτ)
  filter_upwards [hTube',hReg] with w hwTube hwReg
  intro hb
  let z := seedLabel c χ w.1
  let Ψ := singletonPsi e z
  let N := singletonLapse e z
  let V := singletonShift e z
  let g := QG.Canonical.waitMetric e [(z,0)] 0
  let f := QG.Canonical.waitScalar e [(z,0)] 0
  let fAxis (a : QuotientPoint) := f (a.1,radialPoint a.2)
  have hRegJ : ∀ t ∈ J, QG.Canonical.Regular e [(z,t)] :=
    fun t ht => hwReg t (Ioo_subset_Icc_self ht)
  obtain ⟨hΨ,hN,hV,hFAxis,hG,hF,hPos,hSpher,hCentre,hField⟩ :=
    seedRaw_regularFields (e := e) hχ (seedLabel_spec c χ w.1) hRegJ
  have hPsiEq (a : QuotientPoint) : ψ ((reparam w).1,a.1,a.2) = Ψ a := by
    rcases a with ⟨t,r⟩
    unfold ψ Ψ reparam z seedIncoming_signedPsi seedIncoming_signedConformal
      singletonPsi singletonConformal
    rw [seedIncoming_signedAux_strength]
  have hAlphaEq (a : QuotientPoint) : α ((reparam w).1,a.1,a.2) = N a := by
    rcases a with ⟨t,r⟩
    unfold α N reparam z seedIncoming_signedLapse singletonLapse
    rw [seedIncoming_signedAux_strength]
  have hBetaEq (a : QuotientPoint) : β ((reparam w).1,a.1,a.2) = V a := by
    rcases a with ⟨t,r⟩
    unfold β V reparam z seedIncoming_signedShift singletonShift
    rw [seedIncoming_signedAux_strength]
  obtain ⟨tip,htip,rim,hrim,hArealRim,U,S₀,hU,hU₀,hS₀,hArc₀,T,q,
    _,hT₀,hAxis,hq,hInj,hEquator,hChart⟩ := hwTube hb
  obtain ⟨l,hl,r,hr,hSubR⟩ := seedUpper_signedInterval hS₀ hrim hArc₀
  let S := Ioo l r
  have hArc : Icc 0 rim ⊆ S := fun _ ha => ⟨hl.trans_le ha.1,ha.2.trans_lt hr⟩
  have hSub : U ×ˢ S ⊆ U ×ˢ S₀ := fun _ ha => ⟨ha.1,hSubR ha.2⟩
  have hZero : (0 : ℝ) ∈ S := hArc ⟨le_rfl,hrim.le⟩
  have hTip : q (0,0) = (tip,0) := hT₀ ▸ (hAxis 0 hU₀).1
  have hDates (a : QuotientPoint) (ha : a ∈ U ×ˢ S) : (q a).1 ∈ J :=
    (hChart a (hSub ha)).1.2
  have hTipMem : tip ∈ Ioo 0 τ := by
    have h := hDates (0,0) ⟨hU₀,hZero⟩
    rw [hTip] at h
    exact ⟨htip,h.2⟩
  let v := seedUpper_speed Ψ N V
  have hRayData (a : QuotientPoint) (ha : a ∈ U ×ˢ S) :
      0 < v (q a) ∧ Ψ (q a)^2 * (q a).2 = a.2 ∧ (0 < a.2 → 0 < (q a).2) ∧
        ∃ d > 0, HasDerivAt (fun r => q (a.1,r)) (-d,v (q a)*d) a.2 := by
    have h := (hChart a (hSub ha)).2
    simpa only [v,seedUpper_speed,hPsiEq (q a),hAlphaEq (q a),hBetaEq (q a)] using h
  let A := J ×ˢ (univ : Set Space3)
  let Oaxis := J ×ˢ (univ : Set ℝ)
  have hA : IsOpen A := isOpen_Ioo.prod isOpen_univ
  have hOaxis : IsOpen Oaxis := isOpen_Ioo.prod isOpen_univ
  have hG₂ : ContDiffOn ℝ 2 g A :=
    contDiffOn_metric_of_entries hA (fun i j => (hG i j).of_le (by simp))
  have hClock (u : ℝ) (hu : u ∈ U) : HasDerivAt T (-(N (T u,0))⁻¹) u := by
    simpa only [hAlphaEq (T u,0)] using (hAxis u hu).2.2
  obtain ⟨F⟩ := seedUpper_bondiFields (c := c) (g := g) (f := f)
    hU (S := S) isOpen_Ioo (convex_Ioo _ _) hZero (hq.mono hSub)
    hOaxis (fun a ha => ⟨hDates a ha,mem_univ _⟩)
    (ψ := Ψ) (α := N) (β := V) (fAxis := fAxis) hΨ hN hV hFAxis
    (fun a ha => (hPos a ha).1) (fun a ha => (hPos a ha).2)
    (fun a ha => (hRayData a ha).2.1) (fun a ha => (hRayData a ha).2.2.1)
    (fun a ha => (hRayData a ha).1) (fun a ha => (hRayData a ha).2.2.2)
    (fun u hu => (hAxis u hu).1) hClock (fun t ht => hCentre t ht.1)
    hA hG₂ (fun a ha => (hField a ha).1)
    (fun a ha => (hF.contDiffAt (hA.mem_nhds ha)).differentiableAt (by simp))
    (fun a ha => (hField a ha).2)
    (fun a ha hr' n hn => ⟨⟨ha.1,mem_univ _⟩,hSpher a ha hr' n hn⟩)
  refine ⟨{
    future := tip
    rim := rim
    U := U
    S := S
    q := q
    future_mem := hTipMem
    radius_pos := hb
    rim_pos := hrim
    areal_rim := ?_
    regular := hRegJ
    centre := ?_
    open_u := hU
    zero_u := hU₀
    open_s := isOpen_Ioo
    convex_s := convex_Ioo _ _
    arc := hArc
    smooth := hq.mono hSub
    injective := hInj.mono hSub
    date := hDates
    tip := hTip
    equator := hEquator
    ray := fun a ha => ⟨(hRayData a ha).1,(hRayData a ha).2.2.2⟩
    fields := F }⟩
  · change rim = ψ ((reparam w).1,0,w.2)^2 * w.2 at hArealRim
    rw [hPsiEq (0,w.2)] at hArealRim
    exact hArealRim
  · intro t ht
    rw [(hCentre t ht).2]
    exact neg_lt_zero.mpr (sq_pos_of_pos (hPos (t,0) ⟨ht,mem_univ _⟩).2)

end QG.Scalar.Laboratory
