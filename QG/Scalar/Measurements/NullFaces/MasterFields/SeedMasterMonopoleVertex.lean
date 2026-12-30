import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMove
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisMetric
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAxisScalar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopoleReduced
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopoleOrbit
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowProjection

/-! Vertex regularity and the integration constant of the actual monopole. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG monopoleD monopoleS monopoleD₁ from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The monopole has a smooth orbit coefficient and a quadratically
vanishing master field at each vertex with nonzero scalar time derivative.
The same extensions make its radial defect tend to zero. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterMonopoleVertex
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex), j.degree = 0 →
      ∀ {U I : Set ℝ}, IsOpen U → IsOpen I → Convex ℝ I → 0 ∈ I →
        U ×ˢ I ⊆ P.U ×ˢ P.S → (∀ q ∈ U ×ˢ I, angularSliceDeriv P.fields.φ q ≠ 0) →
        let v := movePoints D.g D.field (A-R) V.ξ
        let ψ := seedMasterReadScalar D H j v.2
        let w := seedMasterReadClock D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let Z (q : QuotientPoint) := q.2 * ψ q
        let n := seedMasterMonopoleMomentum P ψ ℓ w
        let g := monopoleG P
        let t (q : QuotientPoint) := n q / (g q)^2
        let T (q : QuotientPoint) := Z q - g q * t q
        (∃ a b : QuotientPoint → ℝ,
          ContDiffOn ℝ ∞ a (U ×ˢ I) ∧ ContDiffOn ℝ ∞ b (U ×ˢ I) ∧
          ∀ q ∈ U ×ˢ (I ∩ Ioi 0), t q = a q ∧ T q = q.2^2 * b q) ∧
        ∀ u ∈ U, Tendsto (fun r => seedMasterMonopoleDefect P Z n ℓ (u,r))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro D J R A hR hA V H j hj U I hU hI hc h0 hSub hφ v ψ w ℓ Z n g t T
  let φu := angularSliceDeriv P.fields.φ
  let φr := radialSliceDeriv P.fields.φ
  let S := monopoleS P
  let ψ₀ (q : QuotientPoint) := readScalar H j (fun a => V.E (q,a))
  have hOpen := P.open_u.prod P.open_s
  have hPositive : IsOpen (U ×ˢ (I ∩ Ioi 0)) := hU.prod (hI.inter isOpen_Ioi)
  have hPhys (q : QuotientPoint) (hq : q ∈ U ×ˢ (I ∩ Ioi 0)) : q ∈ D.patch :=
    ⟨(hSub ⟨hq.1,hq.2.1⟩).1,(hSub ⟨hq.1,hq.2.1⟩).2,hq.2.2⟩
  have hAxisAt (u : ℝ) (hu : u ∈ U) : (u,0) ∈ P.U ×ˢ P.S :=
    hSub (show (u,0) ∈ U ×ˢ I from ⟨hu,h0⟩)
  have hRight (u : ℝ) (hu : u ∈ U) : ∀ᶠ r in 𝓝[>] (0 : ℝ), (u,r) ∈ U ×ˢ (I ∩ Ioi 0) := by
    have hI₀ : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ I := hI.mem_nhds h0
    have hPos₀ : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    exact ((hI₀.filter_mono nhdsWithin_le_nhds).and hPos₀).mono fun _ h => ⟨hu,h⟩
  obtain ⟨hψ₀,hψEq⟩ := P.seedMaster_scalarExtension hχ hz (ψ := v.2) V.scalarSmooth V.scalar H j
  obtain ⟨_,_,L,C,_,_,hMetricSmooth,hMetric⟩ :=
    P.seedMaster_axisMetric hχ hz (v := v.1) V.metricSmooth V.metric H j
  obtain ⟨d,hd,hV⟩ := P.seedMaster_axisSpeed hχ hz
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hOpen P.fields.smooth.2.2
  have hgSmooth : ContDiffOn ℝ ∞ g (P.U ×ˢ P.S) := contDiffOn_snd.mul hφu
  have hS : ContDiffOn ℝ ∞ S (P.U ×ˢ P.S) :=
    (seedUpper_sliceSmooth hOpen P.fields.smooth.1).1.div P.fields.smooth.1
      (fun q hq => (P.fields.k_pos q hq).ne')
  let ℓ₀ (q : QuotientPoint) := q.2^2 * L q
  let V₀ (q : QuotientPoint) := q.2 * d q
  let w₀ (q : QuotientPoint) := q.2^3 * C q - V₀ q * ℓ₀ q
  let n₀ (q : QuotientPoint) :=
    (2 * g q - V₀ q * φr q) * (q.2 * ψ₀ q) - (2 / c.gamma) * (w₀ q - V₀ q * ℓ₀ q)
  have hLEq (q : QuotientPoint) (hq : q ∈ D.patch) : ℓ q = ℓ₀ q :=
    (hMetric q hq).2.2.1
  have hVEq (q : QuotientPoint) (hq : q ∈ D.patch) : P.fields.V q = V₀ q := hV q hq
  have hScalarEq (q : QuotientPoint) (hq : q ∈ D.patch) : ψ q = ψ₀ q := hψEq hq
  have hWEq (q : QuotientPoint) (hq : q ∈ D.patch) : w q = w₀ q := by
    have hw := (hMetric q hq).2.2.2.1
    change w q = q.2^3 * C q - P.fields.V q * ℓ q at hw
    rw [hLEq q hq,hVEq q hq] at hw
    exact hw
  have hnEq (q : QuotientPoint) (hq : q ∈ D.patch) : n q = n₀ q := by
    change (2 * g q - P.fields.V q * φr q) * (q.2 * ψ q) -
      (2 / c.gamma) * (w q - P.fields.V q * ℓ q) = _
    rw [hWEq q hq,hLEq q hq,hVEq q hq,hScalarEq q hq]
  have hLC (u : ℝ) (hu : u ∈ U) : ContinuousAt ℓ₀ (u,0) :=
    (continuous_snd.continuousAt.pow 2).mul
      (hMetricSmooth u (hAxisAt u hu).1).2.2.1.continuousAt
  have hVC (u : ℝ) (hu : u ∈ U) : ContinuousAt V₀ (u,0) :=
    continuous_snd.continuousAt.mul (hd u (hAxisAt u hu).1).1.continuousAt
  have hLine (u : ℝ) : ContinuousAt (fun r : ℝ => (u,r)) 0 :=
    continuous_const.prodMk continuous_id |>.continuousAt
  have hNLim (u : ℝ) (hu : u ∈ U) : Tendsto (fun r => n (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hNear := hOpen.mem_nhds (hAxisAt u hu)
    have hwC : ContinuousAt w₀ (u,0) :=
      ((continuous_snd.continuousAt.pow 3).mul
        (hMetricSmooth u (hAxisAt u hu).1).2.2.2.1.continuousAt).sub ((hVC u hu).mul (hLC u hu))
    have hnC : ContinuousAt n₀ (u,0) :=
      (((hgSmooth.continuousOn.continuousAt hNear).const_mul 2).sub
        ((hVC u hu).mul (hφr.continuousOn.continuousAt hNear))).mul
        (continuous_snd.continuousAt.mul (hψ₀.continuousOn.continuousAt hNear)) |>.sub
        ((hwC.sub ((hVC u hu).mul (hLC u hu))).const_mul (2 / c.gamma))
    have hZero : n₀ (u,0) = 0 := by simp [n₀,w₀,V₀]
    have hLim := (hnC.comp (hLine u)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    change Tendsto (fun r => n₀ (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 (n₀ (u,0))) at hLim
    rw [hZero] at hLim
    exact hLim.congr' ((hRight u hu).mono fun r hr => (hnEq (u,r) (hPhys _ hr)).symm)
  have hN (q : QuotientPoint) (hq : q ∈ U ×ˢ (I ∩ Ioi 0)) :
      HasDerivAt (fun r => n (q.1,r)) (2 * g q * radialSliceDeriv Z q) q.2 := by
    have hRows := P.signedGreen_seedMasterMonopoleReduced hχ hz hR hA V.gauge V.bondi (hPhys q hq) H j hj
    exact (seedUpper_sliceR (hRows.2.1.differentiableAt two_ne_zero)).congr_deriv hRows.2.2.2.2.2
  have hFactors (q : QuotientPoint) (hq : q ∈ U ×ˢ (I ∩ Ioi 0)) :
      g q = q.2^1 * φu q ∧ Z q = q.2^1 * ψ₀ q := by
    constructor
    · simp [g,monopoleG,φu]
    · simp [Z,hScalarEq q (hPhys q hq)]
  obtain ⟨L₁,b,hL₁,hb,hRad⟩ :=
    seedMaster_lowProjection hU hI hc h0 1 (by decide) φu ψ₀ g Z n
      (hφu.mono hSub) (hψ₀.mono hSub) hφ hFactors hN hNLim
  let a (q : QuotientPoint) := L₁ q / (φu q)^2
  let T₀ (q : QuotientPoint) := q.2^2 * b q
  have ha : ContDiffOn ℝ ∞ a (U ×ˢ I) := hL₁.div ((hφu.mono hSub).pow 2)
    (fun q hq => pow_ne_zero 2 (hφ q hq))
  have hT₀ : ContDiffOn ℝ ∞ T₀ (U ×ˢ I) := (contDiffOn_snd.pow 2).mul hb
  have hRadials (q : QuotientPoint) (hq : q ∈ U ×ˢ (I ∩ Ioi 0)) :
      t q = a q ∧ T q = T₀ q := by
    have hr : 0 < q.2 := hq.2.2
    have hφq := hφ q ⟨hq.1,hq.2.1⟩
    have hgq : g q ≠ 0 := mul_ne_zero hr.ne' hφq
    obtain ⟨hnq,hTq⟩ := hRad q hq
    norm_num only [Nat.mul_one,Nat.reduceAdd] at hnq hTq
    constructor
    · change n q / (g q)^2 = L₁ q / (φu q)^2
      rw [hnq]
      change q.2^2 * L₁ q / (q.2 * φu q)^2 = _
      field_simp [hr.ne',hφq]
    · change Z q - g q * (n q / (g q)^2) = q.2^2 * b q
      rw [show g q * (n q / (g q)^2) = n q / g q by field_simp [hgq]]
      exact hTq
  refine ⟨⟨a,b,ha,hb,hRadials⟩,?_⟩
  let C₀ (q : QuotientPoint) :=
    -(g q)^2 * monopoleD₁ P q - 2 * angularSliceDeriv g q +
      d q * radialSliceDeriv g q + 2 * (S q * g q)
  let F₀ (q : QuotientPoint) := (g q)^2 * (ℓ₀ q - angularSliceDeriv a q - S q * a q) -
    d q * g q * radialSliceDeriv T₀ q - C₀ q * T₀ q
  have hFEq (q : QuotientPoint) (hq : q ∈ U ×ˢ (I ∩ Ioi 0)) :
      seedMasterMonopoleDefect P Z n ℓ q = F₀ q := by
    have hNear : ∀ᶠ p in 𝓝 q, p ∈ U ×ˢ (I ∩ Ioi 0) := hPositive.mem_nhds hq
    have hTa : T =ᶠ[𝓝 q] T₀ := hNear.mono fun p hp => (hRadials p hp).2
    have hta : t =ᶠ[𝓝 q] a := hNear.mono fun p hp => (hRadials p hp).1
    have hu : angularSliceDeriv t q = angularSliceDeriv a q :=
      (hta.comp_tendsto (show Tendsto (fun s : ℝ => (s,q.2)) (𝓝 q.1) (𝓝 q) from
        (continuousAt_id.prodMk continuousAt_const))).deriv_eq
    have hPhysq := hPhys q hq
    have hr : 0 < q.2 := hq.2.2
    have hDq : monopoleD P q = d q := by
      change P.fields.V q / q.2 = d q
      rw [hVEq q hPhysq]
      exact mul_div_cancel_left₀ _ hr.ne'
    have hCq : seedMonopoleC₁ P q = C₀ q := by
      unfold seedMonopoleC₁ C₀
      rw [hDq]
    change (g q)^2 * (ℓ q - angularSliceDeriv t q - S q * t q) -
      monopoleD P q * g q * radialSliceDeriv T q - seedMonopoleC₁ P q * T q = _
    rw [hLEq q hPhysq,hu,(hRadials q hq).1,hDq,seedMasterReduced_radial_congr hTa,hCq,(hRadials q hq).2]
  intro u hu
  have hNear := hOpen.mem_nhds (hAxisAt u hu)
  have hIn := (hU.prod hI).mem_nhds (show (u,0) ∈ U ×ˢ I from ⟨hu,h0⟩)
  have hgC := hgSmooth.continuousOn.continuousAt hNear
  have hSC := hS.continuousOn.continuousAt hNear
  have haC := ha.continuousOn.continuousAt hIn
  have hdC := (hd u (hAxisAt u hu).1).1.continuousAt
  obtain ⟨hgu,hgr⟩ := seedUpper_sliceSmooth hOpen hgSmooth
  have hC₀ : ContinuousAt C₀ (u,0) :=
    (((((hgC.pow 2).neg.mul ((hφr.continuousOn.continuousAt hNear).const_mul (c.gamma / 2))).sub
      ((hgu.continuousOn.continuousAt hNear).const_mul 2)).add
      (hdC.mul (hgr.continuousOn.continuousAt hNear))).add ((hSC.mul hgC).const_mul 2))
  have haU := ((seedUpper_sliceSmooth (hU.prod hI) ha).1.continuousOn.continuousAt hIn)
  have hTr := ((seedUpper_sliceSmooth (hU.prod hI) hT₀).2.continuousOn.continuousAt hIn)
  have hFC : ContinuousAt F₀ (u,0) :=
    (((hgC.pow 2).mul (((hLC u hu).sub haU).sub (hSC.mul haC))).sub
      ((hdC.mul hgC).mul hTr)).sub (hC₀.mul (hT₀.continuousOn.continuousAt hIn))
  have hFZero : F₀ (u,0) = 0 := by simp [F₀,g,monopoleG,T₀]
  have hFLim := (hFC.comp (hLine u)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  change Tendsto (fun r => F₀ (u,r)) (𝓝[>] (0 : ℝ)) (𝓝 (F₀ (u,0))) at hFLim
  rw [hFZero] at hFLim
  exact hFLim.congr' ((hRight u hu).mono fun r hr => (hFEq (u,r) hr).symm)

end QG.Scalar.Laboratory
