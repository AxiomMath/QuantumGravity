import QG.Scalar.Measurements.Stations.Optics.StationOpticalData
import QG.Scalar.Measurements.Stations.Optics.StationOpticalBox

/-! Uniform areal-radius derivative bounds on the registered optical rays. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private singletonPsi from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

/-- Joint optical smoothness turns positive radial derivatives into two
uniform bounds on the product of the closed seed box and the closed ray. -/
theorem StationOpticalDomain.radialBounds {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ ε : ℝ} {p : Param} {O : Set Param}
    {F : Param × QuotientPoint → QuotientPoint}
    (A : StationOpticalDomain e χ τ ε O F) (B : SeedBox e hχ b τ p)
    (covers : closedBall p B.r ⊆ O) (hbε : b < ε)
    (hRay : ∀ θ ∈ closedBall p B.r,
      let R := fun s => stationOpticalRadius e (B.z θ) (fun a => F (θ,a)) (b-s,s)
      ∀ s ∈ Icc 0 b, 0 < deriv R s) :
    ∃ l > (0:ℝ), ∃ L > (0:ℝ), ∀ θ ∈ closedBall p B.r,
      let R := fun s => stationOpticalRadius e (B.z θ) (fun a => F (θ,a)) (b-s,s)
      ∀ s ∈ Icc 0 b, DifferentiableAt ℝ R s ∧ l ≤ deriv R s ∧ deriv R s ≤ L := by
  let W := O ∩ B.V
  let I := Ioo (b - ε) ε
  let K := closedBall p B.r ×ˢ Icc 0 b
  let site (q : Param × ℝ) : Param × QuotientPoint := (q.1,(b-q.2,q.2))
  let jointRadius (q : Param × QuotientPoint) :=
    (singletonPsi e (B.z q.1) (F q))^2 * (F q).2
  let radius := jointRadius ∘ site
  let slope := seedFibreDerivative radius
  have hb : 0 < b := B.spans.1
  have hW : IsOpen W := A.opened.inter B.opened
  have hSub : W ×ˢ stationOpticalSquare ε ⊆ O ×ˢ stationOpticalSquare ε :=
    fun _ hq => ⟨hq.1.1, hq.2⟩
  have hPsi : ContDiffOn ℝ ∞ (fun q => singletonPsi e (B.z q.1) (F q))
      (W ×ˢ stationOpticalSquare ε) :=
    (A.conformal.mono hSub).congr (fun q hq => by rw [B.label q.1 hq.1.2])
  have hSite : ContDiff ℝ ∞ site := by unfold site; fun_prop
  have hSiteMaps : MapsTo site (W ×ˢ I) (W ×ˢ stationOpticalSquare ε) := by
    intro q hq
    have hLower : b - ε < q.2 := hq.2.1
    have hUpper : q.2 < ε := hq.2.2
    refine ⟨hq.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [site] <;> linarith
  have hJoint : ContDiffOn ℝ ∞ jointRadius (W ×ˢ stationOpticalSquare ε) := by
    unfold jointRadius
    exact (hPsi.pow 2).mul (A.smooth.mono hSub).snd
  have hRadius : ContDiffOn ℝ ∞ radius (W ×ˢ I) :=
    hJoint.comp hSite.contDiffOn hSiteMaps
  have hKSub : K ⊆ W ×ˢ I := by
    intro q hq
    have hLower : 0 ≤ q.2 := hq.2.1
    exact ⟨⟨covers hq.1, B.covers hq.1⟩,
      ⟨by linarith only [hbε, hLower], hq.2.2.trans_lt hbε⟩⟩
  have hSlope : ContinuousOn slope K :=
    ((seedFibreDerivative_smooth hW isOpen_Ioo hRadius).continuousOn).mono hKSub
  have hDerivative (q : Param × ℝ) (hq : q ∈ K) :
      HasDerivAt (fun s => radius (q.1,s)) (slope q) q.2 :=
    ((hRadius.contDiffAt ((hW.prod isOpen_Ioo).mem_nhds (hKSub hq))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
  have hPositive (q : Param × ℝ) (hq : q ∈ K) : 0 < slope q :=
    (hDerivative q hq).deriv ▸ hRay q.1 hq.1 q.2 hq.2
  have hCompact : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hNonempty : K.Nonempty := ⟨(p,0), mem_closedBall_self B.positive.1.le, le_rfl, hb.le⟩
  obtain ⟨q₀, hq₀, hMin⟩ := hCompact.exists_isMinOn hNonempty hSlope
  obtain ⟨q₁, hq₁, hMax⟩ := hCompact.exists_isMaxOn hNonempty hSlope
  refine ⟨slope q₀, hPositive q₀ hq₀, slope q₁, hPositive q₁ hq₁, ?_⟩
  intro θ hθ R s hs
  have hq : (θ,s) ∈ K := ⟨hθ,hs⟩
  have hD := hDerivative (θ,s) hq
  refine ⟨hD.differentiableAt, ?_⟩
  change slope q₀ ≤ deriv (fun t => radius (θ,t)) s ∧
    deriv (fun t => radius (θ,t)) s ≤ slope q₁
  rw [hD.deriv]
  exact ⟨hMin hq, hMax hq⟩

theorem StationOpticalPair.radialBounds {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b d τ ε cap : ℝ} {p : Param} {O : Set Param}
    {F : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ p} (A : StationOpticalPair B d ε cap O F)
    (hRay : ∀ θ ∈ closedBall p B.r,
      let R := fun s => stationOpticalRadius e (B.z θ) (fun a => F (θ,a)) (b-s,s)
      ∀ s ∈ Icc 0 b, 0 < deriv R s) :
    ∃ l > (0:ℝ), ∃ L > (0:ℝ), ∀ θ ∈ closedBall p B.r,
      let R := fun s => stationOpticalRadius e (B.z θ) (fun a => F (θ,a)) (b-s,s)
      ∀ s ∈ Icc 0 b, DifferentiableAt ℝ R s ∧ l ≤ deriv R s ∧ deriv R s ≤ L :=
  A.patch.radialBounds B A.covers
    (by linarith only [B.spans.1,A.lengths.1,A.lengths.2]) hRay

end QG.Scalar.Measurements.Stations
