import QG.Scalar.Measurements.Stations.Optics.StationOpticalData
import QG.Scalar.Measurements.Stations.Optics.StationOpticalBand
import QG.Scalar.Measurements.Stations.Waves.StationSwitched
import QG.Scalar.Measurements.Stations.Waves.StationWaveWard
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeReading

/-! Identification of the analytic station band with the physical wave chart. -/

noncomputable section

open Set Filter Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

/-- The physical coefficients and odd reading agree with the analytic band at
the same conformal coordinates. -/
theorem StationOpticalPair.chart {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b d τ ε cap : ℝ} {p : Param}
    {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ p} (A : StationOpticalPair B d ε cap O F)
    {θ : Param} (hθ : θ ∈ closedBall p B.r) {C : ℝ}
    {I : Band} {y : ℝ} (patch : StationCellPatch b y B.r I)
    {Z : StationCellCore} (hZ : Z.optical B I F)
    {u v : QuotientPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (stationOpticalSquare ε))
    (hv : ContDiffOn ℝ ∞ v (stationOpticalSquare ε))
    (hUV : stationOpticalEquation e (B.z θ) ε (fun a => F (θ,a)) u v)
    {G r : ℝ} (hControl : StationWaveControl b (-b) G 9 u v) (hr : r ∈ Ico 0 b)
    (V : Inverse modes (B.D θ) true C)
    {W : Label → ModeIndex → QuotientPoint → ℝ} {X : ℝ → ℝ}
    (hV : StationWaveReading V (stationWaveFace b X W))
    (hX : ∀ s ∈ Icc 0 b, X ((B.D θ).affine
      (stationOpticalRadius e (B.z θ) (fun a => F (θ,a)) (b-s,s))) = s) :
    let X₀ := Z.conformal c.G b θ
    G⁻¹ ≤ X₀ I.A → X₀ I.B ≤ r →
      StationWaveChart Z (stationCellParam c.G b (θ,0,0)) I X₀ b (-d) (-b) r G u v ∧
      StationOddReading V I (stationWaveFace b X₀ W) := by
  intro X₀ hLow hHigh
  have hb : 0 < b := patch.positive
  have hd : 0 < d := hb.trans A.lengths.1
  have hWidth : b+d < ε := by linarith only [A.lengths.1,A.lengths.2]
  have hb' : b < ε := by linarith only [hd,hWidth]
  have hBefore : -ε < -d := by linarith only [hb,hWidth]
  have hSquare (q : QuotientPoint) (hDate : -d ≤ q.1) (hSum : q.1+q.2 ≤ b)
      (hRad : 0 ≤ q.2) : q ∈ stationOpticalSquare ε := by
    have hDateUpper : q.1 ≤ b := by linarith only [hSum,hRad]
    have hRadUpper : q.2 ≤ b+d := by linarith only [hSum,hDate]
    exact ⟨⟨hBefore.trans_le hDate,hDateUpper.trans_lt hb'⟩,
      ⟨(neg_lt_zero.mpr A.patch.width).trans_le hRad,hRadUpper.trans_lt hWidth⟩⟩
  have hθV := B.covers hθ
  obtain ⟨S⟩ := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ hθV] at S
  obtain ⟨hAffine,hFields⟩ := hZ θ hθ
  have hAB : I.A ≤ I.B := by
    change I.center - I.width ≤ I.center + I.width
    linarith only [I.inside.1]
  have hLowerPos : 0 < X₀ I.A := (hAffine I.A (left_mem_Icc.mpr hAB)).1.1
  have hUpperLt : X₀ I.B < b := (hAffine I.B (right_mem_Icc.mpr hAB)).1.2
  refine ⟨{
    times := ⟨neg_lt_neg A.lengths.1,neg_lt_zero.mpr hb,hr.1,hr.2⟩
    layer := ⟨hLow,hHigh⟩
    patch := ⟨stationOpticalSquare ε,isOpen_Ioo.prod isOpen_Ioo,hSquare,hu,hv⟩
    control := hControl
    matchFace := ?_ },?_⟩
  · intro s hs
    exact S.matchFace (p := stationCellParam c.G b (θ,0,0)) ⟨hb,hb'⟩ hUV
      ⟨hLowerPos.trans hs.1,hs.2.trans hUpperLt⟩ (hFields s hs)
  · have hBandLeft : 0 ≤ I.A := (sub_pos.mpr I.inside.2).le
    have hBandRight : I.B ≤ (B.D θ).B := patch.top.trans (B.rim_lower hθV).le
    refine (hV.band hBandLeft hBandRight).congr ?_
    intro w m _ s hs
    obtain ⟨hXs,hCoord⟩ := hAffine s (Ioo_subset_Icc_self hs)
    change (B.D θ).affine
      (stationOpticalRadius e (B.z θ) (fun a => F (θ,a)) (b-X₀ s,X₀ s)) = s at hCoord
    have hEq : X s = X₀ s := by
      simpa only [hCoord] using hX (X₀ s) (Ioo_subset_Icc_self hXs)
    simp only [stationWaveFace,hEq]

end QG.Scalar.Measurements.Stations
