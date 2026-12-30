import QG.Scalar.Measurements.Stations.Optics.StationRankBoxes
import QG.Scalar.Measurements.Stations.Optics.StationOpticalControl

/-! Smooth optical data and common coefficient controls for a registered rank box. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}

private theorem stationRankBox_memSquare (R : StationRankBox D B) (hb : 0 < b)
    (q : QuotientPoint) (ht : 0 ≤ q.1) (hc : q.1+q.2 ≤ b) (hr : 0 ≤ q.2) :
    q ∈ stationOpticalSquare D.ε := by
  have hw := R.width
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- All three fixed-member coefficients are smooth on the optical square. -/
theorem StationRankBox.patch (R : StationRankBox D B) (hb : 0 < b)
    (hθ : θ ∈ closedBall p B.r) :
    ∃ Ω : Set QuotientPoint, IsOpen Ω ∧
      (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 ≤ q.2 → q ∈ Ω) ∧
      ContDiffOn ℝ ∞ (D.bondi θ b) Ω ∧
      ContDiffOn ℝ ∞ (fun q => R.u (θ,q)) Ω ∧ ContDiffOn ℝ ∞ (fun q => R.v (θ,q)) Ω := by
  let Ω := stationOpticalSquare D.ε
  have hDO : θ ∈ D.O := (R.covered θ hθ).1
  have hBox : θ ∈ D.O ∩ B.V := ⟨hDO, B.covers hθ⟩
  have hSlice : ContDiffOn ℝ ∞ (fun q : QuotientPoint => (θ,q)) Ω :=
    contDiffOn_const.prodMk contDiffOn_id
  have hMap : MapsTo (fun q : QuotientPoint => (θ,q)) Ω (D.O ×ˢ Ω) :=
    fun _ hq => ⟨hDO, hq⟩
  have hBoxMap : MapsTo (fun q : QuotientPoint => (θ,q)) Ω ((D.O ∩ B.V) ×ˢ Ω) :=
    fun _ hq => ⟨hBox, hq⟩
  obtain ⟨A, hClockEq, _, hRadiusEq⟩ := D.slice θ hDO
  have hRadius : ContDiffOn ℝ ∞
      (stationOpticalRadius e (seedLabel c χ θ) (fun q => D.F (θ,q))) Ω :=
    ((D.patch.conformal.comp hSlice hMap).pow 2).mul (D.patch.smooth.comp hSlice hMap).snd
  have hClock : ContDiffOn ℝ ∞ (fun q : QuotientPoint => A.K (q.1+q.2) - A.K b) Ω := by
    intro q hq
    have hSum : ContDiffAt ℝ ∞ (fun q : QuotientPoint => q.1+q.2) q :=
      contDiffAt_fst.add contDiffAt_snd
    exact (((A.speed q hq).1.comp q hSum).sub contDiffAt_const).contDiffWithinAt
  refine ⟨Ω, isOpen_Ioo.prod isOpen_Ioo, stationRankBox_memSquare R hb, ?_,
    R.angular.comp hSlice hBoxMap, R.mass.comp hSlice hBoxMap⟩
  refine (hClock.prodMk hRadius).congr fun q _ => ?_
  rw [hClockEq, hRadiusEq]
  rfl

/-- Compactness gives one coefficient bound for the whole registered box. -/
theorem StationRankBox.control (R : StationRankBox D B) (hb : 0 < b) (n : ℕ) :
    ∃ M ≥ (1:ℝ), ∀ C ≥ M, ∀ θ ∈ closedBall p B.r, ∀ i ≤ n,
      StationWaveControl b 0 C i (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) := by
  let O := (D.O ∩ B.V) ×ˢ stationOpticalSquare D.ε
  have ho : IsOpen O := (D.patch.opened.inter B.opened).prod (isOpen_Ioo.prod isOpen_Ioo)
  have hIn (θ : Param) (hθ : θ ∈ closedBall p B.r) (q : QuotientPoint)
      (ht : 0 ≤ q.1) (hc : q.1+q.2 ≤ b) (hr : 0 ≤ q.2) : (θ,q) ∈ O :=
    ⟨⟨(R.covered θ hθ).1, B.covers hθ⟩, stationRankBox_memSquare R hb q ht hc hr⟩
  obtain ⟨M, hM, hControl⟩ := stationOpticalControl ho (isCompact_closedBall p B.r)
    hb.le hIn R.angular R.mass R.positive n
  exact ⟨M, hM, fun C hC θ hθ i hi => hControl C hC θ hθ le_rfl le_rfl i hi⟩

end QG.Scalar.Measurements.Stations
