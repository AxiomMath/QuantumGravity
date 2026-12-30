import QG.Scalar.Measurements.Stations.Ward.StationWardTimeColumn
import QG.Scalar.Measurements.Stations.Ward.StationWardColumnBound

/-! A bound for the combined signals of the two Green master readings. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

theorem StationRankCone.MasterRead.combined
    {C : StationRankCone D B θ u v H} {f g : Amp}
    {Z W : ModeIndex → QuotientPoint → ℝ}
    (hf : C.MasterRead f Z) (hg : C.MasterRead g W)
    {T : ℝ} (ht : 0 < T) (hb : T < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T b ψ)
    (i : ModeIndex × ℤ) {M : ℝ} (hM : 0 ≤ M)
    (size : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 b →
      ‖stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i.1) i.2 r +
        Complex.I * stationWaveTimeColumn T (fun t => ψ (t,r)) (W i.1) i.2 r‖ ≤ M)
    {y : Lp ℂ 2 (volume : Measure ℝ)} (hy : StationWaveAnnular y) :
    ‖stationWaveSignal T ψ (Z i.1) i.2 y +
      Complex.I * stationWaveSignal T ψ (W i.1) i.2 y‖ ≤ Real.sqrt b * M * ‖y‖ := by
  obtain ⟨X, hX, hXValue, hXSignal⟩ := hf.timeColumn ht hb cut i
  obtain ⟨Y, hY, hYValue, hYSignal⟩ := hg.timeColumn ht hb cut i
  have hSize : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 b → ‖X r + Complex.I * Y r‖ ≤ M :=
    size.mono fun r hr hInside => by
      rw [hXValue r hInside, hYValue r hInside]
      exact hr hInside
  rw [hXSignal y hy, hYSignal y hy]
  exact stationWardColumnBound (ht.trans hb) hM hX hY hSize hy

end QG.Scalar.Measurements.Stations
