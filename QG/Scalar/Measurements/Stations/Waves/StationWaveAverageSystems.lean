import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageFamily
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimePair
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeFactors
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageStep

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveAverageAssembly {b l d R : ℝ}
    (hl : l ∈ Ioo 0 b) (hd : l+d ≤ 2*b) (hR : 1 ≤ R) (n : ℕ) :
    ∃ H ≥ (1:ℝ), ∀ {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ},
    StationWaveWard (2*b) (-b) u v W →
    (∀ r ≥ (0:ℝ), ∀ t ≥ (0:ℝ), t+r ≤ 2*b →
      r ≤ R ∧ ContDiffAt ℝ ∞ (fun s => u (s,r)) t ∧ ContDiffAt ℝ ∞ (fun s => v (s,r)) t ∧
      R⁻¹ ≤ 1+r^2*u (t,r) ∧ 1+r^2*u (t,r) ≤ R ∧
      ∀ i ≤ n, |iteratedDeriv i (fun s => u (s,r)) t| ≤ R ∧
        |iteratedDeriv i (fun s => v (s,r)) t| ≤ R) →
    ∀ (w z : Label) (m : ModeIndex), m.type = .odd →
      ∀ {K : Set ℝ}, K ⊆ Ioo 0 l →
        StationWaveAverageSystem l d H R K n m
          (fun q => (W w m q : ℂ) + Complex.I * (W z m q : ℂ)) u v := by
  obtain ⟨H,hH,hFactors⟩ := stationWaveTimeFactors hR n
  refine ⟨H,hH,?_⟩
  intro u v W hWard hCone w z m hm K hK
  obtain ⟨hCont, hAxis, hEquation⟩ := stationWaveTimePair hl.1 hl.2 hd hWard w z hm
  refine ⟨hCont, hAxis, hEquation, ?_⟩
  intro r hr
  have hCoefficients (t : ℝ) (ht : t ∈ Icc (0:ℝ) l) :=
    hCone r hr.1.le t ht.1 ((add_le_add ht.2 hr.2.le).trans hd)
  have hrR : r ≤ R := (hCoefficients 0 ⟨le_rfl, hl.1.le⟩).1
  refine ⟨fun t ht => (hCoefficients t ht).2.1.continuousAt.continuousWithinAt,
    fun t ht => (hCoefficients t ht).2.2.1.continuousAt.continuousWithinAt, ?_⟩
  exact hFactors ⟨hr.1.le, hrR⟩ (fun t ht => (hCoefficients t ht).2) hK

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p : Param}
    {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ p}

/-- Assemble the complex Ward averages with one choice of uniform test bounds. -/
theorem StationOpticalPair.averageSystems (A : StationOpticalPair B (2*b) ε cap O F)
    {l d : ℝ} (hl : l ∈ Ioo 0 b) (hd : l+d ≤ 2*b) (n : ℕ) :
    ∃ R ≥ (1:ℝ), ∃ H ≥ (1:ℝ), ∀ θ ∈ closedBall p B.r,
    ∃ (u v : QuotientPoint → ℝ) (W : Label → ModeIndex → QuotientPoint → ℝ),
      StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => F (θ,s)) u v W ∧
      ∀ (w z : Label) (m : ModeIndex), m.type = .odd →
        ∀ {K : Set ℝ}, K ⊆ Ioo 0 l →
          StationWaveAverageSystem l d H R K n m
            (fun q => (W w m q : ℂ) + Complex.I * (W z m q : ℂ)) u v := by
  obtain ⟨R, hR, hFamily⟩ := A.averageFamily n
  obtain ⟨H,hH,assemble⟩ := stationWaveAverageAssembly hl hd hR n
  refine ⟨R,hR,H,hH,?_⟩
  intro θ hθ
  obtain ⟨u,v,W,hWard,hOptical,hCone⟩ := hFamily θ hθ
  exact ⟨u,v,W,hOptical,assemble hWard hCone⟩

end QG.Scalar.Measurements.Stations
