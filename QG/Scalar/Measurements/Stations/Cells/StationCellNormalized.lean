import QG.Scalar.Measurements.Stations.Cells.StationCellAngular
import QG.Scalar.Measurements.Stations.Cells.StationCellRate
import QG.Scalar.Measurements.Stations.Cells.StationCellWaveAnalytic

/-! Analyticity of the width-normalized wave and regularity under scaled radial differentiation. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {W : P → StationCellWave} {U : Set P} {d : ℕ}

/-- Width normalization preserves analytic dependence, including after adjoining an
unused parameter. -/
theorem StationCellWave.Analytic.normalized_fst (h : StationCellWave.Analytic W U d)
    (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] :
    StationCellWave.Analytic (fun q : P × A => (W q.1).normalized) (U ×ˢ Set.univ) d := by
  let proj : (P × A) × ℝ →L[ℝ] P × ℝ :=
    ((ContinuousLinearMap.fst ℝ P A).comp (ContinuousLinearMap.fst ℝ (P × A) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (P × A) ℝ)
  have hPull {g : P × ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (U ×ˢ StationCellInterval)) :
      AnalyticOnNhd ℝ (fun z : (P × A) × ℝ => g (z.1.1, z.2))
        ((U ×ˢ (Set.univ : Set A)) ×ˢ StationCellInterval) := by
    intro z hz
    exact (hg (z.1.1, z.2) ⟨hz.1.1, hz.2⟩).comp (f := proj) (proj.analyticAt z)
  have hWidth : AnalyticOnNhd ℝ (fun z : (P × A) × ℝ => (W z.1.1).width)
      ((U ×ˢ (Set.univ : Set A)) ×ˢ StationCellInterval) :=
    hPull (g := fun z => (W z.1).width) fun z hz =>
      (h.width z.1 hz.1).comp (f := ContinuousLinearMap.fst ℝ P ℝ)
        ((ContinuousLinearMap.fst ℝ P ℝ).analyticAt z)
  refine ⟨fun _ _ => analyticAt_const, hPull h.jac, hPull h.rate, ?_⟩
  intro i hi s z hz
  change AnalyticAt ℝ
    (fun w : (P × A) × ℝ => (W w.1.1).width ^ (if s then i else i + 2) *
      (W w.1.1).potential i s w.2) z
  exact ((hWidth z hz).pow _).mul (hPull (h.potential i hi s) z hz)

/-- Each iterate of scaled radial differentiation preserves regularity of a profile. -/
theorem StationCellRegular.rate {R f : P → ℝ → ℝ} (hR : StationCellRegular U R)
    (hf : StationCellRegular U f) (l : ℕ) :
    StationCellRegular U (fun p => stationCellRate (R p) (f p) l) := by
  induction l with
  | zero => exact hf
  | succ l ih => exact hR.mul ih.deriv

end QG.Scalar.Measurements.Stations
