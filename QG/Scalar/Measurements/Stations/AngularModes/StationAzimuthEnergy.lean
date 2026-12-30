import QG.Scalar.Measurements.Stations.AngularModes.StationOddTailEnergy

/-! Energy of a radial profile assembled from mode-dependent odd errors. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.StationPlacement QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The radial estimates control arbitrary odd coefficient errors by their
mass and angular moment, uniformly over the separated cells. -/
theorem StationCellBasis.azimuth_energy {n : ℕ} (F : StationCellBasis n) :
    ∃ L > (0:ℝ), ∀ {ρ : Type} {W : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ}
      {U : Set StationCellPoint} {G b y r B w : ℝ} {u θ : Param} {I : Band}
      (T : StationCellChoice W U G b u y r), StationCellPatch b y r I →
      θ ∈ Metric.closedBall u r → 7*b/8 < B → 0 < w →
      ∀ {ι : Type} [Fintype ι] (cell : ι → Cell),
        (∀ i, (cell i).range ⊆ I.range) →
        (∀ i, (cell i).lower + (cell i).upper = 2*(cell i).center) →
        (∀ i, (cell i).upper - (cell i).lower = w) →
        (∀ i j, i ≠ j → Disjoint (cell i).range (cell j).range) →
        ∀ (a : ModeIndex → ι → Bool → ℝ), (∀ m, m.type ≠ .odd → a m = 0) →
          let q := fun m => ∑ i, ((a m i false)^2 + (a m i true)^2)
          let Y := fun m => T.radial F θ cell (a m)
          Summable q → Summable (fun m => angular m * q m) →
            energyDomain true B Y ∧ halfNorm Y ^ 2 ≤ 2*L*(∑' m, q m) ∧
              (energyForm true B Y).toReal ≤ L/w*(∑' m, q m) +
                L*w/I.A^2 * (∑' m, angular m * q m) := by
  obtain ⟨l, hl, L, hL, hRadial⟩ := F.radial_estimates
  refine ⟨L, hL, ?_⟩
  intro ρ W U G b y r B w u θ I T hI hθ hB hw ι _ cell hIn hMid hWidth hSep a ha q Y hQ hZ
  have hB₀ : 0 < B := (show 0 < 7*b/8 from by have := hI.positive; positivity).trans hB
  have hNonneg (m : ModeIndex) : 0 ≤ q m :=
    Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg (a m i false)) (sq_nonneg (a m i true))
  have hOdd (m : ModeIndex) (hm : m.type ≠ .odd) : Y m = 0 := by
    funext x
    simp [Y, ha m hm, StationCellChoice.radial, StationCellChoice.row]
  have hSeries := stationCellSeries (F := Y) hB₀ hw (hI.top.trans hB.le) hl hL
    hNonneg hQ.hasSum hZ.hasSum
    (fun m => T.radial_width F hI hθ hB cell hIn hMid hWidth hSep (a m))
    (fun m =>
      let h := hRadial T hI hθ hB hw cell hIn hMid hWidth hSep (a m) (a m)
      ⟨h.1, h.2.1⟩) hOdd
  exact ⟨hSeries.1, hSeries.2.1, hSeries.2.2.2⟩

end QG.Scalar.Measurements.Stations
