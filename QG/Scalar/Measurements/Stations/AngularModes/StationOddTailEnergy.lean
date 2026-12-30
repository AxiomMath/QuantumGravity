import QG.Scalar.Measurements.Stations.AngularModes.StationOddEnergy

/-! Physical energy and half norm of the joined odd profile outside a finite band. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.StationPlacement QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Removing a finite set of degrees leaves the same width and radial estimates,
with the mass and angular moment both restricted to the omitted modes. -/
theorem StationCellBasis.odd_tail {n : ℕ} (F : StationCellBasis n) :
    ∃ L > (0 : ℝ),
      ∀ {ρ : Type} {W : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ} {U : Set StationCellPoint}
        {G b y r B w : ℝ} {u θ : Param} {I : Band} (T : StationCellChoice W U G b u y r),
        StationCellPatch b y r I → θ ∈ Metric.closedBall u r → 7*b/8 < B → 0 < w →
        ∀ {N : ℕ} {k : Scale N} {O : Fin 5 → Disk} (M : StationOddMenu k O),
          ∀ (A : Layout k) (cell : Fin A.rows → Cell),
          (∀ i, (cell i).range ⊆ I.range) →
          (∀ i, (cell i).lower + (cell i).upper = 2*(cell i).center) →
          (∀ i, (cell i).upper - (cell i).lower = w) →
          (∀ i j, i ≠ j → Disjoint (cell i).range (cell j).range) →
          ∀ (a : A.Ports → Bool → ℝ) (S : Finset ℕ),
            let f := fun i s => T.placed F s (stationCellCoord b θ (cell i))
            let Y := ∑ i, ∑ s, a i s • M.row (A := A) f i s
            let F' : Profile := fun m => if m.degree ∈ S then 0 else Y m
            let q := fun m : ModeIndex => if m.degree ∈ S then 0 else M.modeMass A a m
            Summable q → Summable (fun m => angular m * q m) →
              energyDomain true B F' ∧ halfNorm F' ^ 2 ≤ 2*L*(∑' m, q m) ∧
                (energyForm true B F').toReal ≤ L/w*(∑' m, q m) +
                  L*w/I.A^2 * (∑' m, angular m * q m) := by
  obtain ⟨l, hl, L, hL, hRadial⟩ := F.radial_estimates
  refine ⟨L, hL, ?_⟩
  intro ρ W U G b y r B w u θ I T hI hθ hB hw N k O M A cell hIn hMid hWidth hSep a S
    f Y F' q hQ hZ
  have hB₀ : 0 < B := (show 0 < 7*b/8 from by have := hI.positive; positivity).trans hB
  have hNonneg (m : ModeIndex) : 0 ≤ q m := by
    by_cases hm : m.degree ∈ S
    · simp [q, hm]
    · simpa [q, hm] using M.modeMass_nonneg A a m
  have hOmitted (m : ModeIndex) (hm : m.degree ∉ S) :
      F' m = T.radial F θ cell (M.radialCoeff A a m) := by
    have hKeep : F' m = Y m := by simp [F', hm]
    exact hKeep.trans (M.placed_components A a T F θ cell m)
  have hSeries := stationCellSeries (F := F') hB₀ hw (hI.top.trans hB.le) hl hL
    hNonneg hQ.hasSum hZ.hasSum
  have hTail := hSeries (by
    intro m
    by_cases hm : m.degree ∈ S
    · simp [F', hm, Pi.zero_def, contDiff_const]
    · rw [hOmitted m hm]
      exact T.radial_width F hI hθ hB cell hIn hMid hWidth hSep (M.radialCoeff A a m)) (by
    intro m
    by_cases hm : m.degree ∈ S
    · simp [F', q, hm, Pi.zero_def]
    · rw [hOmitted m hm]
      have h := hRadial T hI hθ hB hw cell hIn hMid hWidth hSep
        (M.radialCoeff A a m) (M.radialCoeff A a m)
      simpa [q, hm, StationOddMenu.modeMass] using And.intro h.1 h.2.1) (by
    intro m hOdd
    by_cases hm : m.degree ∈ S
    · simp [F', hm]
    · funext x
      simp [F', hm, Y, StationOddMenu.row, stationColumnProfile, StationOddMenu.column,
        stationOddColumn, hOdd])
  exact ⟨hTail.1, hTail.2.1, hTail.2.2.2⟩

end QG.Scalar.Measurements.Stations
