import QG.Scalar.Measurements.Stations.Cells.StationCellSeries
import QG.Scalar.Measurements.Stations.Cells.StationCellWidth
import QG.Scalar.Measurements.Stations.AngularModes.StationOddCoefficients
import QG.Scalar.Measurements.Stations.AngularModes.StationOddMoment

/-! The physical positive form and the whole-line half norm on the
joined odd array, with the angular moment retained explicitly. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.StationPlacement QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem StationOddMenu.angular_summable {N : ℕ} {k : Scale N} {O : Fin 5 → Disk}
    (M : StationOddMenu k O) (hO : Pairwise fun i j => Disjoint (O i).region (O j).region)
    (A : Layout k) (a : A.Ports → Bool → ℝ) :
    Summable (fun m => angular m * M.modeMass A a m) := by
  have h (i : Fin A.rows) (s : Bool) :
      Summable (fun m => angular m * (M.radialCoeff A a m i s)^2) := by
    simpa only [radialCoeff,Polynomial.eval_X] using
      (M.moment hO (fun j => a ((i,j.1),j.2) s) Polynomial.X).summable
  simp only [modeMass, Finset.mul_sum, mul_add]
  exact summable_sum fun i _ => (h i false).add (h i true)

/-- The same two constants work for every angular menu, number of cells,
programmed mark and joined coefficient list. The lower bound and half
norm are independent of the angular spread of the menu. -/
theorem StationCellBasis.odd_estimates {n : ℕ} (F : StationCellBasis n) :
    ∃ l > (0:ℝ), ∃ L > (0:ℝ),
      ∀ {ρ : Type} {W : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ} {U : Set StationCellPoint}
        {G b y r B w : ℝ} {u θ : Param} {I : Band} (T : StationCellChoice W U G b u y r),
        StationCellPatch b y r I → θ ∈ closedBall u r → 7*b/8 < B → 0 < w →
        ∀ {N : ℕ} {k : Scale N} {O : Fin 5 → Disk} (M : StationOddMenu k O),
          (Pairwise fun i j => Disjoint (O i).region (O j).region) →
          ∀ (A : Layout k) (cell : Fin A.rows → Cell),
          (∀ i, (cell i).range ⊆ I.range) →
          (∀ i, (cell i).lower + (cell i).upper = 2*(cell i).center) →
          (∀ i, (cell i).upper - (cell i).lower = w) →
          (∀ i j, i ≠ j → Disjoint (cell i).range (cell j).range) →
          ∀ a : A.Ports → Bool → ℝ,
            let f := fun i s => T.placed F s (stationCellCoord b θ (cell i))
            let Y := ∑ i, ∑ s, a i s • M.row (A := A) f i s
            let Q := ∑ i, ∑ s, (a i s)^2
            let Z := ∑' m, angular m * M.modeMass A a m
            energyDomain true B Y ∧ halfNorm Y ^ 2 ≤ 2*L*Q ∧
              l/w*Q ≤ (energyForm true B Y).toReal ∧
              (energyForm true B Y).toReal ≤ L/w*Q + L*w/I.A^2 * Z := by
  obtain ⟨l,hl,L,hL,hRad⟩ := F.radial_estimates
  refine ⟨l,hl,L,hL,?_⟩
  intro ρ W U G b y r B w u θ I T hI hθ hB hw N k O M hO A cell hIn hMid hWidth hSep a f Y Q Z
  have hB₀ : 0 < B := (show 0 < 7*b/8 from by have := hI.positive; positivity).trans hB
  have hEq (m : ModeIndex) : Y m = T.radial F θ cell (M.radialCoeff A a m) :=
    M.placed_components A a T F θ cell m
  refine stationCellSeries hB₀ hw (hI.top.trans hB.le) hl hL (M.modeMass_nonneg A a)
    (M.modeMass_sum A a hO) (M.angular_summable hO A a).hasSum ?_ ?_ ?_
  · intro m
    rw [hEq m]
    exact T.radial_width F hI hθ hB cell hIn hMid hWidth hSep (M.radialCoeff A a m)
  · intro m
    rw [hEq m]
    have h := hRad T hI hθ hB hw cell hIn hMid hWidth hSep
      (M.radialCoeff A a m) (M.radialCoeff A a m)
    exact ⟨h.1,h.2.1⟩
  · intro m hm
    funext x
    simp [Y,StationOddMenu.row,stationColumnProfile,StationOddMenu.column,stationOddColumn,hm]

end QG.Scalar.Measurements.Stations
