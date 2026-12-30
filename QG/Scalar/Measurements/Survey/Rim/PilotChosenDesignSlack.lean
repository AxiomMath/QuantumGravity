import QG.Scalar.Measurements.Survey.Rim.PilotChosenDesign

/-! A single choice of the common window constant for the fixed design. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Canonical.PilotSettings

set_option autoImplicit false

/-- All design-only window inequalities hold for every sufficiently large
common constant. This threshold can be enlarged to meet the band bounds. -/
theorem exists_pilotChosenDesignSlack (D : Design) :
    ∃ C₀ > (0 : ℝ), ∀ C ≥ C₀,
      (∀ j, 1/C ≤ D.rimX j ∧ D.rimX j ≤ C) ∧
      (∀ i, D.width i < C) ∧
      (1/C ≤ D.depth ∧ D.depth ≤ C) ∧
      (1/C ≤ D.grazingSine^2 ∧ D.grazingSine^2 ≤ C) := by
  let m := fun u : ℝ => max u (1/u)
  have hm {u : ℝ} (hu : 0 < u) : 0 < m u := hu.trans_le (le_max_left _ _)
  let W := 1 + ∑ i, D.width i
  have hW (i : Fin 6) : D.width i < W := by
    have hsum := Finset.single_le_sum (f := D.width)
      (fun j _ => (D.widthPositive j).le) (Finset.mem_univ i)
    dsimp [W]
    linarith
  let C₀ := max W (max (m (D.rimX false)) (max (m (D.rimX true))
    (max (m D.depth) (m (D.grazingSine^2)))))
  have hC₀ : 0 < C₀ := (D.widthPositive 0).trans ((hW 0).trans_le (le_max_left _ _))
  refine ⟨C₀, hC₀, fun C hC => ?_⟩
  have hCpos := hC₀.trans_le hC
  have bounds {u : ℝ} (hu : 0 < u) (h : m u ≤ C) : 1/C ≤ u ∧ u ≤ C := by
    refine ⟨(div_le_iff₀ hCpos).mpr ?_, (le_max_left _ _).trans h⟩
    rw [mul_comm]
    exact (div_le_iff₀ hu).mp ((le_max_right _ _).trans h)
  have hRest : max (m (D.rimX false)) (max (m (D.rimX true))
    (max (m D.depth) (m (D.grazingSine^2)))) ≤ C := (le_max_right _ _).trans hC
  have hTrue := (le_max_right _ _).trans hRest
  have hGrazing := (le_max_right _ _).trans hTrue
  refine ⟨?_, fun i => (hW i).trans_le ((le_max_left _ _).trans hC),
    bounds D.depthPositive ((le_max_left _ _).trans hGrazing),
    bounds (pow_pos D.grazingSinePositive 2) ((le_max_right _ _).trans hGrazing)⟩
  intro j
  cases j
  · exact bounds (D.rimXPositive false) ((le_max_left _ _).trans hRest)
  · exact bounds (D.rimXPositive true) ((le_max_left _ _).trans hTrue)

end QG.Scalar.Measurements.Stations
