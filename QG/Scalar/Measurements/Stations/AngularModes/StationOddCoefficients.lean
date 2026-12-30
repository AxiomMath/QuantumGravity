import QG.Scalar.Measurements.Stations.AngularModes.StationAngularForm
import QG.Scalar.Measurements.Stations.Cells.StationCellRadial

/-! Read the full real array at a single harmonic, retaining all radial
rows. The angular isometry is used before any estimate on a radial row. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.StationPlacement QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations.StationOddMenu

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {N : ℕ} {k : Scale N} {O : Fin 5 → Disk} (M : StationOddMenu k O)
  (A : Layout k) (a : A.Ports → Bool → ℝ)

/-- The two radial coefficients of each row after taking the angular read. -/
def radialCoeff (m : ModeIndex) (i : Fin A.rows) (s : Bool) : ℝ :=
  ∑ j : Fin k.cols × Fin k.s × Fin 5, a ((i,j.1),j.2) s * M.column j m

def modeMass (m : ModeIndex) : ℝ :=
  ∑ i, ((M.radialCoeff A a m i false)^2 + (M.radialCoeff A a m i true)^2)

theorem modeMass_nonneg (m : ModeIndex) : 0 ≤ M.modeMass A a m :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem sum_bool_false (g : Bool → ℝ) : (∑ s, g s) = g false + g true :=
  (Fintype.sum_bool g).trans (add_comm _ _)

theorem modeMass_sum (hO : Pairwise fun i j => Disjoint (O i).region (O j).region) :
    HasSum (M.modeMass A a) (∑ j, ∑ s, (a j s)^2) := by
  let w (i : Fin A.rows) (s : Bool) (j : Fin k.cols × Fin k.s × Fin 5) := a ((i,j.1),j.2) s
  have h : (∑ j, ∑ s, (a j s)^2) =
      ∑ i, ((∑ j, (w i false j)^2) + ∑ j, (w i true j)^2) := by
    simp only [w, Fintype.sum_prod_type, sum_bool_false, Finset.sum_add_distrib]
  rw [h]
  exact hasSum_sum (s := Finset.univ) fun i _ =>
    (M.isometry hO (w i false)).add (M.isometry hO (w i true))

/-- The loss in a weighted angular inequality is independent of the
number of radial rows, including on arbitrary sublists by zero padding. -/
theorem modeMass_weighted (p : ModeIndex → ℝ) {L : ℝ}
    (h : ∀ v : Fin k.cols × Fin k.s × Fin 5 → ℝ, ∃ z : ℝ,
      HasSum (fun m => p m * (∑ j, v j * M.column j m)^2) z ∧ z ≤ L * ∑ j, (v j)^2) :
    ∃ z : ℝ, HasSum (fun m => p m * M.modeMass A a m) z ∧ z ≤ L * ∑ j, ∑ s, (a j s)^2 := by
  let w (i : Fin A.rows) (s : Bool) (j : Fin k.cols × Fin k.s × Fin 5) := a ((i,j.1),j.2) s
  choose z hz hle using fun i s => h (w i s)
  refine ⟨∑ i, (z i false + z i true),?_,?_⟩
  · simp only [modeMass, Finset.mul_sum, mul_add]
    exact hasSum_sum fun i _ => (hz i false).add (hz i true)
  · refine (Finset.sum_le_sum fun i _ => add_le_add (hle i false) (hle i true)).trans_eq ?_
    simp only [w, Fintype.sum_prod_type, sum_bool_false, Finset.sum_add_distrib,
      Finset.mul_sum, mul_add]

theorem row_components (f : Fin A.rows → Bool → ℝ → ℝ) (m : ModeIndex) :
    (∑ j, ∑ s, a j s • M.row (A := A) f j s) m =
      fun x => ∑ i, (M.radialCoeff A a m i false * f i false x +
        M.radialCoeff A a m i true * f i true x) := by
  funext x
  simp only [row, stationColumnProfile, radialCoeff, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, sum_bool_false, Finset.sum_mul,
    Finset.sum_add_distrib, mul_assoc]

/-- The physical synthesis has precisely the joined radial profile in
each mode, with no change of coordinates or enlargement of a cell. -/
theorem placed_components {ρ : Type} {n : ℕ}
    {W : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ} {U : Set StationCellPoint}
    {G b y r : ℝ} {u : Param} (T : StationCellChoice W U G b u y r)
    (F : StationCellBasis n) (θ : Param) (cell : Fin A.rows → Cell) (m : ModeIndex) :
    let f := fun i s => T.placed F s (stationCellCoord b θ (cell i))
    (∑ j, ∑ s, a j s • M.row (A := A) f j s) m = T.radial F θ cell (M.radialCoeff A a m) :=
  M.row_components A a _ m

end QG.Scalar.Measurements.Stations.StationOddMenu
