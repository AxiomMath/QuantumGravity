import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFinite

/-! Error bound for replacing both guards and the local raw row. -/

noncomputable section

open ContinuousLinearMap MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_count middle_project)
open private guard_count from QG.Scalar.Integration.LocalTests.RegisteredColourInterior
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false

/-- The right guard error pays the raw and visible row bounds on its count
cutoff. The left guard acts contractively on the row errors. -/
theorem newton_colour_guards {c : Constants} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert} {C : ℝ}
    (hC : 0 ≤ C) (hidden : Hidden c visible K C) (pos : Position c first near)
    (raw : Raw c visible first stage K H C) {j : ℕ} (hj : first ≤ j)
    (d : ℝ) (n : ℕ) (F : Op completedHilbert) {x : completedHilbert.E}
    (hx : finiteCount (base c) n x) :
    let T := newtonColourVisible c visible stage K d n
    let R := newtonColourDifference c visible stage K H near d n j
    let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
    let M := middle c visible stage j
    let y := (F - T) x
    ‖R x - y‖ ≤ 2 * C * ((n : ℝ) + 1) * ‖M (near j (P x)) - x‖ +
      ‖H n j x - F x‖ + ‖P (near j (M y)) - y‖ := by
  intro T R P M y
  let A := outerSubtractionObservable c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
  let S : Op completedHilbert := P * near j * M
  let D : Op completedHilbert := H n j - T
  let z := M (near j (P x))
  have hP (w : completedHilbert.E) : ‖P w‖ ≤ ‖w‖ :=
    (fromSpectral (A.spectral completedSectors)).contract (measurableSet_singleton 1) w
  have hProject := middle_project c visible stage j
  have hM : IsStarProjection M := ⟨hProject.2, hProject.1⟩
  have hS (w : completedHilbert.E) : ‖S w‖ ≤ ‖w‖ :=
    (hP _).trans ((pos.contract j hj _).trans
      ((M.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hM.norm_le)))
  have hz : finiteCount (base c) n z :=
    middle_count c visible stage j (pos.count j hj n _ (guard_count c visible stage j hx))
  have hCount : finiteCount (base c) n (z - x) := by
    let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    change Q (z - x) = z - x
    rw [map_sub, show Q z = z from hz, show Q x = x from hx]
  have hVisible : ‖T (z - x)‖ ≤ C * ((n : ℝ) + 1) * ‖z - x‖ :=
    (visibleSum_count_bound c visible stage K (commonIndices c visible (128 * d)) n
      (C := C * ((n : ℝ) + 1)) (by positivity)
      (fun i hi => hidden.step i (Finset.mem_Ico.mp hi).1 n) hCount).2
  have hRight : ‖S (D z) - S (D x)‖ ≤ 2 * C * ((n : ℝ) + 1) * ‖z - x‖ := by
    rw [← map_sub S, ← map_sub D]
    calc
      _ ≤ ‖D (z - x)‖ := hS _
      _ ≤ ‖H n j (z - x)‖ + ‖T (z - x)‖ := norm_sub_le _ _
      _ ≤ C * ((n : ℝ) + 1) * ‖z - x‖ + C * ((n : ℝ) + 1) * ‖z - x‖ :=
        add_le_add (raw.step j hj n _ hCount).2 hVisible
      _ = _ := by ring
  have hRow : ‖S (D x) - S y‖ ≤ ‖H n j x - F x‖ := by
    rw [← map_sub S]
    have hDiff : D x - y = H n j x - F x := by
      simp only [D, y, sub_apply]
      abel
    rw [hDiff]
    exact hS _
  change ‖S (D z) - y‖ ≤ 2 * C * ((n : ℝ) + 1) * ‖z - x‖ + ‖H n j x - F x‖ + ‖S y - y‖
  calc
    _ ≤ ‖S (D z) - S (D x)‖ + ‖S (D x) - S y‖ + ‖S y - y‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (S y) _).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (S (D x)) _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hRight hRow) le_rfl

end QG.Scalar.Laboratory
