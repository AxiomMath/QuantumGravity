import QG.Scalar.Measurements.Stations.AngularModes.StationAngularGrid

/-! Projection windows for both signs of each reciprocal lattice band. -/

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {s : ℕ} {u D : ℝ}

/-- The closed middle three quarters of band `i`, pulled back by absolute value. -/
def stationBandWindow (u D : ℝ) (i : Fin s) : Set ℝ :=
  {x | |(|x|) - stationBandCentre u D i| ≤ 3*D/(8*s)}

/-- The signed projection windows of distinct bands are disjoint. -/
theorem stationBandWindow_disjoint (hD : 0 < D) :
    Pairwise fun i j : Fin s => Disjoint (stationBandWindow u D i) (stationBandWindow u D j) := by
  have hOrdered {i j : Fin s} (hij : i < j) :
      Disjoint (stationBandWindow u D i) (stationBandWindow u D j) := by
    have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
    have hw : 0 < D/(s : ℝ) := div_pos hD hs
    have hIndex : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from hij)
    have hCentre : D/(s : ℝ) ≤ stationBandCentre u D j - stationBandCentre u D i := by
      unfold stationBandCentre
      linarith only [mul_le_mul_of_nonneg_right hIndex hw.le]
    rw [Set.disjoint_left]
    intro x hxi hxj
    simp only [stationBandWindow, Set.mem_ofPred_eq, div_mul_eq_div_div_swap, mul_div_assoc]
      at hxi hxj
    linarith only [(abs_le.mp hxi).2, (abs_le.mp hxj).1, hCentre, hw]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hLt | hGt
  · exact hOrdered hLt
  · exact (hOrdered hGt).symm

/-- Leaving the projection window separates the weight from both carrier signs. -/
theorem stationBandWindow_gap (hD : 0 < D) (i : Fin s) {μ x : ℝ} (hμ : 0 ≤ μ)
    (hi : |μ - stationBandCentre u D i| ≤ D/(4*s)) (hx : x ∉ stationBandWindow u D i) :
    D/(8*s) < |x - μ| ∧ D/(8*s) < |x + μ| := by
  have hOutside : 3*D/(8*(s : ℝ)) < |(|x|) - stationBandCentre u D i| := lt_of_not_ge hx
  have hRadius : 3*D/(8*(s : ℝ)) = D/(8*(s : ℝ)) + D/(4*(s : ℝ)) := by
    simp only [div_mul_eq_div_div_swap, mul_div_assoc]
    ring
  have hGap : D/(8*(s : ℝ)) < |(|x|) - μ| := by
    have hOutside' := div_lt_div_of_pos_right hOutside hD
    have hCarrier := div_le_div_of_nonneg_right hi hD.le
    have hTriangle := div_le_div_of_nonneg_right
      (abs_sub_le |x| μ (stationBandCentre u D i)) hD.le
    rw [hRadius, add_div] at hOutside'
    rw [add_div] at hTriangle
    exact (div_lt_div_iff_of_pos_right hD).mp (by linarith only [hOutside', hCarrier, hTriangle])
  have hSub : |(|x|) - μ| ≤ |x - μ| := by
    simpa only [abs_of_nonneg hμ] using abs_abs_sub_abs_le_abs_sub x μ
  have hAdd : |(|x|) - μ| ≤ |x + μ| := by
    simpa only [abs_neg, abs_of_nonneg hμ, sub_neg_eq_add] using abs_abs_sub_abs_le_abs_sub x (-μ)
  exact ⟨hGap.trans_le hSub, hGap.trans_le hAdd⟩


end QG.Scalar.Measurements.Stations
