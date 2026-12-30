import QG.Scalar.Scattering.DatedPackets.FastShearPrice
import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen

/-! The uncut white shear and its parent-screened tensor contraction on the
two-daughter annulus. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields
open private rarePlane_continuous from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private tensorScreen_coord_bound from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen

/-- The uncut white shear row contracted with a Cartesian parent screen coordinate. -/
def fastShearScreen (c : Constants) (a b d : Axis × Axis) (z : Space3 × Space3) : ℂ :=
  ∑ rs : Axis × Axis,
    fastShear_uncut c (planeTriple z) ![tt a.1 a.2, tt b.1 b.2, tt rs.1 rs.2] *
      screenCoordinate (tt d.1 d.2) (z.1 + z.2) (tt rs.1 rs.2)

theorem fastShearScreen_measurable (c : Constants) (a b d : Axis × Axis) :
    Measurable (fastShearScreen c a b d) := by
  unfold fastShearScreen
  exact Finset.measurable_fun_sum _ fun rs _ =>
    ((fastShear_uncut_measurable c _).comp rarePlane_continuous.measurable).mul
      ((measurable_screenCoordinate (tt d.1 d.2) (tt rs.1 rs.2)).comp
        (measurable_fst.add measurable_snd))

/-- A common bound in the parent momentum for the uncut coefficient and its
parent-screened tensor row, uniform on the two-daughter annulus. -/
theorem fastShear_annular (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ z : Space3 × Space3,
      ‖z.1‖ ∈ Set.Icc δ R → ‖z.2‖ ∈ Set.Icc δ R → z.1 + z.2 ≠ 0 →
      (∀ s, ‖fastShear_uncut c (planeTriple z) s‖ ≤ C / Real.sqrt ‖z.1 + z.2‖) ∧
      (∀ a b d, ‖fastShearScreen c a b d z‖ ≤ C / Real.sqrt ‖z.1 + z.2‖) := by
  obtain ⟨B, hB, hprice⟩ := fastShear_price c
  let D := max 1 (2 * R / δ)
  let A := B * Real.sqrt D
  have hD : 0 < D :=
    (div_pos (mul_pos (by norm_num) hR) hδ).trans_le (le_max_right _ _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨18 * A, by positivity, ?_⟩
  intro z hz₁ hz₂ hsum
  let q := ‖z.1 + z.2‖
  have hq : 0 < q := norm_pos_iff.mpr hsum
  have hneg : -z.1 - z.2 = -(z.1 + z.2) := by abel
  have hk (j : Fin 3) : planeTriple z j ≠ 0 := by
    fin_cases j
    · exact norm_pos_iff.mp (hδ.trans_le hz₁.1)
    · exact norm_pos_iff.mp (hδ.trans_le hz₂.1)
    · change -z.1 - z.2 ≠ 0
      rw [hneg, neg_ne_zero]
      exact hsum
  have hplane : ∑ j, planeTriple z j = 0 := by
    rw [Fin.sum_univ_three]
    change z.1 + z.2 + (-z.1 - z.2) = 0
    abel
  have hmin : responseMinRadius (planeTriple z) = min ‖z.1‖ (min ‖z.2‖ q) := by
    change min ‖z.1‖ (min ‖z.2‖ ‖-z.1 - z.2‖) = _
    rw [hneg, norm_neg]
  have hqδ : q / D ≤ δ := by
    apply (div_le_iff₀ hD).2
    calc
      q ≤ 2 * R := (norm_add_le _ _).trans (by linarith [hz₁.2, hz₂.2])
      _ ≤ D * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
      _ = δ * D := mul_comm _ _
  have hqm : q / D ≤ responseMinRadius (planeTriple z) := by
    rw [hmin]
    exact le_min (hqδ.trans hz₁.1) (le_min (hqδ.trans hz₂.1)
      (div_le_self hq.le (le_max_left _ _)))
  have hraw (s : Spins 3) : ‖fastShear_uncut c (planeTriple z) s‖ ≤ A / Real.sqrt q := by
    calc
      _ ≤ B / Real.sqrt (responseMinRadius (planeTriple z)) := hprice _ hk hplane s
      _ ≤ B / Real.sqrt (q / D) := div_le_div_of_nonneg_left hB.le
        (Real.sqrt_pos.mpr (div_pos hq hD)) (Real.sqrt_le_sqrt hqm)
      _ = _ := by rw [Real.sqrt_div hq.le, div_div_eq_mul_div]
  constructor
  · intro s
    exact (hraw s).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hA (by norm_num)) (Real.sqrt_nonneg _))
  · intro a b d
    unfold fastShearScreen
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _rs : Axis × Axis, (A / Real.sqrt q) * 2 := by
        refine Finset.sum_le_sum fun rs _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hraw _) (tensorScreen_coord_bound d.1 d.2 _ _)
          (norm_nonneg _) (div_nonneg hA (Real.sqrt_nonneg _))
      _ = _ := by
        have hcard : Fintype.card (Axis × Axis) = 9 := by decide
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
        push_cast
        ring

end QG.Scalar.Scattering
