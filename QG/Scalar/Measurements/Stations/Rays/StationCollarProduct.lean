import QG.Scalar.Measurements.Stations.Rays.StationCollarPull
import QG.Scalar.Measurements.Stations.Rays.StationCutCollar
import QG.Scalar.Measurements.Stations.Rays.StationCutSpace

/-! The uniform collar pull into the joined product of completed cut slots. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationCollarOrder (a : Bool) (j : ModeIndex) : order false j ≤ order a j := by
  cases a
  · exact le_rfl
  · by_cases h₀ : j.degree = 0
    · simp [order, h₀]
    · by_cases h₁ : j.degree = 1 <;> simp [order, h₀, h₁]

theorem stationCollarProduct {D : ℝ} (hD : 1 ≤ D) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw₀ : ∀ y ≤ (1:ℝ)/4, w y = 0)
    (hw₁ : ∀ y ∈ Icc (0:ℝ) 1, |w y| ≤ 1) (hR : w 1 = 1) :
    ∃ K ≥ (1:ℝ), ∀ {b d : ℝ} (hb : 0 < b), b ≤ D → 0 < d → d ≤ D → d⁻¹ ≤ D →
      ∀ {a : Bool} {S : Finset ModeIndex} {P : Finset StationPolarIndex}
      (f p : StationCutSlot S P → ℝ → ℝ), (∀ i, StationCutRegular (b+d) (f i) (p i)) →
      ∃ z : StationCutJoined hb a S P,
        ‖z‖^2 ≤ K * ∑ i, ‖stationCutMode (b+d) (order a (stationCutIndex i)) (f i) (p i)‖^2 ∧
        ∀ i, let g := fun y => w y * f i (b+d*(1-y))
             let q := fun y => d * w y * p i (b+d*(1-y))
             StationCutRegular b (f i) (p i) ∧ StationCutRegular 1 g q ∧
             z.val.1.val i = stationCutMode b (order a (stationCutIndex i)) (f i) (p i) ∧
             z.val.2.val i = stationCutMode 1 (order false (stationCutIndex i)) g q := by
  obtain ⟨K, hK, hPull⟩ := stationCollarPull hD hw hw₀ hw₁
  refine ⟨K, hK, ?_⟩
  intro b d hb hbD hd hdD hdInv a S P f p h
  let g (i : StationCutSlot S P) (y : ℝ) := w y * f i (b+d*(1-y))
  let q (i : StationCutSlot S P) (y : ℝ) := d * w y * p i (b+d*(1-y))
  let X : StationCutList b S P := WithLp.toLp 2 fun i =>
    stationCutMode b (order a (stationCutIndex i)) (f i) (p i)
  let Y : StationCutList 1 S P := WithLp.toLp 2 fun i =>
    stationCutMode 1 (order false (stationCutIndex i)) (g i) (q i)
  have hSlot (i : StationCutSlot S P) :
      StationCutRegular b (f i) (p i) ∧ StationCutRegular 1 (g i) (q i) ∧
        ‖X i‖^2 + ‖Y i‖^2 ≤ K * ‖stationCutMode (b+d) (order a (stationCutIndex i)) (f i) (p i)‖^2 :=
    hPull hb hbD hd hdD hdInv (stationCollarOrder a (stationCutIndex i)) (h i)
  have hX : X ∈ stationCutProduct hb a S P :=
    (stationCutProduct_mem hb a X).2 fun i => stationCutSpace_mem hb _ (hSlot i).1
  have hY : Y ∈ stationCutProduct zero_lt_one false S P :=
    (stationCutProduct_mem zero_lt_one false Y).2 fun i => stationCutSpace_mem zero_lt_one _ (hSlot i).2.1
  let U : StationCutInside hb a S P := ⟨X, hX⟩
  let V : StationCutInside (b := 1) zero_lt_one false S P := ⟨Y, hY⟩
  have hUV : (U, V) ∈ stationCutCollar hb a S P := by
    apply (stationCutCollar_mem hb a (U,V)).2
    intro i
    change stationCutRim b (X i) = stationCutRim 1 (Y i)
    simp only [X, Y, stationCutRim_apply hb _ (hSlot i).1,
      stationCutRim_apply zero_lt_one _ (hSlot i).2.1, g, hR, sub_self, mul_zero, add_zero, one_mul]
  let z : StationCutJoined hb a S P := ⟨(U, V), hUV⟩
  refine ⟨z, ?_, fun i => ⟨(hSlot i).1, (hSlot i).2.1, rfl, rfl⟩⟩
  have hSum : ‖X‖^2 + ‖Y‖^2 ≤
      K * ∑ i, ‖stationCutMode (b+d) (order a (stationCutIndex i)) (f i) (p i)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hSlot i).2.2
  change ‖(U,V)‖^2 ≤ _
  rw [Prod.norm_def]
  change (max ‖X‖ ‖Y‖)^2 ≤ _
  rcases le_total ‖X‖ ‖Y‖ with hLe | hLe
  · rw [max_eq_right hLe]
    exact (le_add_of_nonneg_left (sq_nonneg ‖X‖)).trans hSum
  · rw [max_eq_left hLe]
    exact (le_add_of_nonneg_right (sq_nonneg ‖Y‖)).trans hSum

end QG.Scalar.Measurements.Stations
