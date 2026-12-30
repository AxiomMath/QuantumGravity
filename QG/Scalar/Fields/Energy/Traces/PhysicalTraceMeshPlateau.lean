import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshComplementFitted

/-! Conversion of the increasing mesh accuracy to the physical-scale
error on the active dyads, using the prescribed plateau bandwidth. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Scalar.Geometry
open scoped Topology

/-- On a dyad of the selected plateau bandwidth, accuracy
`b^(-m²)` gives any fixed inverse radius power eventually. The
aperture of the same schedule rules out the zero division exponent. -/
theorem physicalTrace_mesh_plateau_accuracy (s : Schedule)
    (hBand : ∀ᶠ j in atTop, s.band j = (2 : ℝ) ^ (j / s.m j)) (n : ℕ) :
    ∀ᶠ j in atTop, (s.band j ^ (s.m j ^ 2))⁻¹ ≤ (r j ^ n)⁻¹ := by
  have hmTop : Tendsto (fun j => (s.m j : ℝ)) atTop atTop :=
    (s.slow (fun j => (s.m j : ℝ)) (by simp)).1
  filter_upwards [hBand, eventually_gt_atTop (0 : ℕ),
    hmTop.eventually_ge_atTop ((2 * n : ℕ) : ℝ)] with j hb hj hmReal
  have hm : 2 * n ≤ s.m j := Nat.cast_le.mp hmReal
  let d := j / s.m j
  have hd : 0 < d := by
    by_contra! h
    have hzero : d = 0 := Nat.eq_zero_of_le_zero h
    have hr : 1 < r j := one_lt_pow₀ (by norm_num) hj.ne'
    have hlog := Real.log_pos hr
    change s.band j = (2 : ℝ) ^ d at hb
    rw [hzero, pow_zero] at hb
    linarith only [s.aperture j, hb, hlog]
  have hDivide : j < s.m j * (d + 1) := by
    have hh : j % s.m j + s.m j * d = j := Nat.mod_add_div j (s.m j)
    have hM : 0 < s.m j :=
      Nat.cast_pos.mp ((s.slow (fun k => (s.m k : ℝ)) (by simp)).2.2 j)
    have hRem := Nat.mod_lt j hM
    exact (show j < s.m j * d + s.m j by omega).trans_eq (by rw [Nat.mul_add, Nat.mul_one])
  have hExponent : j * n ≤ d * s.m j ^ 2 := by
    calc
      j * n ≤ (s.m j * (d + 1)) * n := Nat.mul_le_mul_right _ hDivide.le
      _ ≤ (s.m j * (2 * d)) * n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = (d * s.m j) * (2 * n) := by ring
      _ ≤ (d * s.m j) * s.m j := Nat.mul_le_mul_left _ hm
      _ = d * s.m j ^ 2 := by ring
  rw [hb, r, ← pow_mul, ← pow_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hExponent)

/-- In the physical-scale limit the same accuracy is uniform over all
active dyads, including both edges of each dyadic overlap. -/
theorem physicalTrace_mesh_plateau_active_accuracy (s : Schedule)
    (hBand : ∀ᶠ j in atTop, s.band j = (2 : ℝ) ^ (j / s.m j)) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      (s.band j ^ (s.m j ^ 2))⁻¹ ≤ (4 : ℝ) ^ n * (R ^ n)⁻¹ := by
  have hStage := eventually_active_stage_of_eventually
    (p := fun j _ => (s.band j ^ (s.m j ^ 2))⁻¹ ≤ (r j ^ n)⁻¹)
    ((physicalTrace_mesh_plateau_accuracy s hBand n).mono fun _ h _ _ => h)
  filter_upwards [hStage, eventually_gt_atTop (0 : ℝ)] with R hR hPos j hj
  have hDyad : (R / 4) ^ n ≤ r j ^ n :=
    pow_le_pow_left₀ (by positivity) hj.1 n
  calc
    _ ≤ (r j ^ n)⁻¹ := hR j hj
    _ ≤ ((R / 4) ^ n)⁻¹ := inv_anti₀ (by positivity) hDyad
    _ = (4 : ℝ) ^ n * (R ^ n)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]

end QG.Scalar.Fields
