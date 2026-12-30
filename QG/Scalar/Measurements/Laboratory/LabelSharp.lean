import QG.Scalar.Measurements.Laboratory.SourceGuards
import QG.Scalar.Fields.Returns.Sharp.SharpPrincipalGuard

/-! The forty-label multiplier lies outside the original principal guard. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab ScalarModel.BH
open Fields (rounded_bounds rounded_nonneg sharp_principal_projection_zero)
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

set_option autoImplicit false

private theorem multiplier_guard_deficit {c : Constants} {j n : ℕ}
    {k : Shell n} {a : Spins n} (h : multiplier c j k a) :
    Guard.A c k - 41 ≤ Guard.B c k := by
  obtain ⟨b, _, _, _, hLow, _, _⟩ := h
  let f (i : Fin n) := frequency c (k i)
  let u (i : Fin n) := rounded (f i)
  have hMarks : (∑ i : Fin n, if i ∈ Set.range b then (1 : ℝ) else 0) = 40 := by
    rw [← Finset.sum_filter]
    have hRange : Finset.univ.filter (fun i => i ∈ Set.range b) = Finset.univ.map b := by
      ext i
      simp [Set.mem_range]
    rw [hRange, Finset.sum_map]
    norm_num
  have hDeficit : Guard.A c k - Guard.B c k ≤
      (∑ i : Fin n, if i ∈ Set.range b then (1 : ℝ) else 0) +
        ∑ i : Fin n, if i ∉ Set.range b then f i else 0 := by
    unfold Guard.A Guard.B sumEnergy
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change u i - u i ^ 2 / (1 + u i) ≤ _
    have hf : 0 ≤ f i := frequency_nonneg c (k i)
    have hu : 0 ≤ u i := rounded_nonneg hf
    have hd : 0 < 1 + u i := by linarith only [hu]
    by_cases hi : i ∈ Set.range b
    · simp only [hi, ite_true, not_true_eq_false, ite_false, add_zero]
      have he : u i - u i ^ 2 / (1 + u i) = u i / (1 + u i) := by
        apply (eq_div_iff hd.ne').mpr
        rw [sub_mul, div_mul_cancel₀ _ hd.ne']
        ring
      rw [he]
      exact (div_le_one hd).mpr (by linarith)
    · simp only [hi, ite_false, not_false_eq_true, ite_true, zero_add]
      exact (sub_le_self _ (div_nonneg (sq_nonneg _) hd.le)).trans (rounded_bounds hf).2.1
  change (∑ i : Fin n, if i ∉ Set.range b then f i else 0) ≤ 1 at hLow
  linarith only [hDeficit, hMarks, hLow]

/-- The sharp principal guard is excluded by the rounded energy and moment
condition alone on every forty-label mode. -/
private theorem multiplier_sharp_rejected {c : Constants} {j n : ℕ}
    {k : Shell n} {a : Spins n} (hj : 2 ≤ j) (h : multiplier c j k a)
    (s : Schedule) (base J : ℝ) : ¬ Guard.sharp c s base J k := by
  obtain ⟨_, _, _, i, hi⟩ := multiplier_window hj h
  have hLeg : 138 ≤ frequency c (k i) := by
    calc
      138 = (138 : ℝ) * 1 := (mul_one _).symm
      _ ≤ 138 * carrier j := mul_le_mul_of_nonneg_left (QG.Scalar.Laboratory.one_le_carrier j) (by norm_num)
      _ ≤ _ := hi
  have hLegOne : 1 ≤ frequency c (k i) := (by norm_num : (1 : ℝ) ≤ 138).trans hLeg
  have hRound : rounded (frequency c (k i)) = frequency c (k i) := by
    rw [rounded, ite_eq_right (fun hSmall => hSmall.2.not_ge hLegOne)]
  have hA : 138 ≤ Guard.A c k := by
    unfold Guard.A sumEnergy
    apply hLeg.trans
    rw [← hRound]
    exact Finset.single_le_sum (fun l _ => rounded_nonneg (frequency_nonneg c (k l)))
      (Finset.mem_univ i)
  let A := Guard.A c k
  have hPos : 0 < A := (by norm_num : (0 : ℝ) < 138).trans_le hA
  have hRoot := Real.rpow_le_rpow (show 0 ≤ (2 : ℝ)^4 by norm_num)
    (show (2 : ℝ)^4 ≤ A by change (2 : ℝ)^4 ≤ Guard.A c k; linarith only [hA])
    (by norm_num : (0 : ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hRoot
  norm_num at hRoot
  have hPower : A^(3/4 : ℝ) ≤ A/2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ A^(3/4 : ℝ) * A^(1/4 : ℝ) :=
        mul_le_mul_of_nonneg_left hRoot (Real.rpow_nonneg hPos.le _)
      _ = A := by rw [← Real.rpow_add hPos, show (3/4 : ℝ) + 1/4 = 1 by norm_num, Real.rpow_one]
  intro hSharp
  have hBound : 1 + Guard.B c k ≤ A^(3/4 : ℝ) := hSharp.2.1
  have hDeficit : A - 41 ≤ Guard.B c k := multiplier_guard_deficit h
  change 138 ≤ A at hA
  linarith only [hBound, hDeficit, hPower, hA]

/-- The original principal sharp guard annihilates every labelled laboratory
projection column, uniformly in the guard schedule and threshold. -/
theorem projection_sharp_zero {c : Constants} {x : Realized c} {j : ℕ}
    {s : Schedule} {J : ℝ} {D : Labels x j} {P : Op x.H}
    (G : Guard.Cut x s J) (hj : 2 ≤ j) (hp : projection D P) (v : x.H.E) :
    G.Pg (P v) = 0 := by
  apply sharp_principal_projection_zero G
  intro n
  filter_upwards [projection_supported hp v n] with k hk a ha
  exact multiplier_sharp_rejected hj (hk a ha) s G.base J

end QG.Scalar.Measurements.Laboratory
