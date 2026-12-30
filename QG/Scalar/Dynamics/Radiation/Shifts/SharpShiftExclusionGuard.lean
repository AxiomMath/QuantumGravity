import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusionBand

/-! Exclusion of the principal and reciprocal subpower width guards. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

private theorem shifted_subpower_upper_exclusion {w : ℝ → ℝ} (hw : subpower atTop id w 0)
    {C ρ g κ K : ℝ} (hC : 0 < C) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hg : 0 < g)
    (hκ : 0 < κ) (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ {D u B : ℝ}, d^(1-ρ)/C ≤ D → D ≤ C*d^(1+ρ) →
      κ*D ≤ u → u ≤ D → 0 < w u → d^g*B ≤ D/2 → B < K*u/w u := by
  let ε := g/(2*(1+ρ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hE : (1+ρ)*ε = g/2 := by dsimp only [ε]; field_simp
  have hKκ : 0 < 2*K*κ := by positivity
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp (hw ε hε)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hρ₁)).eventually_ge_atTop (C*(u₀/κ)),
    (tendsto_rpow_atTop (half_pos hg)).eventually_gt_atTop (C^ε/(2*K*κ))]
    with d hd hMin hGrow D u B hDlo hDhi hUlo hUhi hW₀ hB
  have hd₀ := zero_lt_one.trans_le hd
  have hD : 0 < D := (div_pos (Real.rpow_pos_of_pos hd₀ _) hC).trans_le hDlo
  have hu : 0 < u := (mul_pos hκ hD).trans_le hUlo
  have hu₁ : u₀ ≤ u := by
    have hu' : u₀/κ ≤ D := ((le_div_iff₀ hC).2 (by simpa only [mul_comm] using hMin)).trans hDlo
    have h : u₀ ≤ κ*D := by simpa only [mul_comm] using (div_le_iff₀ hκ).1 hu'
    exact h.trans hUlo
  have hwU : w u < (2*K*κ)*d^g := by
    calc
      w u ≤ u^ε := by simpa only [id_eq, zero_add, abs_of_pos hW₀] using hu₀ u hu₁
      _ ≤ (C*d^(1+ρ))^ε := Real.rpow_le_rpow hu.le (hUhi.trans hDhi) hε.le
      _ = C^ε*d^(g/2) := by rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hd₀.le, hE]
      _ < ((2*K*κ)*d^(g/2))*d^(g/2) :=
        mul_lt_mul_of_pos_right (by simpa only [mul_comm] using (div_lt_iff₀ hKκ).mp hGrow) (by positivity)
      _ = (2*K*κ)*d^g := by rw [mul_assoc, ← Real.rpow_add hd₀]; congr 1; ring
  have hPow : 0 < d^g := Real.rpow_pos_of_pos hd₀ _
  have hBound : B ≤ D/(2*d^g) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hB]
  apply (lt_div_iff₀ hW₀).mpr
  calc
    B*w u ≤ (D/(2*d^g))*w u := mul_le_mul_of_nonneg_right hBound hW₀.le
    _ < (D/(2*d^g))*((2*K*κ)*d^g) := mul_lt_mul_of_pos_left hwU (by positivity)
    _ = K*(κ*D) := by field_simp
    _ ≤ K*u := mul_le_mul_of_nonneg_left hUlo hK.le

/-- The widened filling band misses the actual principal guard and every
positive reciprocal subpower width guard. The width test may use either
the ordinary or the rounded total. -/
theorem shifted_filling_guard_exclusions (c : Constants) {C ρ θ K : ℝ} (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) (hK : 0 < K)
    {w : ℝ → ℝ} (hw : subpower atTop id w 0) :
    ∀ᶠ d : ℝ in atTop, ∀ {n : ℕ} (k : Shell n) {I : Set ℝ},
      let D := Body.energy c k
      I ⊆ Icc (d^(-(247/1000 : ℝ))/C) (C*d^(-(143/1000 : ℝ))) →
      d^(1-ρ)/C ≤ D → D ≤ C*d^(1+ρ) → (responseBandSums c I k).1 ≤ C*d^(1-θ) →
      (∀ (s : Schedule) (base J : ℝ), ¬ Guard.sharp c s base J k) ∧
      (0 < w D → Guard.B c k < K*D/w D) ∧
      (0 < w (Guard.A c k) → Guard.B c k < K*Guard.A c k/w (Guard.A c k)) ∧
      ∀ j, d^(θ/2)*frequency c (k j) ≤ D/4 := by
  have hκ : 0 < (64/65 : ℝ)^16 := by norm_num
  filter_upwards [eventually_ge_atTop (1 : ℝ), shifted_filling_guard_bounds c hC hρθ hθ hθ',
    shifted_subpower_upper_exclusion hw (zero_lt_one.trans_le hC) hρ (by linarith)
      (half_pos hθ) hκ hK] with d hd hBounds hWidth
  intro n k I D hI hDlo hDhi hRest
  obtain ⟨hBLo, hBHi, hLeg⟩ := hBounds k hI hDlo hDhi hRest
  have hA := guardA_bounds c k
  have hA₀ : 0 ≤ Guard.A c k := (mul_nonneg hκ.le (by positivity : 0 ≤ d^(1-ρ)/C)).trans
    ((mul_le_mul_of_nonneg_left hDlo hκ.le).trans hA.1)
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ d^(1-ρ)/C).trans hDlo
  refine ⟨?_, ?_, ?_, hLeg⟩
  · intro s base J hGuard
    have hExp : 1 ≤ d^(1/500 : ℝ) := Real.one_le_rpow hd (by norm_num)
    have hb : Guard.A c k ^ (3/4 : ℝ) < Guard.B c k :=
      ((Real.rpow_le_rpow hA₀ hA.2.1 (by norm_num)).trans
        (le_mul_of_one_le_right (Real.rpow_nonneg hD₀ _) hExp)).trans_lt hBLo
    linarith only [hGuard.2.1, hb]
  · intro hW
    exact hWidth hDlo hDhi (mul_le_of_le_one_left hD₀ (by norm_num)) le_rfl hW hBHi
  · intro hW
    exact hWidth hDlo hDhi hA.1 hA.2.1 hW hBHi

end QG.Scalar.Dynamics.Radiation
