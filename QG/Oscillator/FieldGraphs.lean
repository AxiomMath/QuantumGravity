import QG.Oscillator.SparseField

/-! Field and displacement estimates on the full occupation-weight graphs. -/

noncomputable section

open Filter

namespace QG.Oscillator

open ScalarModel QG.Spectral Recognition

variable {g s n : ℕ} {hbar : ℝ} {H : Hilbert}

theorem growth_logSteps {a : ℝ} (ha : 0 ≤ a) : LogSteps (growth (n := n) a) a := by
  intro m i
  let v := shiftLevel m
  have hv : 0 ≤ v := (shiftLevel_pos m).le
  have hstep : shiftLevel (m + step i) = v + 1 := by
    simp only [shiftLevel, level_add_step, Nat.cast_add, Nat.cast_one, v, add_assoc]
  have hd : 0 ≤ Real.sqrt (v + 1) - Real.sqrt v :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one))
  have hprod : (Real.sqrt (v + 1) - Real.sqrt v) *
      (Real.sqrt (v + 1) + Real.sqrt v) = 1 := by
    calc
      _ = (Real.sqrt (v + 1)) ^ 2 - (Real.sqrt v) ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hv]; ring
  have hs : Real.sqrt (1 + (m i : ℝ)) ≤ Real.sqrt (v + 1) + Real.sqrt v :=
    (Real.sqrt_le_sqrt (coord_le_shiftLevel m i)).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  rw [growth, growth, Real.log_exp, Real.log_exp, hstep, ← mul_sub,
    abs_of_nonneg (mul_nonneg ha hd), mul_assoc]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hs hd).trans_eq hprod) ha

theorem growth_cofinite {a : ℝ} (ha : 0 < a) :
    Tendsto (growth (n := n) a) cofinite atTop :=
  Real.tendsto_exp_atTop.comp ((Real.tendsto_sqrt_atTop.comp shiftLevel_cofinite).const_mul_atTop ha)

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))

local notation "W" => weightSpectrum (occupationBasis hh U)

theorem field_weight_graph (R L p : ℝ) (hL : 0 ≤ L) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Resolution g s) (z : Label),
      ‖B.project z.1‖ + ‖B.project z.2‖ ≤ R →
      ∀ d : Occupation (g + s) → ℝ, (∀ i, shiftLevel i ≤ d i) → LogSteps d L →
      ∀ x y : H.E, Graph ((W d).power (p + 1)) x y →
        ∃ u, Graph (fields hh B U z).operator x u ∧ (W d).graphBound p u (C * ‖y‖) := by
  obtain ⟨C, hC, hentry⟩ := fieldEntry_bound hh U R
  let K := (↑(2 * (g + s)) : ℝ) * (C * (Real.exp (2 * L)) ^ p)
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro B z hz d hd hl x y hy
  have hd' (i) : 1 ≤ d i := (shiftLevel_one i).trans (hd i)
  have he (i j) : ‖fieldEntry hh B U z i j‖ ≤ C * d j ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (hentry B z hz i j).trans (mul_le_mul_of_nonneg_left (hd j) hC.le)
  have hr (i j) (h : fieldEntry hh B U z i j ≠ 0) : d i ≤ Real.exp (2 * L) * d j := by
    simpa only [Nat.cast_one, mul_one] using (fieldEntry_shift hh B U z h).ratio hd' hl hL
  obtain ⟨u, hu, v, hv, hnorm⟩ := (fieldEntry_sparse hh B U z).step
    (multClosed _ freqMeas) (fieldEntry_columns hh B U z) hd' hC.le (Real.exp_nonneg _)
    he hr hp hy
  exact ⟨u, hu, v, hv, hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (norm_nonneg _))⟩

theorem field_growth_graph (R a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Resolution g s) (z : Label),
      ‖B.project z.1‖ + ‖B.project z.2‖ ≤ R →
      ∀ x y : H.E, Graph ((W (growth b)).power 1) x y →
        ∃ u, Graph (fields hh B U z).operator x u ∧ (W (growth a)).graphBound 1 u (C * ‖y‖) := by
  obtain ⟨C, hC, hentry⟩ := fieldEntry_bound hh U R
  obtain ⟨D, hD, habs⟩ := growth_absorb (n := g + s) hab 1
  let K := Real.exp a * C * D
  let M := (↑(2 * (g + s)) : ℝ) * K
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro B z hz x y hy
  have he (i j) (h : fieldEntry hh B U z i j ≠ 0) :
      growth a i ^ (1 : ℝ) * ‖fieldEntry hh B U z i j‖ ≤ K * |growth b j ^ (1 : ℝ)| := by
    have hshift : growth a i ≤ Real.exp a * growth a j := by
      simpa only [Nat.cast_one, Real.sqrt_one, mul_one] using
        (fieldEntry_shift hh B U z h).growth_le ha.le
    rw [Real.rpow_one, Real.rpow_one, abs_of_nonneg (growth_pos b j).le]
    calc
      _ ≤ (Real.exp a * growth a j) * (C * shiftLevel j) :=
        mul_le_mul hshift (hentry B z hz i j) (norm_nonneg _)
          (mul_nonneg (Real.exp_nonneg _) (growth_pos _ _).le)
      _ = (Real.exp a * C) * (shiftLevel j * growth a j) := by ring
      _ ≤ (Real.exp a * C) * (D * growth b j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [pow_one] using habs j
      _ = _ := by simp only [K, mul_assoc]
  obtain ⟨u, hu, v, hv, hnorm⟩ := (fieldEntry_sparse hh B U z).graph
    (multClosed _ freqMeas) (fieldEntry_columns hh B U z) (growth_one ha.le)
    (show (0 : ℝ) ≤ 1 by norm_num) hK he hy
  exact ⟨u, hu, v, hv, hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) (norm_nonneg _))⟩

theorem field_growth_displacement (R a : ℝ) (hR : 0 ≤ R) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Resolution g s) (z : Label),
      ‖B.project z.1‖ + ‖B.project z.2‖ ≤ R →
      ∀ x y : H.E, Graph ((W (growth a)).power 1) x y →
        (W (growth a)).graphBound 1 (disp hh B U z x) (C * ‖y‖) := by
  obtain ⟨C, hC, hdisp⟩ := field_displacement_bound hh U R a 1 hR ha.le zero_le_one
  exact ⟨C, hC, fun B => hdisp B (growth a) (growth_one ha.le) (growth_logSteps ha.le) (growth_cofinite ha)⟩

end QG.Oscillator
