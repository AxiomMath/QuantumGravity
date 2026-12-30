import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedGroup

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson
open scoped Classical

namespace QG.Scalar.Fields

open private retained_row_energy_le from QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum
open private energy_marginal from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalCoverage

set_option autoImplicit false

private theorem retained_test_group_energy {c : Constants} {C R₀ : ℝ}
    (hC : 1 ≤ C) (hR₀ : Real.exp 1 ≤ R₀)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (i : ResponseRetainedRow) {n : ℕ} (k : Shell n) (spin : Spins n)
    (h : responseRetainedTest c C R₀ patch i k spin) :
    (freeTotal c.hbar k).1 ≤
      (c.mass * max (C^2) (2 * C^(5/3 : ℝ) + 16*C + 1)) * r i.2.1 ^ (5/3 : ℝ) := by
  let a := r i.2.1
  let d : ℝ := 2 ^ i.2.2
  let K := max (C^2) (2 * C^(5/3 : ℝ) + 16*C + 1)
  have hK : 0 ≤ K := (sq_nonneg C).trans (le_max_left _ _)
  have hC₀ := zero_lt_one.trans_le hC
  have hMass : 0 ≤ c.mass := Real.sqrt_nonneg _
  have haExp : Real.exp 1 ≤ a := hR₀.trans h.1
  have ha : 1 ≤ a := by
    rw [← Real.exp_zero]
    exact (Real.exp_le_exp.mpr (by norm_num)).trans haExp
  have ha₀ := zero_le_one.trans ha
  have haPow : a ≤ a^(5/3 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ha (show (1 : ℝ) ≤ 5/3 by norm_num)
  refine (retained_row_energy_le C R₀ patch i k spin h).trans ?_
  change max 0 (c.mass * (if i.1 = 2 then
    2*d + 16*(C*(a / Real.sqrt (Real.log a))) + a^(56/100 : ℝ) else C*d)) ≤
    (c.mass * K) * a^(5/3 : ℝ)
  rw [mul_assoc]
  apply max_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ hMass
  unfold responseRetainedTest at h
  by_cases hi : i.1 = 2
  · simp only [hi, ite_true] at h ⊢
    have hd₀ : 0 ≤ d := by dsimp only [d]; positivity
    have hd : d ^ (3/5 : ℝ) ≤ C*a := h.2.2.1
    have hdPrice : d ≤ C^(5/3 : ℝ) * a^(5/3 : ℝ) := by
      have hd' := Real.rpow_le_rpow (Real.rpow_nonneg hd₀ _) hd (by norm_num : (0:ℝ) ≤ 5/3)
      rwa [← Real.rpow_mul hd₀, show (3/5 : ℝ)*(5/3) = 1 by norm_num, Real.rpow_one,
        Real.mul_rpow hC₀.le ha₀] at hd'
    have hLog : 1 ≤ Real.log a :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos _) haExp)
    have hRoot : 1 ≤ Real.sqrt (Real.log a) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hLog
    have hRatio : a / Real.sqrt (Real.log a) ≤ a^(5/3 : ℝ) :=
      (div_le_self ha₀ hRoot).trans haPow
    calc
      _ ≤ 2 * (C^(5/3 : ℝ) * a^(5/3 : ℝ)) + 16 * (C * a^(5/3 : ℝ)) + a^(5/3 : ℝ) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdPrice (by norm_num))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRatio hC₀.le) (by norm_num)))
          (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))
      _ = (2 * C^(5/3 : ℝ) + 16*C + 1) * a^(5/3 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha₀ _)
  · simp only [hi, ite_false] at h ⊢
    have hd : d ≤ a^(5/3 : ℝ)*C := (div_le_iff₀ hC₀).mp h.2.1
    calc
      _ ≤ C*(a^(5/3 : ℝ)*C) := mul_le_mul_of_nonneg_left hd hC₀.le
      _ = C^2*a^(5/3 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha₀ _)

/-- A common ordinary-energy cutoff at the original price index fixes
the entire retained group. -/
theorem response_retained_group_energy {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {C : ℝ} (hC : 1 ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ {R₀ : ℝ}, Real.exp 1 ≤ R₀ →
      ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (R : ℝ)
        (order : ResponseRetainedRow ≃ ℕ) (v : x.H.E) (j : ℕ),
      let g := responseRetainedGroup S C R₀ patch R order v j
      x.F.energy.P (Iic (D * r j^(5/3 : ℝ))) g = g := by
  let D := c.mass * max (C^2) (2 * C^(5/3 : ℝ) + 16*C + 1)
  have hMass : 0 ≤ c.mass := Real.sqrt_nonneg _
  refine ⟨D, mul_nonneg hMass ((sq_nonneg C).trans (le_max_left _ _)), ?_⟩
  intro R₀ hR₀ patch R order v j g
  let A := responseRetainedObservable c C R₀ patch
  let σ := A.spectral S
  let J : Set (ℝ × (ResponseRetainedRow → Prop)) := Prod.fst ⁻¹' Iic (D * r j^(5/3 : ℝ))
  let P := x.F.energy.P (Iic (D * r j^(5/3 : ℝ)))
  let index (i : Fin 3 × ℤ) : ResponseRetainedRow := (i.1, j, i.2)
  let row := responseRetainedVector S C R₀ patch R order v
  have hRow (i : Fin 3 × ℤ) : P (row (index i)) = row (index i) := by
    let E := responseRetainedEvent R order (index i)
    have hJ : MeasurableSet J := measurable_fst measurableSet_Iic
    have hE : MeasurableSet E := responseRetainedEvent_measurable R order _
    change x.F.energy.P _ (σ.P E v) = σ.P E v
    rw [← energy_marginal S C R₀ patch hF measurableSet_Iic]
    change ((σ.P J * σ.P E) v) = σ.P E v
    rw [← σ.inter J E hJ hE]
    apply S.ext
    intro n
    filter_upwards [A.event S _ (hJ.inter hE) v n, A.event S _ hE v n] with k hL hR
    funext spin
    rw [hL, hR]
    by_cases h : A.value k spin ∈ E
    · have hMem : A.value k spin ∈ J :=
        retained_test_group_energy hC hR₀ patch (index i) k spin
          (responseRetainedEvent_test R order (index i) h).2
      simp [h, hMem]
    · simp [h]
  have hIndex : Function.Injective index := by
    intro i l h
    exact Prod.ext (congrArg (fun q : ResponseRetainedRow => q.1) h)
      (congrArg (fun q : ResponseRetainedRow => q.2.2) h)
  have hSum : HasSum (fun i => row (index i)) g :=
    ((responseRetained_high_split S C R₀ patch R order hF v).summable.comp_injective hIndex).hasSum
  exact ((hSum.mapL P).congr_fun fun i => (hRow i).symm).unique hSum

end QG.Scalar.Fields
