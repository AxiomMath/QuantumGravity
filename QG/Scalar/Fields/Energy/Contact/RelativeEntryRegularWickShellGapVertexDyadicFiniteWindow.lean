import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicTail

/-! The physical count defect only uses finitely many dyads on a free-energy window. -/

noncomputable section

open Set Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

/-- When the energy cap lies strictly below the shell's first count
floor, its compressed defect vanishes. This uses the original sharp
energy projection. -/
theorem wickVertexDyadic_zero_energy_window {H : Hilbert} (E : Spectrum H)
    (T : Op H) {a d : ℝ} (hd : d < a) (hT : T.comp (E.P (Iio a)) = 0) :
    T.comp (E.P (Iic d)) = 0 := by
  have hQ : (E.P (Iio a)).comp (E.P (Iic d)) = E.P (Iic d) := by
    change E.P (Iio a) * E.P (Iic d) = E.P (Iic d)
    rw [← E.inter _ _ measurableSet_Iio measurableSet_Iic,
      inter_eq_right.mpr (Iic_subset_Iio.mpr hd)]
  calc
    T.comp (E.P (Iic d)) = (T.comp (E.P (Iio a))).comp (E.P (Iic d)) := by
      rw [ContinuousLinearMap.comp_assoc, hQ]
    _ = 0 := by rw [hT, ContinuousLinearMap.zero_comp]

/-- On a fixed bounded free-energy window the original count-cut defects
have finite dyadic support. The common start and the explicit radius
test are uniform over all allowed stage sequences. -/
theorem wickVertexDyadic_energy_finite_support {H : Hilbert} (E : Spectrum H) {ħ : ℝ}
    (hħ : 0 < ħ) (d : ℕ) (J : ℕ → ℝ) (T : ℕ → Op H) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let m (n : ℕ) := ⌊(r n)^2 * (J n)^(-1/8 : ℝ)⌋₊
    let e (n : ℕ) := ħ/(24*r n*ℓ n)
    (∀ n, 3 ≤ J n ∧ J n ≤ 1 + Real.log (1+r n)) →
    (∀ n, (T n).comp (E.P (Iio (e n*((m n : ℝ)+1)))) = 0) →
    ∃ n₀ : ℕ, (∀ n ≥ n₀, ∀ D : ℝ, 0 ≤ D → D^2 < r n →
      (T n).comp (E.P (Iic D)) = 0) ∧
      ∀ D : ℝ, 0 ≤ D → ∃ k : ℕ, ∀ n ≥ k, (T n).comp (E.P (Iic D)) = 0 := by
  intro r ℓ m e hJ hT
  have hrPow : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hr : Tendsto r atTop atTop :=
    hrPow.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n d) tendsto_id)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hr.eventually (wickVertexDyadic_firstFloor_late hħ))
  have hZero (n : ℕ) (hn : n₀ ≤ n) (D : ℝ) (hD : 0 ≤ D) (hRad : D^2 < r n) :
      (T n).comp (E.P (Iic D)) = 0 := by
    have hFirst := hn₀ n hn (J n) (hJ n).1 (hJ n).2
    have hℓ : 0 < ℓ n := by
      unfold ℓ wickVertexDyadicStageLength
      have hLog : 0 ≤ Real.log (J n) := Real.log_nonneg (by linarith [(hJ n).1])
      have hLogLog : 0 ≤ Real.log (1 + Real.log (J n)) := Real.log_nonneg (by linarith)
      linarith
    have hCount := (wickVertexDyadic_countFloors (j := J n) hħ.le (show 0 < r n by unfold r; positivity) hℓ).1
    have hRad' : D < Real.sqrt (r n) := (Real.lt_sqrt hD).2 hRad
    exact wickVertexDyadic_zero_energy_window E (T n)
      (hRad'.trans_le (hFirst.trans hCount)) (hT n)
  refine ⟨n₀, hZero, fun D hD => ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hr.eventually (eventually_gt_atTop (D^2)))
  exact ⟨max n₀ k, fun n hn => hZero n ((le_max_left _ _).trans hn) D hD
    (hk n ((le_max_right _ _).trans hn))⟩

end QG.Scalar.Fields
