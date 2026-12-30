import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn
import QG.Scalar.Integration.Calibration.QuadraticEnergyIteration

/-! Wick insertions and actions on columns at the moving incident scale. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open Boson.Removal (graphInverse_iff)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private thirdEnergyDifference from QG.Scalar.Integration.Calibration.QuadraticEnergyIteration

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale} {p : ℕ → ℝ} {u : ℕ → H.E}
  {P : ℕ → WickForm} {K : ℕ → ℕ → ℝ}

/-- A Wick insertion spends one order of the shifted energy graph and
therefore one factor of the incident radius. -/
theorem ScaleColumn.wick_insert (hu : ScaleColumn E s p u) (S : Sectors H) (B : WhiteBasis)
    (hE : E.nonnegative) (hK : ∀ᶠ n in atTop, (P n).GraphControl S B E (K n))
    (hSize : ∀ j ε, 0 < (ε : ℝ) → ∀ᶠ n in atTop, K n j ≤ (s.L n)^ε) :
    ∃ v : ℕ → H.E, ScaleColumn E s (s.R * p) v ∧
      ∀ᶠ n in atTop, Graph ((P n).stoneSpectrum S B).operator (u n) (v n) := by
  classical
  let G (n : ℕ) := ∃ y, Graph ((P n).stoneSpectrum S B).operator (u n) y
  let v (n : ℕ) := if h : G n then h.choose else 0
  obtain ⟨_, _, hFirst⟩ := hu.2 1 1 zero_lt_one
  have hGraph : ∀ᶠ n in atTop, Graph ((P n).stoneSpectrum S B).operator (u n) (v n) := by
    filter_upwards [hK, hFirst] with n hKn hInput
    obtain ⟨z, hz, _⟩ := hInput 1 le_rfl
    obtain ⟨T, _, _, _, _, _, hT, _, _⟩ := hKn 0
    have hEq := (graphInverse_iff hE 1 _ _).mp hz
    have hn : G n := ⟨T z, by rw [hEq]; exact hT z⟩
    simpa only [v, dite_eq_left hn] using hn.choose_spec
  refine ⟨v, ⟨?_, ?_⟩, hGraph⟩
  · filter_upwards [s.range, hu.1] with n hr hp
    exact mul_nonneg (zero_le_one.trans hr.1) hp
  · intro m ε hε
    let δ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨C, hC, hInput⟩ := hu.2 (m+1) δ hδ
    have hSmall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m+1), K n j ≤ (s.L n)^δ :=
      (eventually_all_finset (Finset.range (m+1))).mpr (fun j _ => hSize j δ hδ)
    refine ⟨C, hC, ?_⟩
    filter_upwards [s.range, hK, hGraph, hInput, hSmall] with n hr hKn hv hInput hSmall j hj
    have hL : 0 < s.L n := (zero_lt_one.trans_le hr.1).trans_le hr.2
    obtain ⟨z, hz, hzN⟩ := hInput (j+1) (Nat.succ_le_succ hj)
    apply bound_enlarge (hKn.insert_bound hE j hz hv)
    calc
      _ ≤ (s.L n)^δ * ((s.R n)^(j+1) * (C * (s.L n)^δ * p n)) :=
        mul_le_mul (hSmall j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) hzN
          (norm_nonneg _) (Real.rpow_nonneg hL.le _)
      _ = _ := by
        have hLoss : (s.L n)^δ * (s.L n)^δ = (s.L n)^ε := by
          rw [← Real.rpow_add hL, show δ + δ = ε from add_halves ε]
        change _ = (s.R n)^j * (C * (s.L n)^ε * (s.R n * p n))
        rw [← hLoss, pow_succ]
        ring

/-- Scalar third differences give polynomial Wick propagation, allowing
the action at a fixed date to retain the incident price. -/
theorem ScaleColumn.wick_action (hu : ScaleColumn E s p u) (S : Sectors H) (B : WhiteBasis)
    (hE : E.nonnegative) (hK : ∀ᶠ n in atTop, (P n).GraphControl S B E (K n))
    (hSize : ∀ j ε, 0 < (ε : ℝ) → ∀ᶠ n in atTop, K n j ≤ (s.L n)^ε)
    (hThird : ∀ᶠ n in atTop, ∀ r t : ℝ, ∃ z : ℂ, ∀ v ∈ (E.power 1).domain,
      thirdEnergyDifference E ((P n).action S B) r t v = z • v) (τ : ℝ) :
    ScaleColumn E s p (fun n => (P n).action S B τ (u n)) := by
  refine ⟨hu.1, ?_⟩
  intro m ε hε
  let δ := ε / (3*(m : ℝ)+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδm : δ * (3*(m : ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C, hC, hInput⟩ := hu.2 m δ hδ
  let T := 3*((m : ℝ)+2)*|τ| + 5
  have hT : 1 ≤ T := (show (1 : ℝ) ≤ 5 by norm_num).trans (le_add_of_nonneg_left (by positivity))
  let D := 4*T^3*Real.exp 2
  have hD : 0 ≤ D := by unfold D; positivity
  have hSmall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m+1), K n j ≤ (s.L n)^δ :=
    (eventually_all_finset (Finset.range (m+1))).mpr (fun j _ => hSize j δ hδ)
  refine ⟨D^m*C, mul_nonneg (pow_nonneg hD _) hC, ?_⟩
  filter_upwards [s.large.eventually_ge_atTop (1 : ℝ), hK, hThird, hInput, hSmall]
    with n hL hKn hThird hInput hSmall j hj
  let X := (s.L n)^δ
  have hX : 1 ≤ X := Real.one_le_rpow hL hδ.le
  have hX₀ := zero_le_one.trans hX
  let N := ∑ i ∈ Finset.range (j+1), K n i
  have hN : N ≤ ((j : ℝ)+1)*X := by
    calc
      N ≤ ∑ _ ∈ Finset.range (j+1), X := by
        apply Finset.sum_le_sum
        intro i hi
        exact hSmall i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_succ hj)))
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hBase : 1 + N ≤ ((m : ℝ)+2)*X := calc
    _ ≤ X + ((j : ℝ)+1)*X := add_le_add hX hN
    _ = ((j : ℝ)+2)*X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hj) le_rfl) hX₀
  have hPrice : 3*(1+N)*|τ| + 5 ≤ T*X := calc
    _ ≤ 3*(((m : ℝ)+2)*X)*|τ| + 5*X := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBase (by norm_num)) (abs_nonneg τ))
      (le_mul_of_one_le_right (by norm_num) hX)
    _ = _ := by unfold T; ring
  have hN₀ : 0 ≤ N := Finset.sum_nonneg fun i _ => hKn.nonneg i
  have hFactor : (4*(3*(1+N)*|τ|+5)^3*Real.exp 2)^j ≤ (4*(T*X)^3*Real.exp 2)^m := by
    have hTop : 1 ≤ 4*(T*X)^3*Real.exp 2 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hT hX))) (Real.one_le_exp (by norm_num))
    have h₁ : 0 ≤ 4*(3*(1+N)*|τ|+5)^3*Real.exp 2 := by positivity
    have h₂ : 4*(3*(1+N)*|τ|+5)^3*Real.exp 2 ≤ 4*(T*X)^3*Real.exp 2 := by
      gcongr
    exact (pow_le_pow_left₀ h₁ h₂ j).trans (pow_le_pow_right₀ hTop hj)
  obtain ⟨z, hz, hzN⟩ := hInput j hj
  apply bound_enlarge (QG.Scalar.Integration.wickPowerPolynomial_of_scalarThirdDifference S B (P n) hE hKn hThird j τ hz)
  calc
    _ ≤ (4*(T*X)^3*Real.exp 2)^m * ((s.R n)^j * (C * X * p n)) :=
      mul_le_mul hFactor hzN (norm_nonneg _) (by positivity)
    _ = _ := by
      have hLoss : (X^3)^m * X = (s.L n)^ε := by
        change (((s.L n)^δ)^3)^m * (s.L n)^δ = _
        rw [← pow_mul, ← pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hL)]
        push_cast
        rw [hδm]
      rw [show 4*(T*X)^3*Real.exp 2 = D*X^3 by unfold D; ring, mul_pow, ← hLoss]
      ring

end QG.Scalar.Fields
