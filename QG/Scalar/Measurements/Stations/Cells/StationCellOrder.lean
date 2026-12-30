import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Maximal minor size and the first nonvanishing coefficient at the cell centre. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationCellOrder_existsDerivative {R t : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo (-R) R)) (ht : t ∈ Ioo (-R) R) (hn : f t ≠ 0) :
    ∃ n : ℕ, iteratedDeriv n f 0 ≠ 0 := by
  by_contra! h
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR, hR⟩
  have hOrder : analyticOrderAt f 0 = ⊤ := by
    apply top_unique
    apply ENat.forall_natCast_le_iff_le.mp
    intro n _
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf 0 h0)).mpr fun j _ => h j
  have he := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo h0
    (analyticOrderAt_eq_top.mp hOrder)
  exact hn (he ht)

/-- At maximal minor size, all smaller orders than the first nonzero
derivative vanish throughout the parameter set. -/
theorem stationCellOrder {P ρ ι : Type} [Fintype ρ] {U : Set P} (hU : U.Nonempty)
    {R : ℝ} (hR : 0 < R) (A : P × ℝ → Matrix ρ ι ℝ)
    (hA : ∀ d, ∀ (r : Fin d → ρ) (c : Fin d → ι), ∀ p ∈ U,
      AnalyticOnNhd ℝ (fun t => ((A (p, t)).submatrix r c).det) (Set.Ioo (-R) R)) :
    ∃ d ≤ Fintype.card ρ, ∃ (r : Fin d → ρ) (c : Fin d → ι) (m : ℕ),
      (∀ p ∈ U, ∀ t ∈ Set.Ioo (-R) R, ∀ (r' : Fin (d + 1) → ρ) (c' : Fin (d + 1) → ι),
        ((A (p, t)).submatrix r' c').det = 0) ∧
      (∀ (r' : Fin d → ρ) (c' : Fin d → ι), ∀ p ∈ U, ∀ j < m,
        iteratedDeriv j (fun t => ((A (p, t)).submatrix r' c').det) 0 = 0) ∧
      ∃ p ∈ U, iteratedDeriv m (fun t => ((A (p, t)).submatrix r c).det) 0 ≠ 0 := by
  classical
  let NonzeroMinor (d : ℕ) : Prop :=
    ∃ (r : Fin d → ρ) (c : Fin d → ι), ∃ p ∈ U, ∃ t ∈ Ioo (-R) R,
      ((A (p, t)).submatrix r c).det ≠ 0
  have hEmpty : NonzeroMinor 0 := by
    obtain ⟨p, hp⟩ := hU
    refine ⟨Fin.elim0, Fin.elim0, p, hp, 0, ⟨neg_lt_zero.mpr hR, hR⟩, ?_⟩
    rw [Matrix.det_fin_zero]
    exact one_ne_zero
  have hDim (d : ℕ) (hd : NonzeroMinor d) : d ≤ Fintype.card ρ := by
    obtain ⟨r, c, p, -, t, -, hn⟩ := hd
    have hInjective : Function.Injective r := by
      intro i j hij
      by_contra hne
      apply hn
      apply Matrix.det_zero_of_row_eq hne
      funext k
      simp only [Matrix.submatrix_apply, hij]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective r hInjective
  let d := Nat.findGreatest NonzeroMinor (Fintype.card ρ)
  have hd : d ≤ Fintype.card ρ := Nat.findGreatest_le _
  have hMinor : NonzeroMinor d := Nat.findGreatest_spec (Nat.zero_le _) hEmpty
  have hHigher (p : P) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Ioo (-R) R)
      (r : Fin (d + 1) → ρ) (c : Fin (d + 1) → ι) : ((A (p, t)).submatrix r c).det = 0 := by
    by_contra hn
    have h : NonzeroMinor (d + 1) := ⟨r, c, p, hp, t, ht, hn⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self d) (hDim _ h) h
  let NonzeroDerivative (j : ℕ) : Prop :=
    ∃ (r : Fin d → ρ) (c : Fin d → ι), ∃ p ∈ U,
      iteratedDeriv j (fun t => ((A (p, t)).submatrix r c).det) 0 ≠ 0
  have hDerivative : ∃ j, NonzeroDerivative j := by
    obtain ⟨r, c, p, hp, t, ht, hn⟩ := hMinor
    obtain ⟨j, hj⟩ := stationCellOrder_existsDerivative hR (hA d r c p hp) ht hn
    exact ⟨j, r, c, p, hp, hj⟩
  let m := Nat.find hDerivative
  obtain ⟨r, c, p, hp, hn⟩ := Nat.find_spec hDerivative
  refine ⟨d, hd, r, c, m, hHigher, ?_, p, hp, hn⟩
  intro r' c' p' hp' j hj
  by_contra hne
  exact Nat.find_min hDerivative hj ⟨r', c', p', hp', hne⟩


end QG.Scalar.Measurements.Stations
