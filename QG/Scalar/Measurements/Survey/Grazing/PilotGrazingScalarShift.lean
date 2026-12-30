import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeries

/-! Shift the order-zero scalar term into order one in the finite grazing series. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MvPolynomial Finset Set

set_option autoImplicit false

local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Poly" => MvPolynomial (Fin 3) ℂ

open private grazingEquationEval from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEquation

set_option maxHeartbeats 1400000

/-- The order-one correction absorbs the central scalar term with the same packet. -/
theorem pilotGrazingScalarShift {τ : Type} [DecidableEq τ] {l b K L : ℝ} {k n : ℕ}
    (hl : 1 ≤ l) (hk : 1 ≤ k) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (q : ℝ → ℕ → τ → Poly) (u : ℕ → τ → Poly) (a : τ)
    (hu : u 0 a = 0)
    (hq : ∀ e ≤ k, q 0 e = u e ∧ (∀ t j, (q t e j).totalDegree ≤ n+e*(k+2)) ∧
      ∀ t ∈ Icc (-b) b, ∀ j h, ‖coeff h (q t e j)‖ ≤ K ∧
        DifferentiableAt ℝ (fun s => coeff h (q s e j)) t)
    (hsmall : ∀ t ∈ Icc (-b) b, ∀ h, l * ‖coeff h (q t 0 a)‖ ≤ L) :
    ∃ v : ℝ → ℕ → τ → Poly, (∀ e ≤ k, v 0 e = u e ∧
      (∀ t j, (v t e j).totalDegree ≤ n+e*(k+2)) ∧
      ∀ t ∈ Icc (-b) b, ∀ j h, ‖coeff h (v t e j)‖ ≤ K + L ∧
        DifferentiableAt ℝ (fun s => coeff h (v s e j)) t) ∧
    (∀ t, v t 0 a = 0) ∧
    ∀ t (y p : Space3) (Z : Mat) j x,
      pilotGrazingSeries l y p Z (v t) k j x = pilotGrazingSeries l y p Z (q t) k j x := by
  let v (t : ℝ) (e : ℕ) (j : τ) : Poly :=
    if j = a then
      match e with
      | 0 => 0
      | 1 => q t 1 a + (l : ℂ) • q t 0 a
      | e + 2 => q t (e + 2) j
    else q t e j
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hInit : q 0 0 a = 0 := (congrFun (hq 0 (Nat.zero_le k)).1 a).trans hu
  have hKeep (e : ℕ) (he : e ≤ k) (j : τ) :
      q 0 e j = u e j ∧ (∀ t, (q t e j).totalDegree ≤ n+e*(k+2)) ∧
        ∀ t ∈ Icc (-b) b, ∀ h, ‖coeff h (q t e j)‖ ≤ K + L ∧
          DifferentiableAt ℝ (fun s => coeff h (q s e j)) t := by
    obtain ⟨hI, hDegree, hCoeff⟩ := hq e he
    refine ⟨congrFun hI j, fun t => hDegree t j, ?_⟩
    intro t ht h
    exact ⟨(hCoeff t ht j h).1.trans (le_add_of_nonneg_right (zero_le_one.trans hL)),
      (hCoeff t ht j h).2⟩
  have hData (e : ℕ) (he : e ≤ k) (j : τ) :
      v 0 e j = u e j ∧ (∀ t, (v t e j).totalDegree ≤ n+e*(k+2)) ∧
        ∀ t ∈ Icc (-b) b, ∀ h, ‖coeff h (v t e j)‖ ≤ K + L ∧
          DifferentiableAt ℝ (fun s => coeff h (v s e j)) t := by
    by_cases hj : j = a
    · subst j
      rcases e with _ | (_ | e)
      · refine ⟨by simp [v, hu], ?_, ?_⟩
        · intro t
          simp [v]
        · intro t ht h
          simp [v, show 0 ≤ K + L by linarith]
      · refine ⟨?_, ?_, ?_⟩
        · simpa [v, hInit] using congrFun (hq 1 hk).1 a
        · intro t
          simp only [v, ite_eq_left rfl]
          have hDeg₀ : (q t 0 a).totalDegree ≤ n := by
            simpa using (hq 0 (Nat.zero_le k)).2.1 t a
          exact (totalDegree_add _ _).trans (max_le ((hq 1 hk).2.1 t a)
            ((totalDegree_smul_le _ _).trans (hDeg₀.trans (Nat.le_add_right _ _))))
        · intro t ht h
          have h₀ := (hq 0 (Nat.zero_le k)).2.2 t ht a h
          have h₁ := (hq 1 hk).2.2 t ht a h
          simp only [v, ite_eq_left rfl, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            MvPolynomial.coeff_smul]
          refine ⟨(norm_add_le _ _).trans (add_le_add h₁.1 ?_), h₁.2.add (h₀.2.const_smul (l : ℂ))⟩
          simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl₀] using
            hsmall t ht h
      · simpa [v] using hKeep (e + 2) he a
    · simpa [v, hj] using hKeep e he j
  refine ⟨v, ?_, fun t => by simp [v], ?_⟩
  · exact fun e he => ⟨funext fun j => (hData e he j).1, fun t j => (hData e he j).2.1 t,
      fun t ht j => (hData e he j).2.2 t ht⟩
  · intro t y p Z j x
    by_cases hj : j = a
    · subst j
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      let ε : ℂ := ((l⁻¹ : ℝ) : ℂ)
      let W : Poly →ₗ[ℂ] ℂ :=
        (((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (x-y)) •
          grazingEquationEval Z (fun i => (l • (x-y)) i)
      have hCancel : ε * (l : ℂ) = 1 := by
        dsimp only [ε]
        rw [Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hl₀.ne')]
      change (∑ e ∈ range (r+1+1), ε^e * W (v t e a)) =
        ∑ e ∈ range (r+1+1), ε^e * W (q t e a)
      rw [sum_range_succ' (fun e => ε^e * W (v t e a)) (r+1),
        sum_range_succ' (fun e => ε^e * W (q t e a)) (r+1),
        sum_range_succ' (fun e => ε^(e+1) * W (v t (e+1) a)) r,
        sum_range_succ' (fun e => ε^(e+1) * W (q t (e+1) a)) r]
      simp only [v, ite_eq_left rfl, map_zero, map_add, map_smul, zero_add, pow_zero, pow_one,
        one_mul, smul_eq_mul, mul_add, ← mul_assoc ε (l : ℂ), hCancel, add_zero, add_assoc]
    · simp only [pilotGrazingSeries, v, ite_eq_right hj]

end QG.Scalar.Measurements.Stations
