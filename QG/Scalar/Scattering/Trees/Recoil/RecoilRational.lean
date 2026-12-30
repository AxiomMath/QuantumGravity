import QG.Scalar.Scattering.Trees.Vertices.Five
import Mathlib.Algebra.Polynomial.BigOperators

/-! Unit-energy recoil in the parameter `r = √(1 - η)`. -/

noncomputable section
open scoped InnerProductSpace Polynomial

namespace QG.Scalar.Scattering
open ScalarModel

/-- The square-root parameter covers the entire canonical recoil interval. -/
theorem recoil_parameter {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - η) ∈ Set.Ioo (0 : ℝ) 1 ∧ η = 1 - (Real.sqrt (1 - η)) ^ 2 := by
  have hpos := sub_pos.mpr hη.2
  have hsq := Real.sq_sqrt hpos.le
  have hnonneg := Real.sqrt_nonneg (1 - η)
  exact ⟨⟨Real.sqrt_pos.mpr hpos, by nlinarith [hη.1]⟩, by linarith⟩

theorem recoil_eta_mem {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    1 - r ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp := hr.1
  have hl := hr.2
  exact ⟨by nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < 1 + r by linarith)],
    by nlinarith [sq_pos_of_pos hp]⟩

private theorem axis_apply (i j : Axis) : axis i j = if j = i then 1 else 0 := by
  simp [axis, PiLp.single_apply]

private theorem inner_space3 (p q : Space3) :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

theorem fiveIn_unit_rational (η : ℝ) : fiveIn 1 η = ![axis 2, -axis 2] := by
  funext j
  fin_cases j <;> simp [fiveIn, fiveShape, signedLegs, nullVec]

theorem fiveOut_unit_rational {r : ℝ} (hr : 0 ≤ r) :
    fiveOut 1 (1 - r ^ 2) = ![(1 - r ^ 2) • axis 1,
      r • axis 0 - ((1 - r ^ 2) / 2) • axis 1,
      (-r) • axis 0 - ((1 - r ^ 2) / 2) • axis 1] := by
  funext j
  fin_cases j <;> simp [fiveOut, fiveShape, signedLegs, nullVec, Real.sqrt_sq hr, sub_eq_add_neg]

/-- Contravariant coordinates of the signed external legs in time-first order. -/
def recoilMomentum (r : ℝ) : PairIndex 2 3 → Form4 :=
  Sum.elim ![![1, 0, 0, 1], ![1, 0, 0, -1]]
    ![![-(1 - r ^ 2), 0, -(1 - r ^ 2), 0],
      ![-(1 + r ^ 2) / 2, -r, (1 - r ^ 2) / 2, 0],
      ![-(1 + r ^ 2) / 2, r, (1 - r ^ 2) / 2, 0]]

private theorem recoil_norm (r y : ℝ) (hy : y ^ 2 = r ^ 2) :
    ‖y • axis 0 - ((1 - r ^ 2) / 2) • axis 1‖ = (1 + r ^ 2) / 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq, inner_space3]
  norm_num [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, axis_apply]
  rw [← pow_two, hy]
  ring

private theorem at4_zero (p : Four) : at4 p 0 = p.1 := rfl
private theorem at4_one (p : Four) : at4 p 1 = p.2 0 := rfl
private theorem at4_two (p : Four) : at4 p 2 = p.2 1 := rfl
private theorem at4_three (p : Four) : at4 p 3 = p.2 2 := rfl

theorem fiveShape_unit_at4 {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (a : PairIndex 2 3) (μ : Index) :
    at4 (fiveShape 1 (1 - r ^ 2) a) μ = recoilMomentum r a μ := by
  have heta := (recoil_eta_mem hr).1
  have hn (i : Axis) : ‖axis i‖ = 1 := by simp [axis]
  have hplus := recoil_norm r r rfl
  have hminus : ‖-(r • axis 0) - ((1 - r ^ 2) / 2) • axis 1‖ = (1 + r ^ 2) / 2 := by
    simpa only [neg_smul] using recoil_norm r (-r) (neg_sq r)
  rw [← fiveShape_signed, fiveIn_unit_rational, fiveOut_unit_rational hr.1.le]
  rcases a with j | j <;> fin_cases j <;> fin_cases μ <;>
    norm_num [at4_zero, at4_one, at4_two, at4_three, recoilMomentum, signedLegs, nullVec,
      axis_apply, hn, norm_smul, Real.norm_eq_abs, abs_of_pos heta, hplus, hminus,
      PiLp.neg_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem at4_add (p q : Four) (μ : Index) :
    at4 (p + q) μ = at4 p μ + at4 q μ := by
  refine Fin.cases ?_ (fun i => ?_) μ <;> rfl

theorem fiveShape_unit_sum_at4 {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (A : Finset (PairIndex 2 3)) (μ : Index) :
    at4 (∑ a ∈ A, fiveShape 1 (1 - r ^ 2) a) μ = ∑ a ∈ A, recoilMomentum r a μ := by
  induction A using Finset.induction_on with
  | empty => refine Fin.cases ?_ (fun i => ?_) μ <;> simp [at4]
  | @insert a A hA ih => simp [Finset.sum_insert hA, at4_add, fiveShape_unit_at4 hr, ih]

theorem five_unit_totals {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    total (fiveIn 1 (1 - r ^ 2)) = (2, 0) ∧ total (fiveOut 1 (1 - r ^ 2)) = (2, 0) := by
  constructor
  · simpa using fiveIn_total 1 (1 - r ^ 2) zero_lt_one
  · simpa using fiveOut_total 1 (1 - r ^ 2) zero_lt_one (recoil_eta_mem hr)

/-- Mass square of a pair of distinct signed legs. -/
def recoilPairSquare (r : ℝ) : PairIndex 2 3 → PairIndex 2 3 → ℝ
  | .inl _, .inl _ => -4
  | .inl _, .inr j | .inr j, .inl _ => if j = 0 then 2 * (1 - r ^ 2) else 1 + r ^ 2
  | .inr i, .inr j => if i = 0 ∨ j = 0 then -2 * (1 - r ^ 2) else -4 * r ^ 2

private theorem minkowski_coordinates (p q : Four) :
    minkowski p q = -(at4 p 0 * at4 q 0) + at4 p 1 * at4 q 1 +
      at4 p 2 * at4 q 2 + at4 p 3 * at4 q 3 := by
  simp only [minkowski, inner_space3]
  simp only [at4_zero, at4_one, at4_two, at4_three]
  ring

private theorem minkowski_unit4 (p : Four) (μ : Index) :
    minkowski p (unit4 μ) = if μ = 0 then -at4 p μ else at4 p μ := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [unit4, minkowski, at4]
  · have h : unit4 i.succ = (0, axis i) := rfl
    rw [h]
    simp only [Fin.succ_ne_zero, ite_false, at4, Fin.cases_succ, minkowski, mul_zero,
      zero_add, inner_space3]
    fin_cases i <;> norm_num [axis_apply]

theorem fiveShape_unit_sum_lower {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (A : Finset (PairIndex 2 3)) (μ : Index) :
    minkowski (∑ a ∈ A, fiveShape 1 (1 - r ^ 2) a) (unit4 μ) =
      if μ = 0 then -(∑ a ∈ A, recoilMomentum r a μ) else ∑ a ∈ A, recoilMomentum r a μ := by
  rw [minkowski_unit4, fiveShape_unit_sum_at4 hr]

theorem fiveShape_unit_pair_square {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {a b : PairIndex 2 3} (hab : a ≠ b) :
    squareMass (fiveShape 1 (1 - r ^ 2)) {a, b} = recoilPairSquare r a b := by
  rw [squareMass, Finset.sum_insert (by simpa using hab), Finset.sum_singleton,
    minkowski_coordinates]
  simp only [at4_add, fiveShape_unit_at4 hr]
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    first | exact (hab rfl).elim | (norm_num [recoilPairSquare, recoilMomentum] <;> ring)

theorem fiveShape_unit_square_compl {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (A : Finset (PairIndex 2 3)) :
    squareMass (fiveShape 1 (1 - r ^ 2)) Aᶜ = squareMass (fiveShape 1 (1 - r ^ 2)) A := by
  have hsum : ∑ a ∈ Aᶜ, fiveShape 1 (1 - r ^ 2) a = -∑ a ∈ A, fiveShape 1 (1 - r ^ 2) a := by
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.sum_compl_add_sum, fiveShape_conserves 1 _ zero_lt_one (recoil_eta_mem hr)]
  simp [squareMass, hsum, minkowski]

/-- Every internal square comes from its two-leg side, using conservation for triples. -/
theorem fiveShape_unit_internal_square {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (A : Finset (PairIndex 2 3)) (hA : A ∈ internal (PairIndex 2 3)) :
    ∃ a b : PairIndex 2 3, a ≠ b ∧ (A = {a, b} ∨ Aᶜ = {a, b}) ∧
      squareMass (fiveShape 1 (1 - r ^ 2)) A = recoilPairSquare r a b := by
  by_cases hc : A.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨a, b, hab, Or.inl rfl, fiveShape_unit_pair_square hr hab⟩
  · have hcard : Fintype.card (PairIndex 2 3) = 5 := by simp [PairIndex]
    have hc' : Aᶜ.card = 2 := by
      have h := (Finset.mem_filter.mp hA).2
      rw [Finset.card_compl]
      omega
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hc'
    refine ⟨a, b, hab, Or.inr hpair, ?_⟩
    rw [← fiveShape_unit_square_compl hr A, hpair, fiveShape_unit_pair_square hr hab]

/-- Denominator of each planar transverse axis before squaring for its tensor. -/
def recoilScreenDenom (r : ℝ) (l : Fin 3) : ℝ := ![1, 1 + r ^ 2, 1 + r ^ 2] l

/-- Polynomial numerator of the planar transverse axis. -/
def recoilScreenAxisNumer (r : ℝ) (l : Fin 3) : Space3 :=
  ![axis 0, (1 - r ^ 2) • axis 0 + (2 * r) • axis 1,
    (1 - r ^ 2) • axis 0 + (-2 * r) • axis 1] l

/-- Spatial tensor after multiplying a canonical unit tensor by `√2` and the squared denominator. -/
def recoilScreenNumer (r : ℝ) (l : Fin 3) : Mat3 :=
  Matrix.of fun i j => recoilScreenDenom r l ^ 2 * axis 2 i * axis 2 j -
    recoilScreenAxisNumer r l i * recoilScreenAxisNumer r l j

theorem recoilScreenDenom_pos (r : ℝ) (l : Fin 3) : 0 < recoilScreenDenom r l := by
  fin_cases l <;> simp [recoilScreenDenom] <;> positivity

theorem fiveScreen_unit_rational {r : ℝ} (hr : 0 ≤ r) (l : Fin 3) :
    fiveScreen (1 - r ^ 2) (.inr l) = spatialPolarization (Matrix.of fun i j =>
      recoilScreenNumer r l i j / (Real.sqrt 2 * recoilScreenDenom r l ^ 2)) := by
  have hscreen : fiveScreen (1 - r ^ 2) (.inr l) =
      plusMode (axis 2) ((recoilScreenDenom r l)⁻¹ • recoilScreenAxisNumer r l) := by
    fin_cases l <;>
      simp [fiveScreen, recoilScreenDenom, recoilScreenAxisNumer, Real.sqrt_sq hr]
  rw [hscreen, plusMode]
  congr 1
  ext i j
  simp only [Matrix.of_apply, recoilScreenNumer, PiLp.smul_apply, smul_eq_mul]
  field_simp [(recoilScreenDenom_pos r l).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

section Polynomial
open Polynomial
local notation "Xq" => (Polynomial.X : ℚ[X])

private theorem degree_one_sub_sq : (1 - Xq ^ 2).natDegree ≤ 2 := by
  exact (natDegree_sub_le _ _).trans (by simp)

private theorem degree_one_add_sq : (1 + Xq ^ 2).natDegree ≤ 2 := by
  exact (natDegree_add_le _ _).trans (by simp)

/-- Coordinate polynomials over the rationals, with the same order and signs as `recoilMomentum`. -/
def recoilMomentumPoly : PairIndex 2 3 → Index → ℚ[X] :=
  Sum.elim ![![1, 0, 0, 1], ![1, 0, 0, -1]]
    ![![-(1 - Xq ^ 2), 0, -(1 - Xq ^ 2), 0],
      ![C (-1 / 2 : ℚ) * (1 + Xq ^ 2), -Xq, C (1 / 2 : ℚ) * (1 - Xq ^ 2), 0],
      ![C (-1 / 2 : ℚ) * (1 + Xq ^ 2), Xq, C (1 / 2 : ℚ) * (1 - Xq ^ 2), 0]]

theorem recoilMomentumPoly_degree (a : PairIndex 2 3) (μ : Index) :
    (recoilMomentumPoly a μ).natDegree ≤ 2 := by
  rcases a with j | j <;> fin_cases j <;> fin_cases μ <;>
    norm_num [recoilMomentumPoly, natDegree_C_mul, degree_one_sub_sq] <;>
    rw [natDegree_sub] <;> exact degree_one_sub_sq

theorem recoilMomentumPoly_eval (r : ℝ) (a : PairIndex 2 3) (μ : Index) :
    (recoilMomentumPoly a μ).eval₂ (algebraMap ℚ ℝ) r = recoilMomentum r a μ := by
  rcases a with j | j <;> fin_cases j <;> fin_cases μ <;>
    norm_num [recoilMomentumPoly, recoilMomentum, eval₂_sub, eval₂_neg, eval₂_mul] <;> ring

theorem fiveShape_unit_sum_polynomial {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (A : Finset (PairIndex 2 3)) (μ : Index) :
    (∑ a ∈ A, recoilMomentumPoly a μ).natDegree ≤ 2 ∧
      (∑ a ∈ A, recoilMomentumPoly a μ).eval₂ (algebraMap ℚ ℝ) r =
        at4 (∑ a ∈ A, fiveShape 1 (1 - r ^ 2) a) μ := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun a _ => recoilMomentumPoly_degree a μ), ?_⟩
  change (eval₂RingHom (algebraMap ℚ ℝ) r) (∑ a ∈ A, recoilMomentumPoly a μ) = _
  rw [map_sum, fiveShape_unit_sum_at4 hr]
  simp only [coe_eval₂RingHom, recoilMomentumPoly_eval]

/-- Pair squares in the same rational parameter, preserving the propagator factors. -/
def recoilPairSquarePoly : PairIndex 2 3 → PairIndex 2 3 → ℚ[X]
  | .inl _, .inl _ => C (-4 : ℚ)
  | .inl _, .inr j | .inr j, .inl _ => if j = 0 then C (2 : ℚ) * (1 - Xq ^ 2) else 1 + Xq ^ 2
  | .inr i, .inr j => if i = 0 ∨ j = 0 then C (-2 : ℚ) * (1 - Xq ^ 2) else C (-4 : ℚ) * Xq ^ 2

theorem recoilPairSquarePoly_degree (a b : PairIndex 2 3) :
    (recoilPairSquarePoly a b).natDegree ≤ 2 := by
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [recoilPairSquarePoly, degree_one_add_sq] <;>
    exact (natDegree_C_mul_le _ _).trans degree_one_sub_sq

theorem recoilPairSquarePoly_eval (r : ℝ) (a b : PairIndex 2 3) :
    (recoilPairSquarePoly a b).eval₂ (algebraMap ℚ ℝ) r = recoilPairSquare r a b := by
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [recoilPairSquarePoly, recoilPairSquare, eval₂_sub, eval₂_mul]

theorem fiveShape_unit_internal_polynomial (A : Finset (PairIndex 2 3))
    (hA : A ∈ internal (PairIndex 2 3)) :
    ∃ p : ℚ[X], p.natDegree ≤ 2 ∧ ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      p.eval₂ (algebraMap ℚ ℝ) r = squareMass (fiveShape 1 (1 - r ^ 2)) A := by
  have hcard : Fintype.card (PairIndex 2 3) = 5 := by simp [PairIndex]
  have hcardA : (if A.card = 2 then A else Aᶜ).card = 2 := by
    split_ifs with h
    · exact h
    · have hbound := (Finset.mem_filter.mp hA).2
      rw [Finset.card_compl]
      omega
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hcardA
  refine ⟨recoilPairSquarePoly a b, recoilPairSquarePoly_degree a b, fun r hr => ?_⟩
  rw [recoilPairSquarePoly_eval, ← fiveShape_unit_pair_square hr hab, ← he]
  split_ifs
  · rfl
  · exact fiveShape_unit_square_compl hr A

/-- Rational polynomial for a planar screen axis denominator. -/
def recoilScreenDenomPoly (l : Fin 3) : ℚ[X] := ![1, 1 + Xq ^ 2, 1 + Xq ^ 2] l

theorem recoilScreenDenomPoly_degree (l : Fin 3) : (recoilScreenDenomPoly l).natDegree ≤ 2 := by
  fin_cases l <;> simp [recoilScreenDenomPoly]

theorem recoilScreenDenomPoly_eval (r : ℝ) (l : Fin 3) :
    (recoilScreenDenomPoly l).eval₂ (algebraMap ℚ ℝ) r = recoilScreenDenom r l := by
  fin_cases l <;> simp [recoilScreenDenomPoly, recoilScreenDenom]

private def screenAxisPoly (l : Fin 3) (i : Axis) : ℚ[X] :=
  ![![1, 0, 0], ![1 - Xq ^ 2, C (2 : ℚ) * Xq, 0], ![1 - Xq ^ 2, C (-2 : ℚ) * Xq, 0]] l i

private theorem screenAxisPoly_degree (l : Fin 3) (i : Axis) : (screenAxisPoly l i).natDegree ≤ 2 := by
  fin_cases l <;> fin_cases i <;> norm_num [screenAxisPoly, degree_one_sub_sq]

private theorem screenAxisPoly_eval (r : ℝ) (l : Fin 3) (i : Axis) :
    (screenAxisPoly l i).eval₂ (algebraMap ℚ ℝ) r = recoilScreenAxisNumer r l i := by
  fin_cases l <;> fin_cases i <;>
    norm_num [screenAxisPoly, recoilScreenAxisNumer, axis_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, eval₂_sub, eval₂_mul]

/-- Rational polynomial numerator for each spatial tensor entry. -/
def recoilScreenNumerPoly (l : Fin 3) (i j : Axis) : ℚ[X] :=
  recoilScreenDenomPoly l ^ 2 * C (if i = 2 then 1 else 0) * C (if j = 2 then 1 else 0) -
    screenAxisPoly l i * screenAxisPoly l j

theorem recoilScreenNumerPoly_degree (l : Fin 3) (i j : Axis) :
    (recoilScreenNumerPoly l i j).natDegree ≤ 4 := by
  unfold recoilScreenNumerPoly
  have hp : (recoilScreenDenomPoly l ^ 2).natDegree ≤ 4 :=
    natDegree_pow_le_of_le 2 (recoilScreenDenomPoly_degree l)
  apply (natDegree_sub_le _ _).trans
  exact max_le
    ((natDegree_mul_C_le _ _).trans ((natDegree_mul_C_le _ _).trans hp))
    (natDegree_mul_le_of_le (screenAxisPoly_degree l i) (screenAxisPoly_degree l j))

theorem recoilScreenNumerPoly_eval (r : ℝ) (l : Fin 3) (i j : Axis) :
    (recoilScreenNumerPoly l i j).eval₂ (algebraMap ℚ ℝ) r = recoilScreenNumer r l i j := by
  simp [recoilScreenNumerPoly, recoilScreenNumer, eval₂_sub, eval₂_mul, eval₂_pow,
    recoilScreenDenomPoly_eval, screenAxisPoly_eval, axis_apply, apply_ite]

theorem fiveScreen_unit_spatial_polynomial {r : ℝ} (hr : 0 ≤ r) (l : Fin 3) (i j : Axis) :
    (fiveScreen (1 - r ^ 2) (.inr l)).1 i.succ j.succ =
      ↑((recoilScreenNumerPoly l i j).eval₂ (algebraMap ℚ ℝ) r /
        (Real.sqrt 2 * ((recoilScreenDenomPoly l).eval₂ (algebraMap ℚ ℝ) r) ^ 2)) := by
  rw [fiveScreen_unit_rational hr, recoilScreenNumerPoly_eval, recoilScreenDenomPoly_eval]
  rfl

end Polynomial

end QG.Scalar.Scattering
