import QG.Scalar.Scattering.PairComparison.PairProfile
import QG.Scalar.Scattering.PairComparison.PairTransfer
import QG.Scalar.Scattering.PhaseSpace.PairMass
import QG.Scalar.Scattering.LateTime.Groups.PairSource

/-! Split the two-leg currents of the four-point tree at half the rest
mass squared. Small denominators carry a correspondingly slow transfer. -/

noncomputable section
open scoped Classical Matrix.Norms.Frobenius InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

local notation "I₄" => PairIndex 2 2

def pairParameters (c : Constants) (m x : ℝ) (k : I₄ → Four) (u : I₄ → Mode) :
    PairParameters :=
  let J (A : Finset I₄) := deDonder (squareMass k A)
    (coefficient A (euler c ∘ partialTree c k u 0))
  let slow (A : Finset I₄) := A ∈ internal I₄ ∧ |squareMass k A| < m^2 / 2
  (k, u, (fun A => if m^2 / 2 ≤ |squareMass k A| then J A else 0),
    (fun A => if slow A then x⁻¹ • ∑ i ∈ A, k i else 0),
    (fun A => if slow A then (x^2 : ℝ) • J A else 0))

private theorem transfer_phase (x : ℝ) (hx : x ≠ 0) (a X : Four) :
    minkowski (x⁻¹ • a) (x • X) = minkowski a X := by
  simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
    real_inner_smul_right]
  field_simp

private theorem pairPlane_split (c : Constants) (m x : ℝ) (hx : x ≠ 0)
    (k : I₄ → Four) (u : I₄ → Mode) (t : I₄ → ℝ) :
    pairPlane (pairParameters c m x k u) x x t =
      partialTree c k u 1 (fun i => x * t i) := by
  funext X
  have hlinear : partialTree c k u 0 (fun i => x * t i) X =
      x • (∑ i, insertWave k {i} (u i) t X) := by
    simp only [partialTree, insertWave, Finset.prod_singleton, Finset.smul_sum, smul_smul]
  rw [pairPlane, partialTree]
  dsimp only
  rw [hlinear]
  refine congrArg₂ (· + ·) rfl ?_
  apply Finset.sum_congr rfl
  intro A hA
  have hcard : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
  have hint : A ∈ internal I₄ := by simp [internal, hcard, PairIndex]
  have hprod : (∏ i ∈ A, x * t i) = x^2 * ∏ i ∈ A, t i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  by_cases hs : |squareMass k A| < m^2 / 2
  · simp only [pairParameters, insertWave, hint, hs, true_and, ite_true,
      ite_eq_right (not_le_of_gt hs), smul_zero, zero_add, transfer_phase x hx, hprod]
    rw [smul_comm (cis _) (x^2), smul_smul, mul_comm]
  · simp only [pairParameters, insertWave, hs, and_false, ite_false,
      ite_eq_left (le_of_not_gt hs), smul_zero, add_zero, hprod, smul_smul]

theorem pairProfile_tree (c : Constants) (m x : ℝ) (hx : x ≠ 0)
    (k : I₄ → Four) (u : I₄ → Mode) :
    pairProfile c (pairParameters c m x k u) x x = (x^4 : ℝ) • tree c k u := by
  have hcard : Fintype.card I₄ - 3 = 1 := by simp [PairIndex]
  have hpow : (∏ _i : I₄, x) = x^4 := by simp [PairIndex]
  have he := coefficient_diagonal Finset.univ (lagrangian c ∘ partialTree c k u 1)
    (fun _ => x) (fun _ => hx)
  rw [hpow] at he
  simpa only [pairProfile, tree, hcard, Function.comp_def, pairPlane_split c m x hx] using he

end QG.Scalar.Scattering
