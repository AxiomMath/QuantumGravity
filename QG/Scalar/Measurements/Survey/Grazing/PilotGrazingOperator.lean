import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWord

/-! Finite sums of matrix-valued left-ordered words on the grazing envelopes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial Set
open scoped Matrix
open private grazingEquationEval grazingEquationEval_apply
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEquation

set_option autoImplicit false
set_option maxHeartbeats 400000

local notation "coeff " a:arg p:arg => AddMonoidAlgebra.coeff p a

variable {ι τ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype κ]

def pilotGrazingOperator (Z : Matrix ι ι ℂ) (u v : κ → List ι) (d : κ → Matrix τ τ ℂ)
    (p : τ → MvPolynomial ι ℂ) (a : τ) :=
  ∑ j, ∑ b, d j a b • pilotGrazingWord Z (u j) (v j) (p b)

theorem pilotGrazingOperator_continuous {s : Set ℝ} (Z : ℝ → Matrix ι ι ℂ)
    (u v : κ → List ι) (d : ℝ → κ → Matrix τ τ ℂ) (p : ℝ → τ → MvPolynomial ι ℂ)
    (hZ : ∀ i j, ContinuousOn (fun t => Z t i j) s)
    (hd : ∀ j a b, ContinuousOn (fun t => d t j a b) s)
    (hp : ∀ b m, ContinuousOn (fun t => coeff m (p t b)) s) :
    ∀ a m, ContinuousOn (fun t => coeff m (pilotGrazingOperator (Z t) u v (d t) (p t) a)) s := by
  intro a m
  simp only [pilotGrazingOperator, coeff_sum, coeff_smul, smul_eq_mul]
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun b _ => ?_
  exact (hd j a b).mul (pilotGrazingWord_continuous Z (u j) (v j) (fun t => p t b) hZ (hp b) m)

theorem pilotGrazingOperator_bounds (ι τ κ : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype κ]
    (n r : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ K ≥ (1:ℝ), ∀ (Z : Matrix ι ι ℂ) (u v : κ → List ι) (d : κ → Matrix τ τ ℂ)
      (p : τ → MvPolynomial ι ℂ), (∀ i j, ‖Z i j‖ ≤ R) →
    (∀ j, (u j).length + (v j).length ≤ r) → (∀ j a b, ‖d j a b‖ ≤ R) →
    (∀ b, (p b).totalDegree ≤ n ∧ ∀ m, ‖coeff m (p b)‖ ≤ R) →
    ∀ a, let q := pilotGrazingOperator Z u v d p a
      q.totalDegree ≤ n+r ∧ ∀ m, ‖coeff m q‖ ≤ K := by
  obtain ⟨K, _, hWord⟩ := pilotGrazingWord_bounds ι n r hR
  let P : ℝ := Fintype.card κ * (Fintype.card τ * (R * K))
  have hR₀ : 0 ≤ R := by linarith
  refine ⟨max 1 P, le_max_left _ _, ?_⟩
  intro Z u v d p hZ hl hd hp a
  have h (j : κ) (b : τ) :=
    hWord Z hZ (p b) (hp b).1 (hp b).2 (u j) (v j) (hl j)
  dsimp only [pilotGrazingOperator]
  constructor
  · refine totalDegree_finsetSum_le fun j _ => totalDegree_finsetSum_le fun b _ => ?_
    exact (totalDegree_smul_le _ _).trans (h j b).1
  · intro m
    simp only [coeff_sum, coeff_smul, smul_eq_mul]
    refine le_trans ?_ (le_max_right 1 P)
    calc
      _ ≤ ∑ j, ∑ b, ‖d j a b * coeff m (pilotGrazingWord Z (u j) (v j) (p b))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _j : κ, ∑ _b : τ, R * K := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hd j a b) ((h j b).2 m) (norm_nonneg _) hR₀
      _ = P := by simp only [P, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem pilotGrazingOperator_eval (Z : Matrix ι ι ℂ) (hZ : Zᵀ = Z)
    (u v : κ → List ι) (d : κ → Matrix τ τ ℂ) (p : τ → MvPolynomial ι ℂ) (a : τ) (x : ι → ℝ) :
    pilotGrazingEval Z (pilotGrazingOperator Z u v d p a) x =
      ∑ j, ∑ b, d j a b * ((u j).map (fun i => (x i : ℂ))).prod *
        (v j).foldr pilotGrazingMomentum (pilotGrazingEval Z (p b)) x := by
  rw [← grazingEquationEval_apply]
  simp only [pilotGrazingOperator, map_sum, map_smul, grazingEquationEval_apply, smul_eq_mul,
    pilotGrazingWord_eval Z hZ, mul_assoc]

end QG.Scalar.Measurements.Stations
