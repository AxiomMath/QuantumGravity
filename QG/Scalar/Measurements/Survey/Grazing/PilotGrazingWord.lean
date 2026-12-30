import QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianDecay

/-! Left-ordered coordinate and momentum monomials on the grazing envelopes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial Set
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 400000

local notation "coeff " a:arg p:arg => AddMonoidAlgebra.coeff p a

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pilotGrazingWord (Z : Matrix ι ι ℂ) (u v : List ι) (p : MvPolynomial ι ℂ) :=
  (u.map (fun i => (X i : MvPolynomial ι ℂ))).prod * v.foldr (pilotGrazingD Z) p

omit [Fintype ι] in
private theorem grazingWord_X_continuous {s : Set ℝ} (j : ι) (p : ℝ → MvPolynomial ι ℂ)
    (hp : ∀ a, ContinuousOn (fun t => coeff a (p t)) s) (a : ι →₀ ℕ) :
    ContinuousOn (fun t => coeff a (X j * p t)) s := by
  by_cases hj : j ∈ a.support
  · simpa only [coeff_X_mul', ite_eq_left hj] using hp (a - Finsupp.single j 1)
  · simp only [coeff_X_mul', ite_eq_right hj]
    exact continuousOn_const

private theorem grazingWord_D_continuous {s : Set ℝ} (Z : ℝ → Matrix ι ι ℂ)
    (j : ι) (p : ℝ → MvPolynomial ι ℂ)
    (hZ : ∀ i k, ContinuousOn (fun t => Z t i k) s)
    (hp : ∀ a, ContinuousOn (fun t => coeff a (p t)) s) (a : ι →₀ ℕ) :
    ContinuousOn (fun t => coeff a (pilotGrazingD (Z t) j (p t))) s := by
  simp only [pilotGrazingD, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul,
    coeff_pderiv, Finset.sum_mul, smul_mul_assoc, coeff_sum, smul_eq_mul]
  refine (continuousOn_const.mul ((hp (a + Finsupp.single j 1)).mul continuousOn_const)).add ?_
  exact continuousOn_finsetSum _ fun k _ => (hZ j k).mul (grazingWord_X_continuous k p hp a)

theorem pilotGrazingWord_continuous {s : Set ℝ} (Z : ℝ → Matrix ι ι ℂ)
   (u v : List ι) (p : ℝ → MvPolynomial ι ℂ)
   (hZ : ∀ i j, ContinuousOn (fun t => Z t i j) s)
   (hp : ∀ m, ContinuousOn (fun t => coeff m (p t)) s) :
   ∀ m, ContinuousOn (fun t => coeff m (pilotGrazingWord (Z t) u v (p t))) s := by
  have hv : ∀ a, ContinuousOn (fun t => coeff a (v.foldr (pilotGrazingD (Z t)) (p t))) s := by
    induction v with
    | nil => exact hp
    | cons j v ih =>
      exact grazingWord_D_continuous Z j (fun t => v.foldr (pilotGrazingD (Z t)) (p t)) hZ ih
  induction u with
  | nil => simpa only [pilotGrazingWord, List.map_nil, List.prod_nil, one_mul] using hv
  | cons j u ih =>
    simp only [pilotGrazingWord, List.map_cons, List.prod_cons, mul_assoc]
    exact grazingWord_X_continuous j (fun t => pilotGrazingWord (Z t) u v (p t)) ih

omit [Fintype ι] in
private theorem grazingWord_left_bounds (u : List ι) (q : MvPolynomial ι ℂ)
    {N : ℕ} {P : ℝ} (hP : 0 ≤ P) (hd : q.totalDegree ≤ N) (hc : ∀ a, ‖coeff a q‖ ≤ P) :
    let b := (u.map (fun i => (X i : MvPolynomial ι ℂ))).prod * q
    b.totalDegree ≤ N + u.length ∧ (∀ a, ‖coeff a b‖ ≤ P) := by
  induction u with
  | nil => simpa only [List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.add_zero]
      using And.intro hd hc
  | cons j u ih =>
    obtain ⟨hd', hc'⟩ := ih
    simp only [List.map_cons, List.prod_cons, mul_assoc, List.length_cons]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
    · intro a
      rw [coeff_X_mul']
      split
      · exact hc' _
      · simpa only [norm_zero] using hP

theorem pilotGrazingWord_bounds (ι : Type) [Fintype ι] [DecidableEq ι] (n r : ℕ)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ K ≥ (1:ℝ), ∀ (Z : Matrix ι ι ℂ), (∀ i j, ‖Z i j‖ ≤ R) →
    ∀ p : MvPolynomial ι ℂ, p.totalDegree ≤ n → (∀ a, ‖coeff a p‖ ≤ R) →
    ∀ u v : List ι, u.length + v.length ≤ r →
    let q := pilotGrazingWord Z u v p
    q.totalDegree ≤ n+r ∧ (∀ a, ‖coeff a q‖ ≤ K) := by
  let P : ℝ := R * ((↑(n + r) : ℝ) + 1 + Fintype.card ι * R) ^ r
  have hR₀ : 0 ≤ R := by linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨max 1 P, le_max_left _ _, ?_⟩
  intro Z hZ p hp hc u v huv
  have hv : v.length ≤ r := by omega
  obtain ⟨hd, hc'⟩ := pilotGrazingD_word_bounds hR hZ hp hc v hv
  obtain ⟨hd', hb⟩ := grazingWord_left_bounds u (v.foldr (pilotGrazingD Z) p) hP hd hc'
  refine ⟨hd'.trans ?_, fun a => (hb a).trans (le_max_right _ _)⟩
  omega

theorem pilotGrazingWord_eval (Z : Matrix ι ι ℂ) (hZ : Zᵀ = Z)
    (u v : List ι) (p : MvPolynomial ι ℂ) (x : ι → ℝ) :
    pilotGrazingEval Z (pilotGrazingWord Z u v p) x =
      (u.map (fun i => (x i : ℂ))).prod * v.foldr pilotGrazingMomentum (pilotGrazingEval Z p) x := by
  rw [pilotGrazingMomentum_word_eval hZ]
  simp only [pilotGrazingWord, pilotGrazingEval, map_mul, map_list_prod, List.map_map,
    Function.comp_def, eval_X]
  ring

end QG.Scalar.Measurements.Stations
