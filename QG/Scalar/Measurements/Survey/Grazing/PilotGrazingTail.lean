import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOperator

/-! Spatial bounds for the omitted terms after factoring out the first omitted power. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial QG.Scalar.Laboratory
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 450000

local notation "coeff " a:arg p:arg => AddMonoidAlgebra.coeff p a

variable {ι τ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype κ]

def pilotGrazingTail (Z : Matrix ι ι ℂ) (u v : ℕ → κ → List ι) (d : ℕ → κ → Matrix τ τ ℂ)
    (p : ℕ → τ → MvPolynomial ι ℂ) (k : ℕ) (ε : ℝ) (a : τ) :=
  ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k+1),
    if k < i+1+j then ((ε:ℂ)^(i+1+j-(k+1))) • pilotGrazingOperator Z (u i) (v i) (d i) (p j) a
    else 0

theorem pilotGrazingTail_bound (ι τ κ : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype κ]
    (n r k m l : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ K ≥ (1:ℝ), ∀ (Z : Matrix ι ι ℂ) (u v : ℕ → κ → List ι) (d : ℕ → κ → Matrix τ τ ℂ)
      (p : ℕ → τ → MvPolynomial ι ℂ), Zᵀ = Z → (∀ i j, ‖Z i j‖ ≤ R) →
    (∀ x : EuclideanSpace ℝ ι, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag Z x) →
    (∀ i < k, ∀ j, (u i j).length + (v i j).length ≤ r) →
    (∀ i < k, ∀ j a b, ‖d i j a b‖ ≤ R) →
    (∀ j ≤ k, ∀ b, (p j b).totalDegree ≤ n+j*r ∧ ∀ h, ‖coeff h (p j b)‖ ≤ R) →
    ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ a, let q := pilotGrazingTail Z u v d p k ε a
      q.totalDegree ≤ n+(k+1)*r ∧ (∀ h, ‖coeff h q‖ ≤ K) ∧
      ∀ w : List ι, w.length ≤ l → ∀ x : EuclideanSpace ℝ ι,
        (1+‖x‖)^m * ‖w.foldr pilotGrazingMomentum (pilotGrazingEval Z q) (fun i => x i)‖ ≤ K := by
  obtain ⟨Kop, hKop, hOperator⟩ := pilotGrazingOperator_bounds ι τ κ (n+k*r) r hR
  let P : ℝ := (k : ℝ) * ((↑(k+1) : ℝ) * Kop)
  let S := max R P
  have hRS : R ≤ S := le_max_left _ _
  obtain ⟨Kdec, _, hDecay⟩ := pilotGrazingGaussianDecay ι (n+(k+1)*r) m l (hR.trans hRS)
  refine ⟨max S Kdec, (hR.trans hRS).trans (le_max_left _ _), ?_⟩
  intro Z u v d p hs hZ hImag hLength hd hp ε hε a
  let term (i j : ℕ) :=
    if k < i+1+j then ((ε:ℂ)^(i+1+j-(k+1))) • pilotGrazingOperator Z (u i) (v i) (d i) (p j) a
    else 0
  let q := pilotGrazingTail Z u v d p k ε a
  have hεPow (e : ℕ) : ‖(ε : ℂ)^e‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.1]
    simpa only [one_pow] using pow_le_pow_left₀ hε.1 hε.2 e
  have hTerm (i : ℕ) (hi : i ∈ Finset.range k) (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      (term i j).totalDegree ≤ n+(k+1)*r ∧ ∀ h, ‖coeff h (term i j)‖ ≤ Kop := by
    have hi' := Finset.mem_range.mp hi
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hInput (b : τ) : (p j b).totalDegree ≤ n+k*r ∧ ∀ h, ‖coeff h (p j b)‖ ≤ R :=
      ⟨(hp j hj' b).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right r hj') n), (hp j hj' b).2⟩
    obtain ⟨hDegree, hCoeff⟩ :=
      hOperator Z (u i) (v i) (d i) (p j) hZ (hLength i hi') (hd i hi') hInput a
    by_cases h : k < i+1+j
    · simp only [term, ite_eq_left h]
      constructor
      · rw [Nat.succ_mul, ← Nat.add_assoc]
        exact (totalDegree_smul_le _ _).trans hDegree
      · intro b
        rw [coeff_smul, smul_eq_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hεPow _)).trans (hCoeff b)
    · simp only [term, ite_eq_right h, totalDegree_zero, Nat.zero_le, true_and]
      intro b
      simpa using (zero_le_one.trans hKop)
  have hDegree : q.totalDegree ≤ n+(k+1)*r := by
    change (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k+1), term i j).totalDegree ≤ _
    exact totalDegree_finsetSum_le fun i hi => totalDegree_finsetSum_le fun j hj => (hTerm i hi j hj).1
  have hCoeff (h : ι →₀ ℕ) : ‖coeff h q‖ ≤ S := by
    change ‖coeff h (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k+1), term i j)‖ ≤ _
    simp only [coeff_sum]
    calc
      _ ≤ ∑ _i ∈ Finset.range k, ∑ _j ∈ Finset.range (k+1), Kop :=
        norm_sum_le_of_le _ fun i hi => norm_sum_le_of_le _ fun j hj => (hTerm i hi j hj).2 h
      _ = P := by simp only [P, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ S := le_max_right _ _
  refine ⟨hDegree, fun h => (hCoeff h).trans (le_max_left _ _), ?_⟩
  intro w hw x
  exact ((hDecay Z hs (fun i j => (hZ i j).trans hRS) hImag q hDegree hCoeff w hw).2.2.2 x).trans
    (le_max_right _ _)

end QG.Scalar.Measurements.Stations
