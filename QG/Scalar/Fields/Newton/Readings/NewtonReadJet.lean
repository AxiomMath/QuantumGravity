import QG.Scalar.Fields.Newton.Readings.NewtonReadLow

/-! The degree-two reading jet and the graph bound on the remaining terms. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {E : Spectrum H} {d : ℕ}

local notation "EndE" => Module.End ℂ (movingEnergyCore E)

/-- The terms of degree at most two in the reading of the displaced columns. -/
def newtonReadJet (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (ε : ℝ)
    (B A : Fin d → EndE) : EndE :=
  (g x : ℂ) • 1 + (ε : ℂ) • newtonReadLayer g x B 1 +
    (ε : ℂ)^2 • (newtonReadLayer g x A 1 + newtonReadLayer g x B 2)

/-- The cubic reading polynomial differs from the degree-two jet by a term
of order three in the displacement, with a loss of at most three steps of size `s`. -/
theorem newton_read_jet_tail_step (hE : E.nonnegative)
    (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (B A : Fin d → EndE)
    (m : ℕ) {s : ℕ} (hs : 0 < s) {ε M P : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hM : 1 ≤ M) (hP : 1 ≤ P)
    (h₂ : ‖iteratedFDeriv ℝ 2 g x‖ ≤ M) (h₃ : ‖iteratedFDeriv ℝ 3 g x‖ ≤ M)
    (hB : ∀ j k, m ≤ k → k < m+3*s → movingCoreBound (B j) k (k+s) P)
    (hA : ∀ j k, m ≤ k → k < m+3*s → movingCoreBound (A j) k (k+s) P) :
    movingCoreBound
      (newtonReadPolynomial g x (fun j => (ε : ℂ) • B j + (ε : ℂ)^2 • A j) 3 -
        newtonReadJet g x ε B A) m (m+3*s)
      ((3 * (d : ℝ)^2 * M * P^2 + (d : ℝ)^3 * M * (2 * P)^3) * ε^3) := by
  let e : ℂ := ε
  let U (j : Fin d) := B j + e • A j
  let T (j : Fin d) := e • B j + e^2 • A j
  let K₂ : ℝ := (d : ℝ)^2 * (M * P^2)
  let K₃ : ℝ := (d : ℝ)^3 * (M * (2 * P)^3)
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have he : ‖e‖ = ε := by dsimp only [e]; rw [Complex.norm_real, Real.norm_of_nonneg hε.1]
  have hMixed (F G : Fin d → EndE)
      (hF : ∀ j k, m ≤ k → k < m+3*s → movingCoreBound (F j) k (k+s) P)
      (hG : ∀ j k, m ≤ k → k < m+3*s → movingCoreBound (G j) k (k+s) P) :
      movingCoreBound (newtonReadBilinear g x F G) m (m+3*s) K₂ := by
    apply movingCoreBound_mono_input hE (show m+2*s ≤ m+3*s by omega) hK₂
    have hCount : K₂ = ∑ _ : Fin 2 → Fin d, M * P^2 := by simp [K₂]
    rw [hCount, newtonReadBilinear]
    apply movingCoreBound_sum
    intro a _
    have hCoeff : ‖(newtonReadCoefficient g x 2 a : ℂ)‖ ≤ M := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_newtonReadCoefficient_le g x 2 a).trans h₂
    have hProduct : movingCoreBound (F (a 0) * G (a 1)) m (m+2*s) (P^2) := by
      rw [pow_two, show m+2*s = (m+s)+s by omega]
      exact movingCoreBound_mul hP₀ (hF (a 0) m le_rfl (by omega))
        (hG (a 1) (m+s) (by omega) (by omega))
    exact movingCoreBound_mono (mul_le_mul_of_nonneg_right hCoeff (by positivity))
      (movingCoreBound_smul _ hProduct)
  have hPair := movingCoreBound_add (hMixed B A hB hA) (hMixed A B hA hB)
  have hAA : movingCoreBound (newtonReadLayer g x A 2) m (m+3*s) K₂ := by
    rw [newton_read_layer_two]
    exact hMixed A A hA hA
  have hU (j : Fin d) (k : ℕ) (hk : m ≤ k) (hk' : k < m+3*s) :
      movingCoreBound (U j) k (k+s) (2 * P) := by
    have h := movingCoreBound_add (hB j k hk hk') (movingCoreBound_smul e (hA j k hk hk'))
    rw [he] at h
    exact movingCoreBound_mono
      (by linarith [mul_le_mul_of_nonneg_right hε.2 hP₀]) h
  have hCubic : movingCoreBound (newtonReadLayer g x U 3) m (m+3*s) K₃ :=
    newton_read_layer_bound_step (by positivity) hs hU h₃
  have hT : T = fun j => e • U j := by
    funext j
    simp only [T, U, smul_add, smul_smul, pow_two]
  have hCubicEq : newtonReadLayer g x T 3 = e^3 • newtonReadLayer g x U 3 := by
    rw [hT]
    simp only [newtonReadLayer, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he₃ : e * (e * e) = e^3 := by ring
    simp only [newtonReadWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one, smul_mul_smul_comm, he₃, smul_comm (newtonReadCoefficient g x 3 a : ℂ)]
  have hTailEq : newtonReadPolynomial g x T 3 - newtonReadJet g x ε B A =
      e^3 • (newtonReadBilinear g x B A + newtonReadBilinear g x A B) +
        e^4 • newtonReadLayer g x A 2 + e^3 • newtonReadLayer g x U 3 := by
    simp only [newtonReadPolynomial, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      newtonReadJet, newton_read_layer_zero]
    rw [hCubicEq]
    dsimp only [T]
    rw [newton_read_layer_one_expand, newton_read_layer_two_expand]
    simp only [smul_add, e]
    abel
  change movingCoreBound (newtonReadPolynomial g x T 3 - newtonReadJet g x ε B A) m (m+3*s) _
  rw [hTailEq]
  have hBound := movingCoreBound_add
    (movingCoreBound_add (movingCoreBound_smul (e^3) hPair) (movingCoreBound_smul (e^4) hAA))
    (movingCoreBound_smul (e^3) hCubic)
  simp only [norm_pow, he] at hBound
  refine movingCoreBound_mono ?_ hBound
  have hε₄ : ε^4 ≤ ε^3 := by
    rw [show (4 : ℕ) = 3+1 from rfl, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hε.1 _) hε.2
  calc
    _ ≤ ε^3 * (K₂ + K₂) + ε^3 * K₂ + ε^3 * K₃ :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hε₄ hK₂)) le_rfl
    _ = _ := by dsimp only [K₂, K₃]; ring

end QG.Scalar.Fields
