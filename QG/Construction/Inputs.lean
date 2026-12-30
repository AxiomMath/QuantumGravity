import QG.ScalarModel.WordFit
import QG.Recognition.Letters
import QG.Recognition.NecessaryContinuity

noncomputable section
open Filter
open scoped Topology ENNReal
open QG.ScalarModel

namespace QG.Construction

private theorem weightedErrorSquareLe {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (e : Fin m → E) (a : Fin m → ℂ) :
    ‖∑ j, a j • e j‖ ^ 2 ≤ (∑ j, ‖e j‖ ^ 2) * ∑ j, ‖a j‖ ^ 2 := by
  calc
    _ ≤ (∑ j, ‖e j‖ * ‖a j‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_smul, mul_comm] using norm_sum_le Finset.univ (fun j => a j • e j)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖e j‖) (fun j => ‖a j‖)

private theorem amplifiedErrorSquareLe {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {R : Type} (e : Fin m → E) (a : R → Fin m → ℂ)
    (ha : (∑' k, ∑ j, ENNReal.ofReal (‖a k j‖ ^ 2)) ≤ 1) :
    (∑' k, ENNReal.ofReal (‖∑ j, a k j • e j‖ ^ 2)) ≤
      ENNReal.ofReal (∑ j, ‖e j‖ ^ 2) := by
  have nonnegError : 0 ≤ ∑ j, ‖e j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑' k, ENNReal.ofReal (∑ j, ‖e j‖ ^ 2) * ∑ j, ENNReal.ofReal (‖a k j‖ ^ 2) := by
      apply ENNReal.tsum_le_tsum
      intro k
      have term := ENNReal.ofReal_le_ofReal (weightedErrorSquareLe e (a k))
      rw [ENNReal.ofReal_mul nonnegError,
        ENNReal.ofReal_sum_of_nonneg (f := fun j => ‖a k j‖ ^ 2) (fun _ _ => sq_nonneg _)] at term
      exact term
    _ = ENNReal.ofReal (∑ j, ‖e j‖ ^ 2) * ∑' k, ∑ j, ENNReal.ofReal (‖a k j‖ ^ 2) :=
      ENNReal.tsum_mul_left
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_right ha (ENNReal.ofReal (∑ j, ‖e j‖ ^ 2))

theorem eventuallySmallMovingWordError {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : Identifications A C} (h : Products A C J) {n : ℕ} (w : List (BoundedLetter n))
    {T : Set (Fin n → ℝ)} (hT : IsCompact T) (v : C.H.E) (f : ∀ i, (A.H i).E)
    (hf : Tendsto (fun i => J i (f i)) A.grid.tail (𝓝 v)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in A.grid.tail, ∀ t ∈ T,
      ‖J i (boundedWord (A.osc i).dyn w t (f i)) - boundedWord C.D w t v‖ < η := by
  obtain ⟨M, hM, bound⟩ := Recognition.wordBound hbar w
  let δ := η / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have scale : (M + 1) * δ = η / 2 := by
    dsimp only [δ]
    rw [← div_div, mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  have fixedLimit := (h n w T hT).1 v
  filter_upwards [Metric.tendsto_nhds.mp hf δ hδ,
    Metric.tendstoUniformlyOn_iff.mp fixedLimit (η / 2) (by positivity)] with i hi hw t ht
  let B := boundedWord (A.osc i).dyn w t
  let P := includeOp (J i) B
  have hP : ‖P‖ ≤ M := (Recognition.includeBound _ _).trans (bound _ _ _)
  have input : ‖J i (f i) - v‖ ≤ δ := by
    simpa only [dist_eq_norm] using hi.le
  have movingError : ‖P (J i (f i) - v)‖ ≤ η / 2 := calc
    _ ≤ ‖P‖ * ‖J i (f i) - v‖ := P.le_opNorm _
    _ ≤ (M + 1) * δ :=
      mul_le_mul (hP.trans (le_add_of_nonneg_right zero_le_one)) input (norm_nonneg _) (by positivity)
    _ = _ := scale
  have fixedError : ‖P v - boundedWord C.D w t v‖ < η / 2 := by
    simpa only [dist_zero_left, wordError, sub_apply, P, B] using hw t ht
  rw [← Recognition.includeApply]
  calc
    _ = ‖P (J i (f i) - v) + (P v - boundedWord C.D w t v)‖ := by
      rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖P (J i (f i) - v)‖ + ‖P v - boundedWord C.D w t v‖ := norm_add_le _ _
    _ < η := by linarith

theorem finiteInputsOfProducts {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : Identifications A C} (h : Products A C J) : FiniteInputs A C J := by
  intro m v _ f hf n w T hT ε hε
  let δ := ε / ((m : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : δ ≤ ε := div_le_self hε.le (le_add_of_nonneg_left (Nat.cast_nonneg m))
  have scale : ((m : ℝ) + 1) * δ = ε := by
    dsimp only [δ]
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  let e (i : A.grid.Index) (t : Fin n → ℝ) (j : Fin m) :=
    J i (boundedWord (A.osc i).dyn w t (f i j)) - boundedWord C.D w t (v j)
  have errors : ∀ᶠ i in A.grid.tail, ∀ j, ∀ t ∈ T, ‖e i t j‖ < δ :=
    Filter.eventually_all.mpr fun j => eventuallySmallMovingWordError h w hT (v j)
      (fun i => f i j) (hf j) δ hδ
  filter_upwards [errors] with i hi t ht R _ a ha
  have totalError : (∑ j, ‖e i t j‖ ^ 2) < ε ^ 2 := calc
    _ ≤ ∑ _j : Fin m, δ ^ 2 :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hi j t ht).le _
    _ = (m : ℝ) * δ ^ 2 := by simp
    _ < ((m : ℝ) + 1) * δ ^ 2 :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) (pow_pos hδ 2)
    _ = ε * δ := by rw [pow_two, ← mul_assoc, scale]
    _ ≤ ε ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hδε hε.le
  exact (amplifiedErrorSquareLe (e i t) a ha).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (pow_pos hε 2)).mpr totalError)

end QG.Construction
