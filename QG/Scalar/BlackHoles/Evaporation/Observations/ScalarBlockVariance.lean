import QG.Scalar.BlackHoles.Evaporation.Observations.ScalarContactMoments
import QG.Scalar.BlackHoles.Microscopic.Residence.MixerPurity

/-! The joint variance of scalar effects on a live body and a retained
spectator, in a fixed incident Schmidt basis. -/

noncomputable section

open MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius ComplexConjugate

namespace QG.Scalar.Evaporation.ScalarBlockVariance

open QG.Scalar.Microscopic ScalarContactMoments

variable {n : ℕ}

abbrev Address (n : ℕ) := Fin n × Fin n

/-- The density entry that evaluates the indicated matrix entry. -/
def atom (p : Address n) : Mat n := Matrix.single p.2 p.1 1

theorem trace_atom (p : Address n) :
    Matrix.trace (atom p) = if p.1 = p.2 then 1 else 0 := by
  rcases p with ⟨i, j⟩
  by_cases h : i = j
  · subst j
    simp [atom, Matrix.trace_single_eq_same]
  · have h' : j ≠ i := Ne.symm h
    simp [atom, h, Matrix.trace_single_eq_of_ne j i (1 : ℂ) h']

theorem atom_overlap (p q : Address n) :
    Matrix.trace (atom p * (atom q)ᴴ) = if p = q then 1 else 0 := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  rw [atom, atom, Matrix.conjTranspose_single, star_one]
  by_cases hik : i = k
  · subst k
    rw [Matrix.single_mul_single_same, one_mul]
    by_cases hjl : j = l
    · subst l
      simp [Matrix.trace_single_eq_same]
    · simp [hjl, Matrix.trace_single_eq_of_ne j l (1 : ℂ) hjl]
  · rw [Matrix.single_mul_single_of_ne (1 : ℂ) j i k hik 1]
    simp [hik]

/-- All blocks are evaluated on the original matrix, including
off-diagonal spectator entries. The weights can be put in the blocks. -/
def test (F : Address n → Mat n) (u : LevelMixer n) : ℂ :=
  ∑ p, entry (F p) (atom p) u

theorem test_continuous (F : Address n → Mat n) : Continuous (test F) :=
  continuous_finsetSum _ fun _ _ => entry_continuous _ _

theorem centered_test_mean (F : Address n → Mat n) :
    (∫ u, test (fun p => centered (F p)) u ∂levelMixerHaar n) = 0 := by
  unfold test
  rw [integral_finsetSum _]
  · simp only [integral_entry_centered, Finset.sum_const_zero]
  · intro p _
    exact (entry_continuous _ _).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem trace_pair_sum (F G : Address n → Mat n) (s t : Finset (Address n)) :
    Matrix.trace ((∑ p ∈ s, F p) * (∑ q ∈ t, G q)ᴴ) =
      ∑ p ∈ s, ∑ q ∈ t, Matrix.trace (F p * (G q)ᴴ) := by
  simp only [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_comm

/-- The exact covariance of the complete scalar test. The identity
direction subtracts the norm of the sum of its diagonal blocks. -/
theorem centered_test_covariance (hn : 2 ≤ n) (F G : Address n → Mat n) :
    let A p := centered (F p)
    let B p := centered (G p)
    let diagonal := Finset.univ.filter (fun p : Address n => p.1 = p.2)
    (∫ u, test A u * star (test B u) ∂levelMixerHaar n) =
      ((∑ p, Matrix.trace (A p * (B p)ᴴ)) -
        Matrix.trace ((∑ p ∈ diagonal, A p) * (∑ q ∈ diagonal, B q)ᴴ) / (n : ℂ)) /
          ((n : ℂ) ^ 2 - 1) := by
  classical
  dsimp only
  let A p := centered (F p)
  let B p := centered (G p)
  let diagonal := Finset.univ.filter (fun p : Address n => p.1 = p.2)
  let g p q := Matrix.trace (A p * (B q)ᴴ)
  let D := (n : ℂ) ^ 2 - 1
  change (∫ u, test A u * star (test B u) ∂levelMixerHaar n) =
    ((∑ p, g p p) - Matrix.trace ((∑ p ∈ diagonal, A p) *
      (∑ q ∈ diagonal, B q)ᴴ) / (n : ℂ)) / D
  have hint (p q : Address n) :
      Integrable (fun u => entry (A p) (atom p) u * star (entry (B q) (atom q) u))
        (levelMixerHaar n) :=
    ((entry_continuous (A p) (atom p)).mul
      (continuous_star.comp (entry_continuous (B q) (atom q)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hsum (u : LevelMixer n) : test A u * star (test B u) =
      ∑ p : Address n, ∑ q : Address n, entry (A p) (atom p) u * star (entry (B q) (atom q) u) := by
    simp only [test, star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    exact Finset.mul_sum ..
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hint p q))]
  have hpair (p q : Address n) :
      (∫ u, entry (A p) (atom p) u * star (entry (B q) (atom q) u) ∂levelMixerHaar n) =
        g p q / D * ((if p = q then 1 else 0) -
          (if p.1 = p.2 then 1 else 0) * star (if q.1 = q.2 then 1 else 0) / (n : ℂ)) := by
    dsimp only [A, B, g, D]
    rw [integral_centered_covariance hn, atom_overlap, trace_atom, trace_atom]
  have hsumPair (p : Address n) :
      (∫ u, ∑ q, entry (A p) (atom p) u * star (entry (B q) (atom q) u) ∂levelMixerHaar n) =
        ∑ q, g p q / D * ((if p = q then 1 else 0) -
          (if p.1 = p.2 then 1 else 0) * star (if q.1 = q.2 then 1 else 0) / (n : ℂ)) := by
    rw [integral_finsetSum _ (fun q _ => hint p q)]
    exact Finset.sum_congr rfl fun q _ => hpair p q
  simp_rw [hsumPair]
  simp only [mul_sub, Finset.sum_sub_distrib, sub_div]
  congr 1
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [trace_pair_sum, Finset.sum_div, Finset.sum_div]
    unfold diagonal
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_div, Finset.sum_div]
    by_cases hp : p.1 = p.2
    · simp only [hp, ite_true]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : q.1 = q.2
      · simp only [hq, ite_true, star_one, mul_one]
        dsimp only [g]
        ring
      · simp [hq]
    · simp [hp]


open private trace_mul_conjTranspose_eq_norm_sq from QG.Scalar.BlackHoles.Microscopic.Residence.MixerPurity

/-- The complete centered entry has a second-moment bound in terms of
the summed Hilbert–Schmidt costs, with no count factor for the blocks. -/
theorem centered_test_sq_le (hn : 2 ≤ n) (F : Address n → Mat n) :
    (∫ u, ‖test (fun p => centered (F p)) u‖ ^ 2 ∂levelMixerHaar n) ≤
      (∑ p, ‖centered (F p)‖ ^ 2) / ((n : ℝ) ^ 2 - 1) := by
  classical
  let f := test (fun p => centered (F p))
  let Q : Mat n := ∑ p ∈ Finset.univ.filter (fun p : Address n => p.1 = p.2), centered (F p)
  have hi : Integrable (fun u => f u * star (f u)) (levelMixerHaar n) :=
    ((test_continuous _).mul (continuous_star.comp (test_continuous _))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hpoint (u : LevelMixer n) : ‖f u‖ ^ 2 = RCLike.re (f u * star (f u)) := by
    change _ = (f u * star (f u)).re
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change (∫ u, ‖f u‖ ^ 2 ∂levelMixerHaar n) ≤ _
  simp_rw [hpoint]
  rw [integral_re hi]
  change Complex.re (∫ u, f u * star (f u) ∂levelMixerHaar n) ≤ _
  rw [show (∫ u, f u * star (f u) ∂levelMixerHaar n) =
      ((∑ p, Matrix.trace (centered (F p) * (centered (F p))ᴴ)) -
        Matrix.trace (Q * Qᴴ) / (n : ℂ)) / ((n : ℂ) ^ 2 - 1) from centered_test_covariance hn F F]
  simp only [trace_mul_conjTranspose_eq_norm_sq, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.ofReal_re]
  have hdim : 0 < (n : ℝ) ^ 2 - 1 := by
    have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hdim.le

/-- The selection event is charged against the full scalar comparison.
Here the matrix blocks include the fixed incident Schmidt coefficients. -/
theorem centered_test_bad_le (hn : 2 ≤ n) (F : Address n → Mat n) {δ : ℝ} (hδ : 0 < δ) :
    levelMixerHaar n {u | δ < ‖test (fun p => centered (F p)) u‖} ≤
      ENNReal.ofReal (((∑ p, ‖centered (F p)‖ ^ 2) / ((n : ℝ) ^ 2 - 1)) / δ ^ 2) := by
  let f (u : LevelMixer n) := ‖test (fun p => centered (F p)) u‖ ^ 2
  have hf : Continuous f := (test_continuous _).norm.pow 2
  refine (measure_mono (t := {u | δ ^ 2 ≤ f u}) ?_).trans
    (mixerTestFailure_le_of_integral (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) (sq_pos_of_pos hδ) (centered_test_sq_le hn F))
  intro u hu
  exact pow_le_pow_left₀ hδ.le hu.le 2


/-- Each matrix block may carry its two Schmidt weights. Pointwise
Frobenius bounds proportional to their product give a dimension
gain for the complete test, independent of the spectator rank. -/
theorem centered_test_bad_le_of_weights (hn : 2 ≤ n) (F : Address n → Mat n)
    (weight : Fin n → ℝ) (hw : ∀ i, 0 ≤ weight i) (hm : ∑ i, weight i ≤ 1)
    {B δ : ℝ} (hδ : 0 < δ)
    (hblock : ∀ p : Address n, ‖centered (F p)‖ ^ 2 ≤ (n : ℝ) * B ^ 2 * (weight p.1 * weight p.2)) :
    levelMixerHaar n {u | δ < ‖test (fun p => centered (F p)) u‖} ≤
      ENNReal.ofReal ((2 * B ^ 2 / (n : ℝ)) / δ ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdim : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hpositive : (0 : ℝ) < n := by linarith
  have hsum : ∑ p : Address n, ‖centered (F p)‖ ^ 2 ≤ (n : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ p : Address n, (n : ℝ) * B ^ 2 * (weight p.1 * weight p.2) :=
        Finset.sum_le_sum fun p _ => hblock p
      _ = (n : ℝ) * B ^ 2 * ((∑ i, weight i) * ∑ j, weight j) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ ≤ _ := by
        have h0 : 0 ≤ ∑ i, weight i := Finset.sum_nonneg fun i _ => hw i
        have h1 : (∑ i, weight i) * ∑ j, weight j ≤ 1 :=
          by simpa only [mul_one] using mul_le_mul hm hm h0 zero_le_one
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n : ℝ) * B ^ 2)
  refine (centered_test_bad_le hn F hδ).trans (ENNReal.ofReal_le_ofReal ?_)
  apply div_le_div_of_nonneg_right _ (sq_nonneg δ)
  refine (div_le_div_of_nonneg_right hsum hdim.le).trans ?_
  apply (div_le_div_iff₀ hdim hpositive).2
  have h : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) ^ 2 - 1) := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg B)]

end QG.Scalar.Evaporation.ScalarBlockVariance
