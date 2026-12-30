import QG.Scalar.BlackHoles.Records.Memory.Mixture
import QG.Scalar.BlackHoles.Records.Histories.HistoryPurity
import Mathlib.Analysis.InnerProductSpace.Trace

/-! Entropy lower bounds from the purity of finite states and upper bounds for labeled mixtures. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Records

open QG.ScalarModel QG.Witness InnerProductSpace

/-- Weighted logarithmic Jensen for a probability vector, with zero weights allowed. -/
theorem entropyWeight_sum_ge_negLog_sqSum {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h₁ : ∑ i, p i = 1) :
    0 < (∑ i, p i ^ 2) ∧ -Real.log (∑ i, p i ^ 2) ≤ ∑ i, entropyWeight (p i) := by
  let s := ∑ i, p i ^ 2
  have hs : 0 < s := by
    by_contra! h
    have hz (i : ι) : p i = 0 := by
      have hi : p i ^ 2 ≤ s := Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
      nlinarith [sq_nonneg (p i)]
    simp only [hz, Finset.sum_const_zero, zero_ne_one] at h₁
  refine ⟨hs, ?_⟩
  have hj (i : ι) : p i * Real.log (p i) ≤ p i * (Real.log s + p i / s - 1) := by
    by_cases hzero : p i = 0
    · simp [hzero]
    · have hpos := lt_of_le_of_ne (hp i) (fun h => hzero h.symm)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hs)
      rw [Real.log_div hzero hs.ne'] at hlog
      exact mul_le_mul_of_nonneg_left (by linarith) (hp i)
  have hsum : (∑ i, p i * (Real.log s + p i / s - 1)) = Real.log s := by
    calc
      _ = ∑ i, (p i * Real.log s + p i ^ 2 / s - p i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = ((∑ i, p i) * Real.log s + (∑ i, p i ^ 2) / s - ∑ i, p i) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_div]
      _ = _ := by rw [h₁, show (∑ i, p i ^ 2) = s from rfl, div_self hs.ne']; ring
  have hle : (∑ i, p i * Real.log (p i)) ≤ Real.log s := (Finset.sum_le_sum fun i _ => hj i).trans_eq hsum
  simpa only [entropyWeight, neg_mul, Finset.sum_neg_distrib] using neg_le_neg hle

variable {H : Hilbert}

/-- A spectral read presentation of a state diagonalizes its actual density operator. -/
theorem densityOperator_apply_of_spectral_read {ι : Type*} [Fintype ι]
    (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (hr : ∀ T : Op H, ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ) (i : ι) :
    densityOperator ρ (b i) = (p i : ℂ) • b i := by
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, b.repr_apply_apply, densityOperator_entry, hr]
  rw [Finset.sum_eq_single j]
  · by_cases hji : j = i
    · subst j
      simp [outer, rankOne_apply]
    · rw [outer, rankOne_apply, b.inner_eq_one, one_smul, b.inner_eq_zero hji, mul_zero,
        inner_smul_right, b.inner_eq_zero hji, mul_zero]
  · intro k _ hk
    simp [outer, rankOne_apply, b.inner_eq_zero (fun (h : j = k) => hk h.symm)]
  · simp

/-- Purity is the real trace of the square of the represented density operator. -/
def statePurity (ρ : State H) : ℝ :=
  (LinearMap.trace ℂ H.E ((densityOperator ρ).toLinearMap ^ 2)).re

theorem statePurity_eq_sqSum_of_read {ι : Type*} [Fintype ι]
    (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (hr : ∀ T : Op H, ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ) :
    statePurity ρ = ∑ i, p i ^ 2 := by
  have he := densityOperator_apply_of_spectral_read ρ b p hr
  have hterm (i : ι) : ((densityOperator ρ).toLinearMap ^ 2) (b i) = (p i ^ 2 : ℂ) • b i := by
    rw [pow_two, Module.End.mul_apply]
    change densityOperator ρ (densityOperator ρ (b i)) = _
    rw [he, map_smul, he, smul_smul, pow_two]
  rw [statePurity, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hterm, inner_smul_right, b.inner_eq_ite, ite_eq_left rfl, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- A finite state's von Neumann entropy dominates its order-two Rényi entropy. -/
theorem stateEntropy_ge_negLog_purity [FiniteDimensional ℂ H.E] (ρ : State H) :
    0 < statePurity ρ ∧ -Real.log (statePurity ρ) ≤ entropy ρ := by
  obtain ⟨b, p, hp, h₁, hr⟩ := finiteSpectral ρ
  rw [statePurity_eq_sqSum_of_read ρ b p hr,
    entropyRead_unique (finiteEntropy ρ) (entropy_spectral ρ b p hp h₁ hr)]
  exact entropyWeight_sum_ge_negLog_sqSum p hp h₁

private theorem state_exists_of_basisWeights {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h₁ : ∑ i, p i = 1) :
    ∃ ρ : State H, ∀ T : Op H, ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ := by
  let w (i : ι) := (Real.sqrt (p i) : ℂ) • b i
  obtain ⟨v, hv, hread⟩ := countSquares (K := H) (v := w) Summable.of_finite
  have hw (i : ι) : ‖w i‖ ^ 2 = p i := by
    simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      b.norm_eq_one, mul_one, Real.sq_sqrt (hp i)]
  rw [tsum_fintype, show (∑ i, ‖w i‖ ^ 2) = 1 by simpa only [hw] using h₁] at hv
  refine ⟨⟨v, hv⟩, fun T => ?_⟩
  change (∑' n, ⟪v n, T (v n)⟫_ℂ) = _
  rw [(hread T).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [w]
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]

section MatrixNormalization

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A positive matrix of positive trace represents a normal state after normalization. -/
theorem normalizedPSDState_exists (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hw : 0 < A.trace.re) :
    ∃ ρ : State (Register ι), (densityOperator ρ).toLinearMap =
      Matrix.toEuclideanLin (((A.trace.re : ℂ)⁻¹) • A) := by
  let w := A.trace.re
  let b := hA.isHermitian.eigenvectorBasis
  let eigenvalues := hA.isHermitian.eigenvalues
  let p (i : ι) := eigenvalues i / w
  have hp (i : ι) : 0 ≤ p i := div_nonneg (hA.eigenvalues_nonneg i) hw.le
  have hsum : ∑ i, eigenvalues i = w := by
    have ht : A.trace = ∑ i, (eigenvalues i : ℂ) := hA.isHermitian.trace_eq_sum_eigenvalues
    rw [← Complex.ofReal_sum] at ht
    exact (congrArg Complex.re ht).symm
  have h₁ : ∑ i, p i = 1 := by
    simp only [p, ← Finset.sum_div, hsum]
    exact div_self (show w ≠ 0 from hw.ne')
  obtain ⟨ρ, hρ⟩ := state_exists_of_basisWeights (H := Register ι) b p hp h₁
  refine ⟨ρ, b.toBasis.ext fun i => ?_⟩
  have hei : A.toEuclideanLin (b i) = (eigenvalues i : ℂ) • b i := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ ⇑(b i) = (eigenvalues i : ℂ) • ⇑(b i)
    ext j
    have hij := congrFun (hA.isHermitian.mulVec_eigenvectorBasis i) j
    simpa only [b, eigenvalues, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using hij
  change densityOperator ρ (b i) = (Matrix.toEuclideanLin (((w : ℂ)⁻¹) • A)) (b i)
  rw [densityOperator_apply_of_spectral_read ρ b p hρ i, map_smul, LinearMap.smul_apply, hei, smul_smul]
  apply congrArg (fun c : ℂ => c • b i)
  change ((eigenvalues i / w : ℝ) : ℂ) = _
  rw [Complex.ofReal_div, div_eq_mul_inv, mul_comm]

/-- The state of a positive matrix after dividing by its positive real trace. -/
def normalizedPSDState (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hw : 0 < A.trace.re) :
    State (Register ι) := (normalizedPSDState_exists A hA hw).choose

theorem normalizedPSDState_densityOperator (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hw : 0 < A.trace.re) :
    (densityOperator (normalizedPSDState A hA hw)).toLinearMap =
      Matrix.toEuclideanLin (((A.trace.re : ℂ)⁻¹) • A) :=
  (normalizedPSDState_exists A hA hw).choose_spec

/-- The purity of a normalized positive matrix is its squared Frobenius norm
divided by its real trace squared. -/
theorem normalizedPSDState_purity (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hw : 0 < A.trace.re) :
    statePurity (normalizedPSDState A hA hw) = ‖A‖ ^ 2 / A.trace.re ^ 2 := by
  let b := (EuclideanSpace.basisFun ι ℂ).toBasis
  have hAstar : Aᴴ = A := hA.isHermitian
  have hnorm : (A ^ 2).trace = (‖A‖ ^ 2 : ℝ) := by
    simpa only [hAstar, pow_two] using plateTrace_frobenius_sq A
  have hB : (densityOperator (normalizedPSDState A hA hw)).toLinearMap =
      Matrix.toLin b b (((A.trace.re : ℂ)⁻¹) • A) :=
    normalizedPSDState_densityOperator A hA hw
  rw [statePurity, hB, ← Matrix.toLin_pow, Matrix.trace_toLin_eq, pow_two,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two, ← pow_two,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    Matrix.trace_smul, hnorm, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
    inv_pow, div_eq_mul_inv, mul_comm]

/-- The entropy of the normalized positive matrix has the real trace-squared
normalization required for retained-history subdensities. -/
theorem normalizedPSDState_entropy_lower (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hw : 0 < A.trace.re) :
    -Real.log (‖A‖ ^ 2 / A.trace.re ^ 2) ≤ entropy (normalizedPSDState A hA hw) := by
  have h := (stateEntropy_ge_negLog_purity (normalizedPSDState A hA hw)).2
  rwa [normalizedPSDState_purity A hA hw] at h

end MatrixNormalization

section SelectedHistory

open ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
variable {A : Type} [Fintype A]

/-- For each draw with positive retained weight, entropy on the selected histories
and old register is bounded below by the normalized sum of the body purities. -/
theorem selectedHistoryColumn_entropy_lower (z : Draw t) (S : Finset (Path t)) (m : ℕ)
    (V : Matrix (Fin (D d R s₀)) A ℂ)
    (hw : 0 < ((selectedHistoryColumn t z S m V)ᴴ * selectedHistoryColumn t z S m V).trace.re) :
    let C := selectedHistoryColumn t z S m V
    (-Real.log ((∑ e : Fin (s₀ + 1),
      ‖selectedHistoryMatrix t z S m e.val (fun _ => V * Vᴴ)‖ ^ 2) / (Cᴴ * C).trace.re ^ 2) ≤
      entropy (normalizedPSDState (Cᴴ * C) (Matrix.posSemidef_conjTranspose_mul_self C) hw)) := by
  dsimp only
  rw [← selectedHistoryColumn_reduced_purity t z S m V]
  exact normalizedPSDState_entropy_lower _ _ hw

end SelectedHistory

section FiniteMixture

variable [FiniteDimensional ℂ H.E]

private theorem entropy_eq_of_read_eq (ρ σ : State H) (hr : ∀ T : Op H, ρ.read T = σ.read T) :
    entropy ρ = entropy σ := by
  obtain ⟨b, p, hp, h₁, hs⟩ := finiteSpectral σ
  have hρ := entropyRead_unique (finiteEntropy ρ)
    (entropy_spectral ρ b p hp h₁ fun T => (hr T).trans (hs T))
  exact hρ.trans (entropyRead_unique (finiteEntropy σ) (entropy_spectral σ b p hp h₁ hs)).symm

/-- A finite convex combination of readings is represented by a state whose
entropy lies between the mean entropy and that mean plus the label entropy. -/
theorem finite_mixture {ι : Type*} (s : Finset ι) (ρ : ι → State H) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h₁ : ∑ i ∈ s, p i = 1) :
    ∃ τ : State H, (∀ T : Op H, τ.read T = ∑ i ∈ s, (p i : ℂ) * (ρ i).read T) ∧
      (∑ i ∈ s, p i * entropy (ρ i)) ≤ entropy τ ∧
      entropy τ ≤ (∑ i ∈ s, p i * entropy (ρ i)) + ∑ i ∈ s, entropyWeight (p i) := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp at h₁
  | @insert a s ha ih =>
    have hpa := hp a (Finset.mem_insert_self a s)
    have hps (i : ι) (hi : i ∈ s) := hp i (Finset.mem_insert_of_mem hi)
    let q := 1 - p a
    have hqsum : ∑ i ∈ s, p i = q := by
      rw [Finset.sum_insert ha] at h₁
      linarith
    have hq : 0 ≤ q := hqsum ▸ Finset.sum_nonneg hps
    by_cases hpa₁ : p a = 1
    · have hz : ∀ i ∈ s, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hps).mp
        (hqsum.trans (sub_eq_zero.mpr hpa₁.symm))
      have hr (T : Op H) : ∑ i ∈ s, (p i : ℂ) * (ρ i).read T = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hz i hi, Complex.ofReal_zero, zero_mul]
      have hm : ∑ i ∈ s, p i * entropy (ρ i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
      have hl : ∑ i ∈ s, entropyWeight (p i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hz i hi]; simp [entropyWeight]
      refine ⟨ρ a, fun T => ?_, ?_⟩
      · simp [Finset.sum_insert ha, hr T, hpa₁]
      · rw [Finset.sum_insert ha, Finset.sum_insert ha, hm, hl, hpa₁]
        simp [entropyWeight]
    · have hqpos : 0 < q := lt_of_le_of_ne hq (fun he => hpa₁ (sub_eq_zero.mp he.symm).symm)
      let r (i : ι) := p i / q
      have hr₁ : ∑ i ∈ s, r i = 1 := by
        simp only [r, ← Finset.sum_div, hqsum, div_self hqpos.ne']
      have hrp (i : ι) : q * r i = p i := mul_div_cancel₀ _ hqpos.ne'
      obtain ⟨σ, hσ, hlo, hhi⟩ := ih r (fun i hi => div_nonneg (hps i hi) hq) hr₁
      have hap : p a ∈ Set.Icc (0 : ℝ) 1 := ⟨hpa, sub_nonneg.mp hq⟩
      obtain ⟨τ, hτ⟩ := binary_mixture σ (ρ a) hap
      obtain ⟨hτlo, hτhi⟩ := entropy_mixture hap hτ
      have hm : q * (∑ i ∈ s, r i * entropy (ρ i)) = ∑ i ∈ s, p i * entropy (ρ i) := by
        simp only [Finset.mul_sum, ← mul_assoc, hrp]
      have hl : ∑ i ∈ s, entropyWeight (p i) =
          q * (∑ i ∈ s, entropyWeight (r i)) + entropyWeight q := by
        calc
          _ = ∑ i ∈ s, (r i * entropyWeight q + q * entropyWeight (r i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hrp i]
            exact Real.negMulLog_mul q (r i)
          _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hr₁, one_mul, add_comm]
      refine ⟨τ, fun T => ?_, ?_, ?_⟩
      · rw [hτ, hσ, Finset.sum_insert ha, Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        change (q : ℂ) * ((r i : ℂ) * (ρ i).read T) = _
        rw [← mul_assoc, ← Complex.ofReal_mul, hrp]
      · rw [Finset.sum_insert ha, ← hm]
        exact (add_le_add_right (mul_le_mul_of_nonneg_left hlo hq) _).trans hτlo
      · calc
          entropy τ ≤ p a * entropy (ρ a) + q * entropy σ +
              (entropyWeight (p a) + entropyWeight q) := hτhi
          _ ≤ p a * entropy (ρ a) + q * ((∑ i ∈ s, r i * entropy (ρ i)) +
              ∑ i ∈ s, entropyWeight (r i)) + (entropyWeight (p a) + entropyWeight q) :=
            add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hhi hq) _) _
          _ = _ := by rw [mul_add, hm, Finset.sum_insert ha, Finset.sum_insert ha, hl]; ring

/-- The finite labeled mixture bounds apply to any state with the prescribed readings. -/
theorem entropy_finite_mixture {ι : Type*} (s : Finset ι) (ρ : ι → State H) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h₁ : ∑ i ∈ s, p i = 1) (τ : State H)
    (hτ : ∀ T : Op H, τ.read T = ∑ i ∈ s, (p i : ℂ) * (ρ i).read T) :
    (∑ i ∈ s, p i * entropy (ρ i)) ≤ entropy τ ∧
    entropy τ ≤ (∑ i ∈ s, p i * entropy (ρ i)) + ∑ i ∈ s, entropyWeight (p i) := by
  obtain ⟨σ, hσ, hlo, hhi⟩ := finite_mixture s ρ p hp h₁
  rw [entropy_eq_of_read_eq τ σ fun T => (hτ T).trans (hσ T).symm]
  exact ⟨hlo, hhi⟩

end FiniteMixture


end QG.Scalar.Records
