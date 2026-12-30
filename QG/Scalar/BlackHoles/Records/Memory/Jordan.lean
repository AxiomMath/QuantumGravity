import QG.Scalar.BlackHoles.Records.Memory.Entropy
import QG.Witness.Dilation

/-! Signed spectral decomposition and a common binary mixture at a prescribed distance. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel Witness Recognition

variable {H : Hilbert} {ι : Type} [Fintype ι]

/-- Construct a state from a finite ensemble, allowing repeated vectors and zero weights. -/
theorem ensemble_state (b : ι → H.E) (hb : ∀ i, ‖b i‖ = 1)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ ρ : State H, ∀ T : Op H, ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ := by
  let w (i : ι) := (Real.sqrt (p i) : ℂ) • b i
  obtain ⟨v,hv,hr⟩ := countSquares (K := H) (v := w) (by exact Summable.of_finite)
  have hn (i : ι) : ‖w i‖ ^ 2 = p i := by
    unfold w
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), hb, mul_one, Real.sq_sqrt (hp i)]
  rw [tsum_fintype, Finset.sum_congr rfl (fun i _ => hn i), hs] at hv
  refine ⟨⟨v,hv⟩,fun T => (hr T).tsum_eq.trans ?_⟩
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  simp only [w, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]

private theorem read_expansion (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) (T : Op H) :
    ρ.read T = ∑ i, ⟪b i,T (densityOperator ρ (b i))⟫_ℂ := by
  have h (i : ι) : ⟪b i,T (densityOperator ρ (b i))⟫_ℂ =
      readFunctional ρ (outer (b i) (T.adjoint (b i))) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, densityOperator_entry]
    rfl
  simp_rw [h]
  rw [← map_sum]
  apply congrArg (readFunctional ρ)
  apply ContinuousLinearMap.ext
  intro x
  simpa only [sum_apply, outer, InnerProductSpace.rankOne_apply,
    ContinuousLinearMap.adjoint_inner_left] using (b.sum_repr' (T x)).symm

theorem signed_spectral [FiniteDimensional ℂ H.E] (ρ σ : State H) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H.E)) ℂ H.E)
      (f : Fin (Module.finrank ℂ H.E) → ℝ),
      (∑ i, f i) = 0 ∧ (∑ i, |f i|) ≤ predual ρ σ ∧
      ∀ T : Op H, ρ.read T - σ.read T = ∑ i, (f i : ℂ) * ⟪b i,T (b i)⟫_ℂ := by
  let D := densityOperator ρ - densityOperator σ
  have hD : D.IsSymmetric :=
    ((densityOperator_positive ρ).toLinearMap.isSymmetric.sub
      (densityOperator_positive σ).toLinearMap.isSymmetric)
  let b := hD.eigenvectorBasis rfl
  let f := hD.eigenvalues rfl
  have he (i) : densityOperator ρ (b i) - densityOperator σ (b i) = (f i : ℂ) • b i :=
    hD.apply_eigenvectorBasis rfl i
  have hf (i) : f i = basisProb ρ b i - basisProb σ b i := by
    have h := congrArg (fun x => (⟪b i,x⟫_ℂ).re) (he i)
    simpa only [inner_sub_right, Complex.sub_re, densityOperator_entry, inner_smul_right,
      b.inner_eq_one, mul_one, Complex.ofReal_re, basisProb] using h.symm
  refine ⟨b,f,?_,?_,fun T => ?_⟩
  · simp only [hf, Finset.sum_sub_distrib, basisProb_sum, sub_self]
  · simpa only [hf] using basisProb_dist ρ σ b
  · rw [read_expansion ρ b, read_expansion σ b, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← inner_sub_right, ← map_sub, he, map_smul, inner_smul_right]

private theorem signed_weights (f q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hf : ∑ i, f i = 0) {t : ℝ} (ht : 0 < t) (h : ∑ i, |f i| ≤ 2*t) :
    ∃ a b : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      (∀ i, 0 ≤ b i) ∧ (∑ i, b i) = 1 ∧ ∀ i, f i = t * (a i - b i) := by
  let r := t - (∑ i, |f i|) / 2
  have hr : 0 ≤ r := by unfold r; linarith
  let a (i : ι) := ((|f i| + f i)/2 + r*q i)/t
  let b (i : ι) := ((|f i| - f i)/2 + r*q i)/t
  refine ⟨a,b,fun i => ?_,?_,fun i => ?_,?_,fun i => ?_⟩
  · exact div_nonneg (add_nonneg (div_nonneg (by linarith [neg_le_abs (f i)]) zero_le_two)
      (mul_nonneg hr (hq i))) ht.le
  · simp only [a, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hq1, hf,
      div_eq_iff ht.ne']
    unfold r
    ring
  · exact div_nonneg (add_nonneg (div_nonneg (sub_nonneg.mpr (le_abs_self _)) zero_le_two)
      (mul_nonneg hr (hq i))) ht.le
  · simp only [b, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hq1, hf, div_eq_iff ht.ne']
    unfold r
    ring
  · unfold a b
    field_simp
    ring

/-- Padding both signed parts by the same state permits an upper bound on
distance in place of the exact norm, even when the two states coincide. -/
theorem signed_states [FiniteDimensional ℂ H.E] {ρ σ : State H} {t : ℝ} (ht : 0 < t)
    (hd : predual ρ σ ≤ 2*t) :
    ∃ u v : State H, ∀ T : Op H, ρ.read T - σ.read T = (t : ℂ) * (u.read T - v.read T) := by
  obtain ⟨b,f,hf,habs,hr⟩ := signed_spectral ρ σ
  obtain ⟨a,c,ha,ha1,hc,hc1,he⟩ :=
    signed_weights f _ (basisProb_nonneg ρ b) (basisProb_sum ρ b) hf ht (habs.trans hd)
  obtain ⟨u,hu⟩ := ensemble_state b b.norm_eq_one a ha ha1
  obtain ⟨v,hv⟩ := ensemble_state b b.norm_eq_one c hc hc1
  refine ⟨u,v,fun T => ?_⟩
  rw [hr,hu,hv,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he i, Complex.ofReal_mul, Complex.ofReal_sub, mul_assoc, sub_mul]

end QG.Scalar.Records
