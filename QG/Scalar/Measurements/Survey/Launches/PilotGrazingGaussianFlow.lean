import QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianOperator
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolynomialFlow

/-! Forced Weyl evolution on the polynomial factors of the grazing Gaussian. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial QG.Scalar.Laboratory Set
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 500000

local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

private def gaussianFlowTruncate {ι : Type} (n : ℕ) (p : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ := by
  classical
  exact ∑ m ∈ p.support.filter (fun m => m.degree ≤ n), monomial m (coeff m p)

private theorem gaussianFlowTruncate_coeff {ι : Type} (n : ℕ) (p : MvPolynomial ι ℂ)
    (m : ι →₀ ℕ) :
    coeff m (gaussianFlowTruncate n p) = if m.degree ≤ n then coeff m p else 0 := by
  classical
  simp only [gaussianFlowTruncate, coeff_sum, coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_filter, mem_support_iff]
  by_cases h : m.degree ≤ n <;> simp [h, and_comm]
  exact Eq.symm

private theorem gaussianFlowTruncate_degree {ι : Type} (n : ℕ) (p : MvPolynomial ι ℂ) :
    (gaussianFlowTruncate n p).totalDegree ≤ n := by
  classical
  unfold gaussianFlowTruncate
  apply totalDegree_finsetSum_le
  intro m hm
  exact (totalDegree_monomial_le _ _).trans (Finset.mem_filter.mp hm).2

private theorem gaussianFlowTruncate_eq {ι : Type} {n : ℕ} {p : MvPolynomial ι ℂ}
    (hp : p.totalDegree ≤ n) : gaussianFlowTruncate n p = p := by
  ext m
  rw [gaussianFlowTruncate_coeff]
  by_cases h : m.degree ≤ n
  · simp [h]
  · simp only [h, ite_false]
    exact (notMem_support_iff.mp fun hm => h ((le_totalDegree hm).trans hp)).symm

/-- Evolve the forced Weyl quadratic after taking out the chosen Gaussian phase. -/
theorem pilotGrazingGaussianFlow (ι τ : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] (n : ℕ)
    {T R : ℝ} (hT : 0 < T) (hR : 1 ≤ R) :
    ∃ K ≥ (1 : ℝ), ∀ (A B C Z : ℝ → Matrix ι ι ℂ) (d : ℝ → Matrix τ τ ℂ)
      (f : ℝ → τ → MvPolynomial ι ℂ) (u : τ → MvPolynomial ι ℂ),
    (∀ i j, ContinuousOn (fun t => B t i j) (Icc 0 T) ∧
      ContinuousOn (fun t => C t i j) (Icc 0 T) ∧ ContinuousOn (fun t => Z t i j) (Icc 0 T)) →
    (∀ a b, ContinuousOn (fun t => d t a b) (Icc 0 T)) →
    (∀ a m, ContinuousOn (fun t => coeff m (f t a)) (Icc 0 T)) →
    (∀ t ∈ Icc 0 T, (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
      (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
      (∀ a b, ‖d t a b‖ ≤ R) ∧
      ∀ a, (f t a).totalDegree ≤ n ∧ ∀ m, ‖coeff m (f t a)‖ ≤ R) →
    (∀ a, (u a).totalDegree ≤ n ∧ ∀ m, ‖coeff m (u a)‖ ≤ R) →
    ∃ p : ℝ → τ → MvPolynomial ι ℂ, p 0 = u ∧ (∀ t a, (p t a).totalDegree ≤ n) ∧
      ∀ t ∈ Icc 0 T, ∀ a m, ‖coeff m (p t a)‖ ≤ K ∧
        HasDerivAt (fun s => coeff m (p s a)) (coeff m ((-Complex.I) •
          (pilotGrazingH₂ (A t) (B t) (C t) (Z t) (p t a) +
            pilotGrazingQuadratic (grazingGaussianRate (A t) (B t) (C t) (Z t)) (p t a) +
            (∑ b, d t a b • p t b) + f t a))) t := by
  classical
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let R' := R + (Fintype.card ι : ℝ) * (R * R)
  let S := R' + (Fintype.card ι : ℝ) * R'
  have hRR : R ≤ R' := le_add_of_nonneg_right (by positivity)
  have hR'S : R' ≤ S := le_add_of_nonneg_right (by positivity)
  have hRS : R ≤ S := hRR.trans hR'S
  obtain ⟨K, hK, hFlow⟩ := pilotGrazingPolynomialFlow ι τ n hT (hR.trans hRS)
  refine ⟨K, hK, ?_⟩
  intro A B C Z d f u hBCZ hd hf hData hu
  let P (t : ℝ) : Matrix ι ι ℂ := (Complex.I / 2) • C t
  let M (t : ℝ) := B t + Z t * C t
  let Q (t : ℝ) := -M t
  let c (t : ℝ) : ℂ := -(M t).trace / 2
  let D (t : ℝ) : Matrix τ τ ℂ := (-Complex.I) • d t + Matrix.diagonal (fun _ : τ => c t)
  let F (t : ℝ) (a : τ) := (-Complex.I) • f t a
  have hMcont (i j : ι) : ContinuousOn (fun t => M t i j) (Icc 0 T) := by
    simp only [M, Matrix.add_apply, Matrix.mul_apply]
    exact (hBCZ i j).1.add (continuousOn_finsetSum _ fun k _ =>
      (hBCZ i k).2.2.mul (hBCZ k j).2.1)
  have hPQ (i j : ι) : ContinuousOn (fun t => P t i j) (Icc 0 T) ∧
      ContinuousOn (fun t => Q t i j) (Icc 0 T) := by
    constructor
    · change ContinuousOn (fun t => (Complex.I / 2) • C t i j) (Icc 0 T)
      exact (hBCZ i j).2.1.const_smul (Complex.I / 2)
    · exact (hMcont i j).neg
  have hc (t : ℝ) : c t = -(∑ i, M t i i) / 2 := rfl
  have hcCont : ContinuousOn c (Icc 0 T) := by
    change ContinuousOn (fun t => -(∑ i, M t i i) / 2) (Icc 0 T)
    exact (continuousOn_finsetSum _ fun i _ => hMcont i i).neg.div_const _
  have hDcont (a b : τ) : ContinuousOn (fun t => D t a b) (Icc 0 T) := by
    simp only [D, Matrix.add_apply, Matrix.smul_apply]
    refine ((hd a b).const_smul (-Complex.I)).add ?_
    by_cases hab : a = b
    · subst b
      simpa only [Matrix.diagonal_apply_eq] using hcCont
    · simpa only [Matrix.diagonal_apply_ne _ hab] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc 0 T))
  have hFcont (a : τ) (m : ι →₀ ℕ) : ContinuousOn (fun t => coeff m (F t a)) (Icc 0 T) := by
    simp only [F, MvPolynomial.coeff_smul]
    exact (hf a m).const_smul (-Complex.I)
  have hMbound (t : ℝ) (ht : t ∈ Icc 0 T) (i j : ι) : ‖M t i j‖ ≤ R' := by
    have H := (hData t ht).2.2.1
    have hProd : ‖(Z t * C t) i j‖ ≤ (Fintype.card ι : ℝ) * (R * R) := by
      rw [Matrix.mul_apply]
      calc
        _ ≤ ∑ _ : ι, R * R := norm_sum_le_of_le _ fun k _ =>
          (norm_mul_le _ _).trans (mul_le_mul ((H i k).2.2) ((H k j).2.1) (norm_nonneg _) hR0)
        _ = _ := by simp [nsmul_eq_mul]
    exact (norm_add_le _ _).trans (add_le_add (H i j).1 hProd)
  have hcbound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖c t‖ ≤ (Fintype.card ι : ℝ) * R' := by
    rw [hc, norm_div, norm_neg, Complex.norm_ofNat]
    calc
      _ ≤ ‖∑ i, M t i i‖ := div_le_self (norm_nonneg _) (by norm_num)
      _ ≤ ∑ _ : ι, R' := norm_sum_le_of_le _ fun i _ => hMbound t ht i i
      _ = _ := by simp [nsmul_eq_mul]
  have hCoeff (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∀ i j, ‖P t i j‖ ≤ S ∧ ‖Q t i j‖ ≤ S) ∧
      (∀ a b, ‖D t a b‖ ≤ S) ∧
      ∀ a, (F t a).totalDegree ≤ n ∧ ∀ m, ‖coeff m (F t a)‖ ≤ S := by
    obtain ⟨_, _, hBCZt, hdt, hft⟩ := hData t ht
    refine ⟨fun i j => ⟨?_, ?_⟩, fun a b => ?_, fun a => ⟨?_, ?_⟩⟩
    · simp only [P, Matrix.smul_apply, norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
        (((hBCZt i j).2.1).trans hRS)
    · simpa only [Q, Matrix.neg_apply, norm_neg] using (hMbound t ht i j).trans hR'S
    · change ‖(-Complex.I) • d t a b + (Matrix.diagonal (fun _ : τ => c t)) a b‖ ≤ S
      apply (norm_add_le _ _).trans
      apply add_le_add
      · simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using (hdt a b).trans hRR
      · by_cases hab : a = b
        · subst b
          simpa only [Matrix.diagonal_apply_eq] using hcbound t ht
        · rw [Matrix.diagonal_apply_ne _ hab, norm_zero]
          positivity
    · exact (totalDegree_smul_le _ _).trans (hft a).1
    · intro m
      simpa only [F, MvPolynomial.coeff_smul, norm_smul, norm_neg, Complex.norm_I, one_mul]
        using ((hft a).2 m).trans hRS
  have hWeyl (t : ℝ) (ht : t ∈ Icc 0 T) (r : τ → MvPolynomial ι ℂ) (a : τ) :
      (-Complex.I) •
          (pilotGrazingH₂ (A t) (B t) (C t) (Z t) (r a) +
            pilotGrazingQuadratic (grazingGaussianRate (A t) (B t) (C t) (Z t)) (r a) +
            (∑ b, d t a b • r b) + f t a) =
        grazingPolynomialTransport (P t) (Q t) 0 (r a) + (∑ b, D t a b • r b) + F t a := by
    have hOp := pilotGrazingGaussianOperator (A t) (B t) (C t) (Z t)
      (hData t ht).1 (hData t ht).2.1 (r a)
    change _ + _ = Complex.I • grazingPolynomialTransport (P t) (Q t) (c t) (r a) at hOp
    have hMix : (∑ b, D t a b • r b) =
        (-Complex.I) • (∑ b, d t a b • r b) + c t • r a := by
      simp only [D, Matrix.add_apply, Matrix.smul_apply, add_smul, Finset.sum_add_distrib,
        smul_assoc, Finset.smul_sum]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp only [Matrix.diagonal_apply_eq]
      · intro b _ hb
        simp only [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_smul]
      · simp
    rw [hOp, hMix]
    have hScalar : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [smul_add, smul_add, smul_smul, hScalar, one_smul]
    simp only [F, grazingPolynomialTransport, zero_smul, add_zero]
    abel
  obtain ⟨w, hw, hW⟩ := hFlow P Q D F u hPQ hDcont hFcont hCoeff
    (fun a => ⟨(hu a).1, fun m => ((hu a).2 m).trans hRS⟩)
  let p (t : ℝ) (a : τ) := gaussianFlowTruncate n (w t a)
  have hp (t : ℝ) (a : τ) : (p t a).totalDegree ≤ n := gaussianFlowTruncate_degree n _
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T) : p t = w t := funext fun a =>
    gaussianFlowTruncate_eq (hW t ht a).1
  have hp₀ : p 0 = u := (hEq 0 ⟨le_rfl, hT.le⟩).trans hw
  refine ⟨p, hp₀, hp, fun t ht a m => ⟨?_, ?_⟩⟩
  · rw [hEq t ht]
    exact ((hW t ht a).2 m).1
  · rw [hWeyl t ht (p t) a]
    by_cases hm : m.degree ≤ n
    · have hKeep (s : ℝ) : coeff m (p s a) = coeff m (w s a) := by
        simp only [p, gaussianFlowTruncate_coeff, hm, ite_true]
      simp only [hKeep, hEq t ht]
      exact ((hW t ht a).2 m).2
    · have hDrop (s : ℝ) : coeff m (p s a) = 0 := by
        simp only [p, gaussianFlowTruncate_coeff, hm, ite_false]
      let G := grazingPolynomialTransport (P t) (Q t) 0 (p t a) +
        (∑ b, D t a b • p t b) + F t a
      change HasDerivAt (fun s => coeff m (p s a)) (coeff m G) t
      have hG : G.totalDegree ≤ n := by
        apply (totalDegree_add _ _).trans
        refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ((hCoeff t ht).2.2 a).1
        · exact grazingPolynomialTransport_degree _ _ _ (hp t a)
        · apply totalDegree_finsetSum_le
          intro b _
          exact (totalDegree_smul_le _ _).trans (hp t b)
      have hZero : coeff m G = 0 :=
        notMem_support_iff.mp fun hs => hm ((le_totalDegree hs).trans hG)
      simp only [hDrop, hZero]
      exact hasDerivAt_const t (0 : ℂ)

end QG.Scalar.Measurements.Stations
