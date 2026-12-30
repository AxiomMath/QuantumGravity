import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingHierarchy

/-! The grazing polynomial hierarchy on a time interval centered at zero. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MvPolynomial Set QG.Scalar.Laboratory
open scoped Matrix Topology
open private grazingForcing_congr from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingHierarchy

set_option autoImplicit false
set_option maxHeartbeats 1000000

local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

private theorem grazingHierarchy_glue_deriv {f g : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (agree : f 0 = g 0)
    (forward : 0 ≤ t → HasDerivAt f v t) (backward : t ≤ 0 → HasDerivAt g v t) :
    HasDerivAt (fun s => if 0 ≤ s then f s else g s) v t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · apply (backward ht.le).congr_of_eventuallyEq
    exact (gt_mem_nhds ht).mono fun s hs => ite_eq_right (not_le.mpr hs)
  · have hLeft : HasDerivWithinAt (fun s => if 0 ≤ s then f s else g s) v (Iic 0) 0 := by
      refine (backward le_rfl).hasDerivWithinAt.congr_of_mem (fun s hs => ?_) (mem_Iic.mpr le_rfl)
      rcases lt_or_eq_of_le (mem_Iic.mp hs) with hs | rfl
      · exact ite_eq_right (not_le.mpr hs)
      · simpa only [ite_eq_left le_rfl] using agree
    have hRight : HasDerivWithinAt (fun s => if 0 ≤ s then f s else g s) v (Ici 0) 0 :=
      (forward le_rfl).hasDerivWithinAt.congr_of_mem (fun _ hs => ite_eq_left (mem_Ici.mp hs))
        (mem_Ici.mpr le_rfl)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hLeft.union hRight
  · apply (forward ht.le).congr_of_eventuallyEq
    exact (lt_mem_nhds ht).mono fun s hs => ite_eq_left (le_of_lt hs)

section

variable {ι τ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype κ]

omit [DecidableEq ι] in
private theorem grazingHierarchy_rate_neg (A B C Z : Matrix ι ι ℂ) :
    grazingGaussianRate (-A) (-B) (-C) Z = -grazingGaussianRate A B C Z := by
  simp only [grazingGaussianRate, Matrix.transpose_neg, neg_mul, mul_neg, neg_add, neg_neg]

omit [DecidableEq ι] in
private theorem grazingHierarchy_quadratic_neg (A : Matrix ι ι ℂ) (p : MvPolynomial ι ℂ) :
    pilotGrazingQuadratic (-A) p = -pilotGrazingQuadratic A p := by
  simp only [pilotGrazingQuadratic, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_neg]

omit [DecidableEq ι] in
private theorem grazingHierarchy_H₂_neg (A B C Z : Matrix ι ι ℂ) (p : MvPolynomial ι ℂ) :
    pilotGrazingH₂ (-A) (-B) (-C) Z p = -pilotGrazingH₂ A B C Z p := by
  simp only [pilotGrazingH₂, grazingHierarchy_quadratic_neg, Matrix.neg_apply, Matrix.trace_neg,
    mul_neg, neg_smul, Finset.sum_neg_distrib, smul_neg, neg_add]

omit [DecidableEq ι] in
private theorem grazingHierarchy_forcing_neg (Z : Matrix ι ι ℂ) (u v : ℕ → κ → List ι)
    (D : ℕ → κ → Matrix τ τ ℂ) (p : ℕ → τ → MvPolynomial ι ℂ) (j : ℕ) (a : τ) :
    pilotGrazingForcing Z u v (fun i l => -D i l) p j a = -pilotGrazingForcing Z u v D p j a := by
  simp only [pilotGrazingForcing, pilotGrazingOperator, Matrix.neg_apply, neg_smul,
    Finset.sum_neg_distrib]

end

/-- Reflect the data to solve backward from the common initial polynomials and
join the coefficient derivatives across zero. -/
theorem pilotGrazingHierarchy_signed (ι τ κ : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype κ]
    (n r k : ℕ) {T R : ℝ} (hT : 0 < T) (hR : 1 ≤ R) :
    ∃ K ≥ (1:ℝ), ∀ (A B C Z : ℝ → Matrix ι ι ℂ) (d : ℝ → Matrix τ τ ℂ)
      (u v : ℕ → κ → List ι) (D : ℝ → ℕ → κ → Matrix τ τ ℂ)
      (w : ℕ → τ → MvPolynomial ι ℂ),
    (∀ i j, ContinuousOn (fun t => B t i j) (Icc (-T) T) ∧
      ContinuousOn (fun t => C t i j) (Icc (-T) T) ∧ ContinuousOn (fun t => Z t i j) (Icc (-T) T)) →
    (∀ a b, ContinuousOn (fun t => d t a b) (Icc (-T) T)) →
    (∀ i < k, ∀ j, (u i j).length + (v i j).length ≤ r ∧
      ∀ a b, ContinuousOn (fun t => D t i j a b) (Icc (-T) T)) →
    (∀ t ∈ Icc (-T) T, (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
      (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
      (∀ a b, ‖d t a b‖ ≤ R) ∧ (∀ i < k, ∀ j a b, ‖D t i j a b‖ ≤ R)) →
    (∀ j ≤ k, ∀ a, (w j a).totalDegree ≤ n+j*r ∧ ∀ m, ‖coeff m (w j a)‖ ≤ R) →
    ∃ p : ℝ → ℕ → τ → MvPolynomial ι ℂ, ∀ j ≤ k, p 0 j = w j ∧
      (∀ t a, (p t j a).totalDegree ≤ n+j*r) ∧
      ∀ t ∈ Icc (-T) T, ∀ a m, ‖coeff m (p t j a)‖ ≤ K ∧
        HasDerivAt (fun s => coeff m (p s j a)) (coeff m ((-Complex.I) •
          (pilotGrazingH₂ (A t) (B t) (C t) (Z t) (p t j a) +
            pilotGrazingQuadratic (grazingGaussianRate (A t) (B t) (C t) (Z t)) (p t j a) +
            (∑ b, d t a b • p t j b) + pilotGrazingForcing (Z t) u v (D t) (p t) j a))) t := by
  obtain ⟨K, hK, hSolve⟩ := pilotGrazingHierarchy ι τ κ n r k hT hR
  refine ⟨K, hK, ?_⟩
  intro A B C Z d u v D w hBCZ hd hWords hData hw
  have hSub : Icc (0 : ℝ) T ⊆ Icc (-T) T := fun _ ht =>
    ⟨(neg_nonpos.mpr hT.le).trans ht.1, ht.2⟩
  have hReflect : MapsTo (fun t : ℝ => -t) (Icc 0 T) (Icc (-T) T) := fun _ ht =>
    ⟨neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hT.le⟩
  obtain ⟨pPlus, hpPlus⟩ := hSolve A B C Z d u v D w
    (fun i j => ⟨(hBCZ i j).1.mono hSub, (hBCZ i j).2.1.mono hSub, (hBCZ i j).2.2.mono hSub⟩)
    (fun a b => (hd a b).mono hSub)
    (fun i hi j => ⟨(hWords i hi j).1, fun a b => ((hWords i hi j).2 a b).mono hSub⟩)
    (fun t ht => hData t (hSub ht)) hw
  obtain ⟨pMinus, hpMinus⟩ :=
    hSolve (fun t => -A (-t)) (fun t => -B (-t)) (fun t => -C (-t)) (fun t => Z (-t))
      (fun t => -d (-t)) u v (fun t i j => -D (-t) i j) w
      (fun i j => by
        simp only [Matrix.neg_apply]
        exact ⟨((hBCZ i j).1.comp continuousOn_neg hReflect).neg,
          ((hBCZ i j).2.1.comp continuousOn_neg hReflect).neg,
          (hBCZ i j).2.2.comp continuousOn_neg hReflect⟩)
      (fun a b => by
        simp only [Matrix.neg_apply]
        exact ((hd a b).comp continuousOn_neg hReflect).neg)
      (fun i hi j => ⟨(hWords i hi j).1, fun a b => by
        simp only [Matrix.neg_apply]
        exact (((hWords i hi j).2 a b).comp continuousOn_neg hReflect).neg⟩)
      (fun t ht => by
        obtain ⟨hC, hZ, hBCZt, hdt, hDt⟩ := hData (-t) (hReflect ht)
        simp only [Matrix.transpose_neg, hC, Matrix.neg_apply, norm_neg]
        exact ⟨trivial, hZ, hBCZt, hdt, hDt⟩) hw
  let p (t : ℝ) := if 0 ≤ t then pPlus t else pMinus (-t)
  refine ⟨p, ?_⟩
  intro j hj
  refine ⟨by simpa only [p, ite_eq_left le_rfl] using (hpPlus j hj).1, ?_, ?_⟩
  · intro t a
    by_cases ht : 0 ≤ t
    · simpa only [p, ite_eq_left ht] using (hpPlus j hj).2.1 t a
    · simpa only [p, ite_eq_right ht] using (hpMinus j hj).2.1 (-t) a
  intro t ht a m
  have hPos (hs : 0 ≤ t) : t ∈ Icc 0 T := ⟨hs, ht.2⟩
  have hNeg (hs : t ≤ 0) : -t ∈ Icc 0 T := ⟨neg_nonneg.mpr hs, neg_le.mp ht.1⟩
  have hRight (s : ℝ) (hs : 0 ≤ s) : p s = pPlus s := ite_eq_left hs
  have hLeft (s : ℝ) (hs : s ≤ 0) (i : ℕ) (hi : i ≤ k) : p s i = pMinus (-s) i := by
    rcases lt_or_eq_of_le hs with hs | rfl
    · simp only [p, ite_eq_right (not_le.mpr hs)]
    · simpa only [p, ite_eq_left le_rfl, neg_zero] using ((hpPlus i hi).1).trans (hpMinus i hi).1.symm
  constructor
  · by_cases hs : 0 ≤ t
    · rw [hRight t hs]
      exact ((hpPlus j hj).2.2 t (hPos hs) a m).1
    · rw [hLeft t (le_of_not_ge hs) j hj]
      exact ((hpMinus j hj).2.2 (-t) (hNeg (le_of_not_ge hs)) a m).1
  · have hCoeff : (fun s => coeff m (p s j a)) =
        fun s => if 0 ≤ s then coeff m (pPlus s j a) else coeff m (pMinus (-s) j a) := by
      funext s
      by_cases hs : 0 ≤ s
      · simp only [p, ite_eq_left hs]
      · simp only [p, ite_eq_right hs]
    rw [hCoeff]
    refine grazingHierarchy_glue_deriv ?_ ?_ ?_
    · rw [neg_zero, (hpPlus j hj).1, (hpMinus j hj).1]
    · intro hs
      rw [hRight t hs]
      exact ((hpPlus j hj).2.2 t (hPos hs) a m).2
    · intro hs
      have hForce := grazingForcing_congr (Z t) u v (D t) j
        (fun i hi => hLeft t hs i (hi.le.trans hj)) a
      rw [hForce, hLeft t hs j hj]
      have hBack := (((hpMinus j hj).2.2 (-t) (hNeg hs) a m).2).scomp t (hasDerivAt_neg' t)
      simpa only [Function.comp_def, neg_neg, grazingHierarchy_H₂_neg,
        grazingHierarchy_rate_neg, grazingHierarchy_quadratic_neg, Matrix.neg_apply,
        neg_smul, Finset.sum_neg_distrib, grazingHierarchy_forcing_neg, ← neg_add, smul_neg,
        coeff_neg, one_smul] using hBack

end QG.Scalar.Measurements.Stations
