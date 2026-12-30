import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedJetConstraints
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialValues
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

/-! Fourier synthesis on an arbitrary ADM Cauchy slice, with its scalar value
supplied independently of the ADM rate list. -/

noncomputable section
open MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private covariantValue covariantValue_zero analyticAt_covariantValue from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialValues

set_option maxRecDepth 4500
set_option maxHeartbeats 4000000

private def scalarJetCoefficient (k : Index) (j : RateIndex) (z : ValueIndex → ℝ) : ℝ :=
  Fin.cases (fun j => match j with
    | .inr (.inr (.inl _)) => scalarCauchyCoefficient none z
    | .inr (.inr (.inr (.inl i))) => scalarCauchyCoefficient (some i) z
    | _ => 0) (fun i j => if j = .inr (.inr (.inr (.inl i))) then 1 else 0) k j

private theorem analyticAt_scalarJetCoefficient (k : Index) (j : RateIndex) :
    AnalyticAt ℝ (scalarJetCoefficient k j) 0 := by
  refine Fin.cases ?_ (fun i => ?_) k
  · rcases j with _ | _ | _ | i | _ | _
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_scalarCauchyCoefficient none
    · exact analyticAt_scalarCauchyCoefficient (some i)
    · exact analyticAt_const
    · exact analyticAt_const
  · change AnalyticAt ℝ (fun _ : ValueIndex → ℝ =>
        if j = .inr (.inr (.inr (.inl i))) then (1 : ℝ) else 0) 0
    exact analyticAt_const

private theorem scalarJetCoefficient_sum (k : Index) (H : DensityValues) (D : DensityRates) :
    ∑ j, scalarJetCoefficient k j (densityValueOffset H) * D.entry j = densityCauchyScalarJet H D k := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [scalarJetCoefficient, Fin.cases_zero, Fintype.sum_sum_type, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, DensityRates.entry, scalarCauchyCoefficient, perturbValues_densityValueOffset, densityCauchyScalarJet]
    rw [div_mul_eq_mul_div]
  · simp only [scalarJetCoefficient, Fin.cases_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, DensityRates.entry, densityCauchyScalarJet]

private def densityJetCoefficient (c : Constants) (k : ReducedRate) (j : RateIndex)
    (z : ValueIndex → ℝ) : ℝ :=
  k.2.elim (fun ij => metricCauchyCoefficient c (k.1, ij.1, ij.2) j z)
    (fun _ => scalarJetCoefficient k.1 j z)

private theorem analyticAt_densityJetCoefficient (c : Constants) (k : ReducedRate) (j : RateIndex) :
    AnalyticAt ℝ (densityJetCoefficient c k j) 0 := by
  rcases k with ⟨k, ij | u⟩
  · exact analyticAt_metricCauchyCoefficient c (k, ij.1, ij.2) j
  · exact analyticAt_scalarJetCoefficient k j

private theorem densityJetCoefficient_sum (c : Constants) (k : ReducedRate)
    (H : DensityValues) (D : DensityRates) :
    ∑ j, densityJetCoefficient c k j (densityValueOffset H) * D.entry j =
      k.2.elim (fun ij => densityCauchyMetricJet c H D k.1 ij.1 ij.2)
        (fun _ => densityCauchyScalarJet H D k.1) := by
  rcases k with ⟨k, ij | u⟩
  · exact metricCauchyCoefficient_sum c H D k ij.1 ij.2
  · exact scalarJetCoefficient_sum k H D

/-- On one small weighted Fourier ball, synthesis keeps the complete
configuration in L¹ and all the completed first rates in L¹ and L². -/
theorem exists_densityCauchyFourierChart (c : Constants) (s : ℕ) :
    ∃ ε K : ℝ≥0∞, 0 < ε ∧ K < ∞ ∧
      ∀ (Q : ℝ) (F : (ValueIndex ⊕ Unit) → ModeDensity) (W : RateIndex → ModeDensity)
        (b w : ℝ≥0∞) (H : ℝ → Space3 → DensityValues) (D : ℝ → Space3 → DensityRates)
        (φ : ℝ → Function3),
        (∀ i l, Measurable (F i l)) → (∀ j l, Measurable (W j l)) → b ≤ ε → w < ∞ →
        (∀ i, modeSourceNorm s 1 (F i) ≤ b) →
        (∀ j, modeSourceNorm s 1 (W j) ≤ w) → (∀ j, modeSourceNorm s 2 (W j) ≤ w) →
        (∀ θ x i, evalMode Q (F (.inl i)) θ x = (densityValueOffset (H θ x) i : ℂ)) →
        (∀ θ x j, evalMode Q (W j) θ x = ((D θ x).entry j : ℂ)) →
        (∀ θ x, evalMode Q (F (.inr ())) θ x = (φ θ x : ℂ)) →
        ∃ V : ReducedComponent → ModeDensity, ∃ R : ReducedRate → ModeDensity,
          (∀ i l, Measurable (V i l)) ∧ (∀ j l, Measurable (R j l)) ∧
          (∀ i, ModeConjugateSymmetric (V i)) ∧ (∀ j, ModeConjugateSymmetric (R j)) ∧
          (∀ i, modeSourceNorm s 1 (V i) ≤ K * b) ∧
          (∀ j, modeSourceNorm s 1 (R j) ≤ K * w) ∧
          (∀ j, modeSourceNorm s 2 (R j) ≤ K * w) ∧
          (∀ θ x i, evalMode Q (V i) θ x = ((i.elim (fun ij =>
            densityCauchyMetric (H θ x) ij.1 ij.2 - flat4 ij.1 ij.2) (fun _ => φ θ x) : ℝ) : ℂ)) ∧
          (∀ θ x j, evalMode Q (R j) θ x = ((j.2.elim (fun ij =>
            densityCauchyMetricJet c (H θ x) (D θ x) j.1 ij.1 ij.2)
            (fun _ => densityCauchyScalarJet (H θ x) (D θ x) j.1) : ℝ) : ℂ)) := by
  let G (i : ReducedRate × RateIndex) := densityJetCoefficient c i.1 i.2
  obtain ⟨rV, hrV, KV, hKV, aV, hV⟩ :=
    finiteAnalyticMode_substitution s covariantValue analyticAt_covariantValue
  obtain ⟨rW, hrW, KW, hKW, aW, hW⟩ :=
    finiteAnalyticMode_substitution s G (fun i => analyticAt_densityJetCoefficient c i.1 i.2)
  let A : ℝ≥0∞ := ‖(auxFourierNormalization : ℂ)‖ₑ
  let P := normalizedProductConstant s
  have hPfin : P < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  let T := max 1 (max A (P * (Fintype.card (ValueIndex ⊕ Unit) : ℝ≥0∞)))
  have hT : T < ∞ := max_lt ENNReal.one_lt_top (max_lt enorm_lt_top (ENNReal.mul_lt_top hPfin (by simp)))
  have hT0 : T ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left 1 _))
  let ε : ℝ≥0∞ := min 1 ((min (rV : ℝ≥0∞) (rW : ℝ≥0∞)) / T)
  have hε : 0 < ε := lt_min zero_lt_one
    (ENNReal.div_pos (ne_of_gt (lt_min (by exact_mod_cast hrV) (by exact_mod_cast hrW))) hT.ne)
  let L (i : ReducedRate × RateIndex) := ‖(G i 0 : ℂ)‖ₑ + P * KW
  let C : ℝ≥0∞ := ∑ i : ReducedRate, ∑ j : RateIndex, L (i,j)
  have hL (i : ReducedRate) (j : RateIndex) : L (i,j) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨enorm_lt_top, ENNReal.mul_lt_top hPfin hKW⟩
  have hC : C < ∞ := ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => hL i j
  let K := max KV C
  have hK : K < ∞ := max_lt hKV hC
  refine ⟨ε, K, hε, hK, ?_⟩
  intro Q F W b w H D φ hFm hWm hb hw hFb hW₁ hW₂ hFread hWread hφ
  have hb₁ : b ≤ 1 := hb.trans (min_le_left _ _)
  have hbf : b < ∞ := hb₁.trans_lt ENNReal.one_lt_top
  have hTb : T * b ≤ min (rV : ℝ≥0∞) (rW : ℝ≥0∞) := by
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hT0) (Or.inl hT.ne)]
    exact hb.trans (min_le_right _ _)
  have hE : A * b ≤ min (rV : ℝ≥0∞) (rW : ℝ≥0∞) :=
    (mul_le_mul_left ((le_max_left A _).trans (le_max_right 1 _)) b).trans hTb
  have hP : P * ((Fintype.card (ValueIndex ⊕ Unit) : ℝ≥0∞) * b) ≤
      min (rV : ℝ≥0∞) (rW : ℝ≥0∞) := by
    rw [← mul_assoc]
    exact (mul_le_mul_left ((le_max_right A _).trans (le_max_right 1 _)) b).trans hTb
  have hP' : P * ((Fintype.card ValueIndex : ℝ≥0∞) * b) ≤ (rW : ℝ≥0∞) := by
    apply le_trans _ (hP.trans (min_le_right _ _))
    gcongr
    exact Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  let V : ReducedComponent → ModeDensity := fun i => modeTaylorSeries (aV i) F
  have hVsub (i : ReducedComponent) := (hV i).1 F b hFm hFb hbf
    (hE.trans (min_le_left _ _)) (hP.trans (min_le_left _ _))
  have hVr (θ : ℝ) (x : Space3) (i : ReducedComponent) :
      evalMode Q (V i) θ x = ((i.elim (fun ij =>
        densityCauchyMetric (H θ x) ij.1 ij.2 - flat4 ij.1 ij.2) (fun _ => φ θ x) : ℝ) : ℂ) := by
    let z : ValueIndex ⊕ Unit → ℝ := Sum.elim (densityValueOffset (H θ x)) (fun _ => φ θ x)
    have hz (k : ValueIndex ⊕ Unit) : evalMode Q (F k) θ x = (z k : ℂ) := by
      rcases k with j | ⟨⟩
      · exact hFread θ x j
      · exact hφ θ x
    have hValue := (hVsub i).2.2 Q θ x z hz
    rw [covariantValue_zero, Complex.ofReal_zero, zero_add] at hValue
    simpa only [V, z, covariantValue, Sum.elim_inl, Sum.elim_inr,
      perturbValues_densityValueOffset, densityCauchyMetric] using hValue
  choose M hMm hMb hMr using fun (i : ReducedRate) (j : RateIndex) =>
    analyticCauchyCoefficient_rate (hW (i,j)) hKW (fun k => hFm (.inl k)) (hWm j)
      (fun k => hFb (.inl k)) hbf (hE.trans (min_le_right _ _)) hP' ((hW₁ j).trans_lt hw)
  have hM (i : ReducedRate) (j : RateIndex) (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) :
      modeSourceNorm s p (M i j) ≤ L (i,j) * w :=
    (hMb i j p hp).trans (mul_le_mul'
      (add_le_add_right (mul_le_mul_right (mul_le_of_le_one_right bot_le hb₁) P) _)
      (by rcases hp with rfl | rfl; exact hW₁ j; exact hW₂ j))
  let R : ReducedRate → ModeDensity := fun i => ∑ j, M i j
  have hRm (i : ReducedRate) (l : ℤ) : Measurable (R i l) := by
    have he : R i l = fun k => ∑ j, M i j l k := by
      funext k
      simp only [R, Finset.sum_apply]
    rw [he]
    exact Finset.measurable_sum _ fun j _ => hMm i j l
  have hRb (i : ReducedRate) (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) :
      modeSourceNorm s p (R i) ≤ K * w := by
    have hp' : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    refine (modeSourceNorm_sum_le Finset.univ s hp' _).trans ?_
    calc
      _ ≤ ∑ j, L (i,j) * w := Finset.sum_le_sum fun j _ => hM i j p hp
      _ ≤ C * w := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_left
        exact Finset.single_le_sum (f := fun i => ∑ j : RateIndex, L (i,j)) (fun _ _ => bot_le) (Finset.mem_univ i)
      _ ≤ K * w := mul_le_mul_left (le_max_right _ _) w
  have hRr (θ : ℝ) (x : Space3) (i : ReducedRate) :
      evalMode Q (R i) θ x = ((i.2.elim (fun ij => densityCauchyMetricJet c (H θ x) (D θ x) i.1 ij.1 ij.2)
        (fun _ => densityCauchyScalarJet (H θ x) (D θ x) i.1) : ℝ) : ℂ) := by
    rw [show R i = ∑ j, M i j from rfl,
      evalMode_sum (s := s) (M i) Q θ x (fun j l => (hMm i j l).aestronglyMeasurable)
        (fun j => (hM i j 1 (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top (hL i j) hw)),
      ← densityJetCoefficient_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hMr i j Q θ x (densityValueOffset (H θ x)) (hFread θ x), hWread, Complex.ofReal_mul]
  refine ⟨V, R, fun i => (hVsub i).1, hRm, ?_, ?_,
    fun i => (hVsub i).2.1.trans (mul_le_mul_left (le_max_left _ _) b),
    fun i => hRb i 1 (Or.inl rfl), fun i => hRb i 2 (Or.inr rfl), hVr, hRr⟩
  · intro i
    apply modeConjugateSymmetric_of_real_evalMode Q (hVsub i).1
      ((hVsub i).2.1.trans_lt (ENNReal.mul_lt_top hKV hbf))
    intro θ x
    rw [hVr]
    simp
  · intro i
    apply modeConjugateSymmetric_of_real_evalMode Q (hRm i)
      ((hRb i 1 (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top hK hw))
    intro θ x
    rw [hRr]
    simp

end QG.Scalar.Geometry.AuxiliaryPrice
