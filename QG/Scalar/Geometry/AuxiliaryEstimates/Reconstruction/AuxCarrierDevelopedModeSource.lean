import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierDevelopedADMCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierDevelopedFinitePrice

/-! Weighted Fourier synthesis for the developed ADM values and actual rates. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

/-- A fixed Fourier order uses one smallness threshold, independent of the
phase, date and profile. The transformation takes the actual reduced
first-jet densities to the ADM source densities with a linear price. -/
theorem exists_developedModeSource (c : Constants) (s : ℕ) :
    ∃ ε K : ℝ≥0∞, 0 < ε ∧ K < ∞ ∧
      ∀ (Q : ℝ) (F : ReducedComponent → ModeDensity) (D : ReducedRate → ModeDensity)
        (b w : ℝ≥0∞) (z : ℝ → Space3 → ReducedComponent → ℝ)
        (r : ℝ → Space3 → Index → ReducedComponent → ℝ),
        (∀ i l, Measurable (F i l)) → (∀ j l, Measurable (D j l)) →
        b ≤ ε → w < ∞ →
        (∀ i, modeSourceNorm s 1 (F i) ≤ b) →
        (∀ j, modeSourceNorm s 1 (D j) ≤ w) →
        (∀ j, modeSourceNorm s 2 (D j) ≤ w) →
        (∀ θ x i, evalMode Q (F i) θ x = (z θ x i : ℂ)) →
        (∀ θ x k j, evalMode Q (D (k,j)) θ x = (r θ x k j : ℂ)) →
        ∃ H : ValueIndex → ModeDensity, ∃ W : RateIndex → ModeDensity,
          (∀ i l, Measurable (H i l)) ∧ (∀ i l, Measurable (W i l)) ∧
          (∀ i, ModeConjugateSymmetric (H i)) ∧ (∀ i, ModeConjugateSymmetric (W i)) ∧
          (∀ i, modeSourceNorm s 1 (H i) ≤ K * b) ∧
          (∀ i, modeSourceNorm s 1 (W i) ≤ K * w) ∧
          (∀ i, modeSourceNorm s 2 (W i) ≤ K * w) ∧
          (∀ θ x i, evalMode Q (H i) θ x =
            (densityValueOffset (developedDensityValues (z θ x)) i : ℂ)) ∧
          (∀ θ x i, evalMode Q (W i) θ x =
            ((developedDensityRates c (z θ x) (r θ x)).entry i : ℂ)) := by
  let V (i : ValueIndex) (z : ReducedComponent → ℝ) :=
    densityValueOffset (developedDensityValues z) i
  let G (i : RateIndex × ReducedRate) := developedRateCoefficient c i.1 i.2
  obtain ⟨rV, hrV, KV, hKV, aV, hV⟩ :=
    finiteAnalyticMode_substitution s V analyticAt_developedDensityValueOffset
  obtain ⟨rW, hrW, KW, hKW, aW, hW⟩ :=
    finiteAnalyticMode_substitution s G (fun i => analyticAt_developedRateCoefficient c i.1 i.2)
  let A : ℝ≥0∞ := ‖(auxFourierNormalization : ℂ)‖ₑ
  let P : ℝ≥0∞ := normalizedProductConstant s
  have hPfin : P < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  let n : ℝ≥0∞ := ↑(Fintype.card ReducedComponent)
  let T := max 1 (max A (P * n))
  have hT : T < (∞ : ℝ≥0∞) := by
    unfold T A P n normalizedProductConstant
    exact max_lt ENNReal.one_lt_top (max_lt enorm_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top) (by norm_cast)))
  have hT0 : T ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left 1 _))
  let ε : ℝ≥0∞ := min 1 ((min (rV : ℝ≥0∞) (rW : ℝ≥0∞)) / T)
  have hε : 0 < ε := lt_min zero_lt_one
    (ENNReal.div_pos (ne_of_gt (lt_min (by exact_mod_cast hrV) (by exact_mod_cast hrW))) hT.ne)
  let L (i : RateIndex × ReducedRate) := ‖(G i 0 : ℂ)‖ₑ + P * KW
  let C : ℝ≥0∞ := ∑ i : RateIndex, ∑ j : ReducedRate, L (i,j)
  have hC : C < (∞ : ℝ≥0∞) :=
    ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => ENNReal.add_lt_top.mpr
      ⟨enorm_lt_top, ENNReal.mul_lt_top hPfin hKW⟩
  let K := max KV C
  have hK : K < (∞ : ℝ≥0∞) := max_lt hKV hC
  refine ⟨ε, K, hε, hK, ?_⟩
  intro Q F D b w z r hFm hDm hb hw hFb hD₁ hD₂ hFread hDread
  have hb₁ : b ≤ 1 := hb.trans (min_le_left _ _)
  have hbf : b < (∞ : ℝ≥0∞) := hb₁.trans_lt ENNReal.one_lt_top
  have hTb : T * b ≤ min (rV : ℝ≥0∞) (rW : ℝ≥0∞) := by
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hT0) (Or.inl hT.ne)]
    exact hb.trans (min_le_right _ _)
  have hE : A * b ≤ min (rV : ℝ≥0∞) (rW : ℝ≥0∞) :=
    (mul_le_mul_left ((le_max_left A _).trans (le_max_right 1 _)) b).trans hTb
  have hP : P * (n * b) ≤ min (rV : ℝ≥0∞) (rW : ℝ≥0∞) := by
    rw [← mul_assoc]
    exact (mul_le_mul_left ((le_max_right A (P*n)).trans (le_max_right 1 _)) b).trans hTb
  let H : ValueIndex → ModeDensity := fun i => modeTaylorSeries (aV i) F
  have hH (i : ValueIndex) := (hV i).1 F b hFm hFb hbf
    (hE.trans (min_le_left _ _)) (hP.trans (min_le_left _ _))
  have hHr (θ : ℝ) (x : Space3) (i : ValueIndex) :
      evalMode Q (H i) θ x = (V i (z θ x) : ℂ) := by
    have hh := (hH i).2.2 Q θ x (z θ x) (hFread θ x)
    simpa only [V, developedDensityValueOffset_zero, Complex.ofReal_zero, zero_add] using hh
  choose M hMm hMb hMr using fun (i : RateIndex) (j : ReducedRate) =>
    analyticCauchyCoefficient_rate (hW (i,j)) hKW hFm (hDm j) hFb hbf
      (hE.trans (min_le_right _ _)) (hP.trans (min_le_right _ _)) ((hD₁ j).trans_lt hw)
  have hM (i : RateIndex) (j : ReducedRate) (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) :
      modeSourceNorm s p (M i j) ≤ L (i,j) * w :=
    (hMb i j p hp).trans (mul_le_mul'
      (add_le_add_right (mul_le_mul_right (mul_le_of_le_one_right bot_le hb₁) P) _)
      (by rcases hp with rfl | rfl; exact hD₁ j; exact hD₂ j))
  let W : RateIndex → ModeDensity := fun i => ∑ j, M i j
  have hWm (i : RateIndex) (l : ℤ) : Measurable (W i l) := by
    have he : W i l = fun k => ∑ j, M i j l k := by
      funext k
      simp only [W, Finset.sum_apply]
    rw [he]
    exact Finset.measurable_sum _ fun j _ => hMm i j l
  have hWb (i : RateIndex) (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) :
      modeSourceNorm s p (W i) ≤ K * w := by
    have hp' : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    refine (modeSourceNorm_sum_le Finset.univ s hp' _).trans ?_
    calc
      _ ≤ ∑ j, L (i,j) * w := Finset.sum_le_sum fun j _ => hM i j p hp
      _ ≤ C * w := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_left
        unfold C
        exact Finset.single_le_sum (f := fun i => ∑ j : ReducedRate, L (i,j)) (fun _ _ => bot_le) (Finset.mem_univ i)
      _ ≤ K * w := mul_le_mul_left (le_max_right _ _) w
  have hWr (θ : ℝ) (x : Space3) (i : RateIndex) :
      evalMode Q (W i) θ x = ((developedDensityRates c (z θ x) (r θ x)).entry i : ℂ) := by
    rw [show W i = ∑ j, M i j from rfl,
      evalMode_sum (s := s) (M i) Q θ x (fun j l => (hMm i j l).aestronglyMeasurable)
        (fun j => (hM i j 1 (Or.inl rfl)).trans_lt
          (ENNReal.mul_lt_top ((Finset.single_le_sum
            (f := fun j => L (i,j)) (fun _ _ => bot_le) (Finset.mem_univ j)).trans_lt
              ((Finset.single_le_sum (f := fun i => ∑ j : ReducedRate, L (i,j))
                (fun _ _ => bot_le) (Finset.mem_univ i)).trans_lt hC)) hw)),
      developedDensityRates_entry_expand, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hMr i j Q θ x (z θ x) (hFread θ x), show j = (j.1,j.2) from by cases j; rfl,
      hDread, Complex.ofReal_mul]
  refine ⟨H, W, fun i => (hH i).1, hWm, ?_, ?_, ?_,
    fun i => hWb i 1 (Or.inl rfl), fun i => hWb i 2 (Or.inr rfl), hHr, hWr⟩
  · intro i
    apply modeConjugateSymmetric_of_real_evalMode Q (hH i).1
      ((hH i).2.1.trans_lt (ENNReal.mul_lt_top hKV hbf))
    intro θ x
    change star (evalMode Q (H i) θ x) = evalMode Q (H i) θ x
    rw [hHr]
    simp
  · intro i
    apply modeConjugateSymmetric_of_real_evalMode Q (hWm i)
      ((hWb i 1 (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top hK hw))
    intro θ x
    rw [hWr]
    simp
  · exact fun i => (hH i).2.1.trans (mul_le_mul_left (le_max_left _ _) b)

/-- The reduced densities are those of the same uncut evolution, with the
original weighted L¹ entrance and the weighted cylindrical increment.
At s = 20 the cylindrical premises use ordinary order 44. -/
theorem exists_carrierUncut_developedModeSource (c : Constants) (s : ℕ) :
    ∃ ε K : ℝ≥0∞, 0 < ε ∧ K < ∞ ∧
      ∀ {P : ReducedTaylorData c} {M : ReducedMassTaylor} {Q ρ : ℝ}
        {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
        (U : CarrierUncutEvolution c P M Q ρ a v₀) (t : ℝ) (_ht : t+1 ∈ Icc (-ρ) ρ)
        (A I E : ℝ≥0∞),
        (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
        (∀ j, modeSourceNorm s 1 (sourceDensity 2 (a j)) ≤ A) →
        (∀ j, eLpNorm (cylinderWeightedMode (s+2)
          (fun l ξ => U.state (t+1) (.inl j) (l,ξ))) 2 phaseFrequencyMeasure ≤ I) →
        (∀ k, eLpNorm (cylinderWeightedMode (s+2)
          (fun l ξ => U.state (t+1) (.inr k) (l,ξ))) 2 phaseFrequencyMeasure ≤ E) →
        A + K * I ≤ ε → E < ∞ →
        ∃ H : ValueIndex → ModeDensity, ∃ W : RateIndex → ModeDensity,
          (∀ i l, Measurable (H i l)) ∧ (∀ i l, Measurable (W i l)) ∧
          (∀ i, ModeConjugateSymmetric (H i)) ∧ (∀ i, ModeConjugateSymmetric (W i)) ∧
          (∀ i, modeSourceNorm s 1 (H i) ≤ K * (A + K * I)) ∧
          (∀ i, modeSourceNorm s 1 (W i) ≤ K * E) ∧
          (∀ i, modeSourceNorm s 2 (W i) ≤ K * E) ∧
          (∀ θ x i, evalMode Q (H i) θ x =
            (densityValueOffset (developedDensityValues (fun j =>
              U.configurationField θ j (t+1,x))) i : ℂ)) ∧
          (∀ θ x i, evalMode Q (W i) θ x =
            ((developedDensityRates c (fun j => U.configurationField θ j (t+1,x))
              (fun k j => (evalMode Q (fun l ξ => U.state (t+1) (.inr (k,j)) (l,ξ)) θ x).re)).entry i : ℂ)) := by
  obtain ⟨ε, L, hε, hL, hS⟩ := exists_developedModeSource c s
  obtain ⟨J, hJ, hLoss⟩ := exists_developedSource_cylinderL2_constant
  let K := max (L*J) (max L J)
  have hK : K < (∞ : ℝ≥0∞) := max_lt (ENNReal.mul_lt_top hL hJ) (max_lt hL hJ)
  have hLK : L ≤ K := (le_max_left L J).trans (le_max_right _ _)
  have hJK : J ≤ K := (le_max_right L J).trans (le_max_right _ _)
  refine ⟨ε,K,hε,hK,?_⟩
  intro P M Q ρ a v₀ U t ht A I E ha hA hI hE hSmall hEf
  let F (j : ReducedComponent) := sourceDensity 2 (a j + U.increment (t+1) j)
  let D (k : ReducedRate) : ModeDensity := fun l ξ => U.state (t+1) (.inr k) (l,ξ)
  have hState (b : ReducedState) (l : ℤ) : Measurable (fun ξ => U.state (t+1) b (l,ξ)) :=
    (Lp.stronglyMeasurable (U.state (t+1) b)).measurable.comp (measurable_const.prodMk measurable_id)
  have hFn (j : ReducedComponent) : modeSourceNorm s 1 (F j) ≤ A + J * I := by
    have he (l : ℤ) : F j l =ᵐ[volume]
        (sourceDensity 2 (a j) + fun l ξ => U.state (t+1) (.inl j) (l,ξ)) l := by
      refine (sourceDensity_add 2 _ _ l).trans ?_
      filter_upwards [U.increment_density (t+1) ht j l] with ξ hξ
      simp only [Pi.add_apply, hξ]
    rw [modeSourceNorm_congr_ae he]
    exact (modeSourceNorm_add_le s le_rfl _ _).trans (add_le_add (hA j)
      (((le_max_left _ _).trans (hLoss s (hState (.inl j)))).trans
        (mul_le_mul_right (hI j) J)))
  have hDn (k : ReducedRate) : max (modeSourceNorm s 1 (D k)) (modeSourceNorm s 2 (D k)) ≤ J * E :=
    (hLoss s (hState (.inr k))).trans (mul_le_mul_right (hE k) J)
  have hFr (θ : ℝ) (x : Space3) (j : ReducedComponent) :
      evalMode Q (F j) θ x = (U.configurationField θ j (t+1,x) : ℂ) := by
    change evalMode Q (F j) θ x = ((evalMode Q (F j) θ x).re : ℂ)
    rw [U.configuration_readout ht j θ x]
    rw [evalMode_eq_ofReal_re (ha j) θ x,
      evalMode_eq_ofReal_re ((cylinderRealityReflection_eq_iff _).mp (U.real (t+1) ht (.inl j))) θ x]
    simp
  have hDr (θ : ℝ) (x : Space3) (k : Index) (j : ReducedComponent) :
      evalMode Q (D (k,j)) θ x = ((evalMode Q (D (k,j)) θ x).re : ℂ) :=
    evalMode_eq_ofReal_re ((cylinderRealityReflection_eq_iff _).mp (U.real (t+1) ht (.inr (k,j)))) θ x
  have hSm : A + J * I ≤ A + K * I := add_le_add_right (mul_le_mul_left hJK _) _
  obtain ⟨H,W,hHm,hWm,hHr,hWr,hHb,hW₁,hW₂,hHv,hWv⟩ :=
    hS Q F D _ _ _ _ (fun j => sourceDensity_measurable 2 _) (fun k => hState (.inr k))
      (hSm.trans hSmall) (ENNReal.mul_lt_top hJ hEf) hFn
      (fun k => (le_max_left _ _).trans (hDn k)) (fun k => (le_max_right _ _).trans (hDn k))
      hFr hDr
  refine ⟨H,W,hHm,hWm,hHr,hWr,fun i => (hHb i).trans (mul_le_mul' hLK hSm),
    ?_, ?_, hHv, hWv⟩
  · intro i
    exact (hW₁ i).trans (by rw [← mul_assoc]; exact mul_le_mul_left (le_max_left _ _) E)
  · intro i
    exact (hW₂ i).trans (by rw [← mul_assoc]; exact mul_le_mul_left (le_max_left _ _) E)

end QG.Scalar.Geometry.AuxiliaryPrice
