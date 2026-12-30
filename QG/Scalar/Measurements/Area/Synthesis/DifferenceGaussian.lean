import QG.Scalar.Measurements.Area.Synthesis.DifferenceOperators

/-! From the finite cell construction to the Hilbert norm needed by the
projected white monomial consumer. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.Boson QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

variable {K : Hilbert}

/-- Cauchy–Schwarz supplies the discarded square integral from the
fourth moment and the measure of the exceptional event. -/
theorem gaussian_squareIntegral_on_event_le (f : (ℕ → ℝ) → ℂ)
    (hf : MemLp f 4 Gaussian.law) (D : Set (ℕ → ℝ)) (hD : MeasurableSet D) :
    (∫ y in D, ‖f y‖^2 ∂Gaussian.law) ≤
      Real.sqrt (∫ y, ‖f y‖^4 ∂Gaussian.law) * Real.sqrt (Gaussian.law.real D) := by
  let ind := D.indicator (fun _ : ℕ → ℝ => (1 : ℝ))
  have hInd : MemLp ind 2 Gaussian.law :=
    memLp_indicator_const _ hD.nullMeasurableSet _ (Or.inr (measure_ne_top Gaussian.law D))
  have hFour : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [← show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
      ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  have hSq : MemLp (fun y => ‖f y‖^2) 2 Gaussian.law := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hFour]
      using hf.norm_rpow_div (2 : ℝ≥0∞)
  have hn (y : ℕ → ℝ) : 0 ≤ ind y := by
    by_cases h : y ∈ D <;> simp [ind, h]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun y => sq_nonneg ‖f y‖) (ae_of_all _ hn)
    (by simpa only [ENNReal.ofReal_ofNat] using hSq)
    (by simpa only [ENNReal.ofReal_ofNat] using hInd)
  have hProduct : (fun y => ‖f y‖^2 * ind y) = D.indicator (fun y => ‖f y‖^2) := by
    funext y
    by_cases h : y ∈ D <;> simp [ind, h]
  have hPow : (fun y => (‖f y‖^2) ^ (2 : ℝ)) = fun y => ‖f y‖^4 := by
    funext y
    rw [Real.rpow_two, ← pow_mul]
  have hIndPow : (fun y => ind y ^ (2 : ℝ)) = ind := by
    funext y
    by_cases h : y ∈ D <;> simp [ind, h]
  have hInt : (∫ y, ind y ∂Gaussian.law) = Gaussian.law.real D := by
    dsimp only [ind]
    rw [integral_indicator hD, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  rw [hProduct, integral_indicator hD, hPow, hIndPow, hInt] at h
  simpa only [Real.sqrt_eq_rpow] using h

/-- A uniform pointwise error on the good event and an integrated
square error on its complement give the required physical Hilbert
error on the original Segal carrier. -/
theorem gaussian_column_error_of_good_event (S : Sectors K) (b : WhiteBasis) (v : K.E)
    (target actual : (ℕ → ℝ) → ℂ) (hTarget : MemLp target 2 Gaussian.law)
    (hAct : ∀ᵐ y ∂Gaussian.law, S.gaussian b v y = actual y)
    (G : Set (ℕ → ℝ)) (hG : MeasurableSet G) {eGood eBad : ℝ}
    (heGood : 0 ≤ eGood) (heBad : 0 ≤ eBad)
    (hGood : ∀ᵐ y ∂Gaussian.law, y ∈ G → ‖target y - actual y‖ ≤ eGood)
    (hBad : (∫ y in Gᶜ, ‖target y - actual y‖^2 ∂Gaussian.law) ≤ eBad^2) :
    ‖(S.gaussian b).symm (sqRep Gaussian.law target) - v‖ ≤ eGood + eBad := by
  let g (y : ℕ → ℝ) := target y - actual y
  have hActual : MemLp actual 2 Gaussian.law := (memLp_congr_ae hAct).mp (Lp.memLp (S.gaussian b v))
  have hg : MemLp g 2 Gaussian.law := hTarget.sub hActual
  have he : sqRep Gaussian.law target - S.gaussian b v = sqRep Gaussian.law g := by
    apply Lp.ext
    filter_upwards [sqCoe hTarget, sqCoe hg, hAct,
      Lp.coeFn_sub (sqRep Gaussian.law target) (S.gaussian b v)] with y hy hg hv hs
    rw [hs, Pi.sub_apply, hy, hv, hg]
  rw [← (S.gaussian b).norm_map, map_sub, (S.gaussian b).apply_symm_apply, he]
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg heGood heBad)).mp
  rw [sqNorm hg, ← integral_add_compl hG (sqInt hg)]
  have hGoodInt : (∫ y in G, ‖g y‖^2 ∂Gaussian.law) ≤ eGood^2 := by
    have hAe : ∀ᵐ y ∂Gaussian.law.restrict G, ‖g y‖^2 ≤ eGood^2 := by
      rw [ae_restrict_iff' hG]
      filter_upwards [hGood] with y hy hyG
      exact pow_le_pow_left₀ (norm_nonneg _) (hy hyG) _
    calc
      _ ≤ ∫ _ in G, eGood^2 ∂Gaussian.law :=
        integral_mono_ae (sqInt hg).integrableOn (integrable_const _) hAe
      _ = Gaussian.law.real G * eGood^2 := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (by
        simpa only [probReal_univ] using measureReal_mono (μ := Gaussian.law) (Set.subset_univ G) (measure_ne_top _ _))
  have hTotal := add_le_add hGoodInt hBad
  exact hTotal.trans (by nlinarith only [mul_nonneg heGood heBad])

/-- On a disjoint mesh the column at a point in a selected cell is
exactly the corresponding finite-choice sum. -/
theorem mesh_indicator_sum_eq {κ : Type} [Fintype κ] {Ω : Type}
    (D : κ → Set Ω) (hD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (f : κ → Ω → ℂ) {y : Ω} {i : κ} (hy : y ∈ D i) :
    (∑ j, (D j).indicator (f j) y) = f i y := by
  classical
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hy _
  · intro j _ hj
    exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hD hj) h hy) _
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Apply a uniform cell estimate on the covered part of the good event.
Membership in a unique cell follows from pairwise disjointness. -/
theorem mesh_error_on_good_event {κ : Type} [Fintype κ]
    (D : κ → Set (ℕ → ℝ)) (hD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (target : (ℕ → ℝ) → ℂ) (f : κ → (ℕ → ℝ) → ℂ) (G : Set (ℕ → ℝ)) (E : ℝ)
    (hCover : ∀ᵐ y ∂Gaussian.law, y ∈ G → ∃ i, y ∈ D i)
    (hCell : ∀ i, ∀ᵐ y ∂Gaussian.law, y ∈ G → y ∈ D i → ‖target y - f i y‖ ≤ E) :
    ∀ᵐ y ∂Gaussian.law, y ∈ G → ‖target y - ∑ i, (D i).indicator (f i) y‖ ≤ E := by
  filter_upwards [hCover, ae_all_iff.mpr hCell] with y hy hFit hyG
  obtain ⟨i, hi⟩ := hy hyG
  rw [mesh_indicator_sum_eq D hD f hi]
  exact hFit i hyG hi

/-- Assemble a bounded commutant operator with a target Gaussian column.
The cell estimates and the discarded square integral are the analytic
suppliers. The norm bound is the sum of the finite difference budgets. -/
theorem mesh_white_column_approximation {κ η α : Type} [Fintype κ] [Fintype η]
    [DecidableEq α] (M : Algebra K) (S : Sectors K) (b : WhiteBasis)
    {δ : ℝ} (hδ : 0 < δ) (J : η → Finset α) (Left : κ → η → Op K)
    (Vertex : κ → η → Finset α → Op K) (D : κ → Set (ℕ → ℝ))
    (F : κ → η → Finset α → (ℕ → ℝ) → ℂ) (m : κ → η → (ℕ → ℝ) → ℂ) (C : κ → η → ℝ)
    (hLeft : ∀ i j, Left i j ∈ commutant M)
    (hVertex : ∀ i j V, V ⊆ J j → Vertex i j V ∈ commutant M)
    (hC : ∀ i j V, V ⊆ J j → ‖Vertex i j V‖ ≤ C i j)
    (hLeftRead : ∀ i j q, ∀ᵐ y ∂Gaussian.law, S.gaussian b (Left i j q) y =
      m i j y * S.gaussian b q y)
    (hVertexRead : ∀ i j V, V ⊆ J j → ∀ᵐ y ∂Gaussian.law,
      S.gaussian b (Vertex i j V S.vac) y = (D i).indicator (F i j V) y)
    (target : (ℕ → ℝ) → ℂ) (hTarget : MemLp target 2 Gaussian.law)
    (G : Set (ℕ → ℝ)) (hG : MeasurableSet G) {eGood eBad : ℝ}
    (heGood : 0 ≤ eGood) (heBad : 0 ≤ eBad) :
    let actual (y : ℕ → ℝ) := ∑ i, (D i).indicator (fun z => ∑ j, m i j z *
      normalizedDifference δ (J j) (fun V => F i j V z)) y
    (∀ᵐ y ∂Gaussian.law, y ∈ G → ‖target y - actual y‖ ≤ eGood) →
    (∫ y in Gᶜ, ‖target y - actual y‖^2 ∂Gaussian.law) ≤ eBad^2 →
    ∃ A : Op K, A ∈ commutant M ∧
      ‖(S.gaussian b).symm (sqRep Gaussian.law target) - A S.vac‖ ≤ eGood + eBad ∧
      ‖A‖ ≤ ∑ i, ∑ j, ‖Left i j‖ * ((2 / δ) ^ (J j).card * C i j) := by
  intro actual hGood hBad
  let A := meshDifferenceOp δ J Left Vertex
  refine ⟨A, meshDifferenceOp_mem_commutant M δ J Left Vertex hLeft hVertex,
    ?_, meshDifferenceOp_norm_le hδ J Left Vertex C hC⟩
  exact gaussian_column_error_of_good_event S b (A S.vac) target actual hTarget
    (meshDifferenceOp_gaussian_ae S b δ J Left Vertex D S.vac m F hLeftRead hVertexRead)
    G hG heGood heBad hGood hBad

end QG.Scalar.Measurements.Area.Synthesis
