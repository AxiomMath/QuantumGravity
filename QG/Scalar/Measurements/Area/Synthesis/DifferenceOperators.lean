import QG.Scalar.Measurements.Area.Synthesis.DifferenceSynthesis

/-! Realization of a finite mixed-difference sum from exterior operators
on measurable mesh cells, with an explicit operator norm bound. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.Boson
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

variable {K : Hilbert} {α : Type} [DecidableEq α]

private theorem gaussian_sum_ae {ι : Type} (S : Sectors K) (b : WhiteBasis)
    (s : Finset ι) (v : ι → K.E) :
    ∀ᵐ y ∂Gaussian.law, S.gaussian b (∑ i ∈ s, v i) y = ∑ i ∈ s, S.gaussian b (v i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero]
    filter_upwards [Lp.coeFn_zero ℂ (2 : ℝ≥0∞) Gaussian.law] with y hy
    exact hy
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, map_add]
    filter_upwards [Lp.coeFn_add (S.gaussian b (v i)) (S.gaussian b (∑ j ∈ s, v j)), ih]
      with y hy hs
    rw [hy, Pi.add_apply, hs, Finset.sum_insert hi]

/-- The deterministic coefficient of a vertex in a normalized mixed
forward difference of order `J.card`. -/
def differenceCoefficient (δ : ℝ) (J V : Finset α) : ℂ :=
  ((δ : ℂ)^J.card)⁻¹ * (-1 : ℂ) ^ (J \ V).card

theorem normalizedDifference_eq_sum (δ : ℝ) (J : Finset α) (f : Finset α → ℂ) :
    normalizedDifference δ J f = ∑ V ∈ J.powerset, differenceCoefficient δ J V * f V := by
  simp only [normalizedDifference, mixedDifference, differenceCoefficient, Finset.mul_sum, mul_assoc]

theorem differenceCoefficient_norm {δ : ℝ} (hδ : 0 < δ) (J V : Finset α) :
    ‖differenceCoefficient δ J V‖ = δ⁻¹ ^ J.card := by
  simp only [differenceCoefficient, norm_mul, norm_inv, norm_pow, norm_neg, norm_one, one_pow,
    mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le, inv_pow]

/-- Apply the finite difference directly to bounded operators. -/
def mixedDifferenceOp (δ : ℝ) (J : Finset α) (OpAt : Finset α → Op K) : Op K :=
  ∑ V ∈ J.powerset, differenceCoefficient δ J V • OpAt V

theorem mixedDifferenceOp_mem_commutant (M : Algebra K) (δ : ℝ) (J : Finset α)
    (OpAt : Finset α → Op K) (hOp : ∀ V ⊆ J, OpAt V ∈ commutant M) :
    mixedDifferenceOp δ J OpAt ∈ commutant M := by
  intro D hD
  apply Commute.sum_left
  intro V hV
  exact (hOp V (Finset.mem_powerset.mp hV) D hD).smul_left _

theorem mixedDifferenceOp_norm_le {δ : ℝ} (hδ : 0 < δ) (J : Finset α)
    (OpAt : Finset α → Op K) (C : ℝ) (hC : ∀ V ⊆ J, ‖OpAt V‖ ≤ C) :
    ‖mixedDifferenceOp δ J OpAt‖ ≤ (2 / δ) ^ J.card * C := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ V ∈ J.powerset, δ⁻¹ ^ J.card * C := by
      apply Finset.sum_le_sum
      intro V hV
      rw [norm_smul, differenceCoefficient_norm hδ]
      exact mul_le_mul_of_nonneg_left (hC V (Finset.mem_powerset.mp hV)) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow,
        div_eq_mul_inv, inv_pow, mul_assoc]

theorem mixedDifferenceOp_gaussian_ae (S : Sectors K) (b : WhiteBasis) (δ : ℝ) (J : Finset α)
    (OpAt : Finset α → Op K) (v : K.E) (f : Finset α → (ℕ → ℝ) → ℂ)
    (h : ∀ V ⊆ J, ∀ᵐ y ∂Gaussian.law, S.gaussian b (OpAt V v) y = f V y) :
    ∀ᵐ y ∂Gaussian.law, S.gaussian b (mixedDifferenceOp δ J OpAt v) y =
      normalizedDifference δ J (fun V => f V y) := by
  classical
  have hSum : mixedDifferenceOp δ J OpAt v =
      ∑ V ∈ J.powerset, differenceCoefficient δ J V • OpAt V v := by
    simp only [mixedDifferenceOp, _root_.sum_apply, smul_apply]
  rw [hSum]
  have hEach (V : ↥J.powerset) : ∀ᵐ y ∂Gaussian.law,
      S.gaussian b (differenceCoefficient δ J V • OpAt V v) y =
        differenceCoefficient δ J V * f V y := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (differenceCoefficient δ J V) (S.gaussian b (OpAt V v)),
      h V (Finset.mem_powerset.mp V.property)] with y hy hz
    rw [hy, Pi.smul_apply, smul_eq_mul, hz]
  filter_upwards [gaussian_sum_ae S b J.powerset
    (fun V => differenceCoefficient δ J V • OpAt V v), ae_all_iff.mpr hEach]
    with y hy hV
  rw [hy, normalizedDifference_eq_sum]
  exact Finset.sum_congr rfl (fun V hP => hV ⟨V, hP⟩)

/-- For each fixed cell and choice the left multiplication is outside
the difference. The cell Weyl labels can consequently be deterministic. -/
def meshDifferenceOp {κ η : Type} [Fintype κ] [Fintype η]
    (δ : ℝ) (J : η → Finset α) (Left : κ → η → Op K)
    (Vertex : κ → η → Finset α → Op K) : Op K :=
  ∑ i, ∑ j, Left i j * mixedDifferenceOp δ (J j) (Vertex i j)

theorem meshDifferenceOp_mem_commutant {κ η : Type} [Fintype κ] [Fintype η]
    (M : Algebra K) (δ : ℝ) (J : η → Finset α) (Left : κ → η → Op K)
    (Vertex : κ → η → Finset α → Op K)
    (hLeft : ∀ i j, Left i j ∈ commutant M)
    (hVertex : ∀ i j V, V ⊆ J j → Vertex i j V ∈ commutant M) :
    meshDifferenceOp δ J Left Vertex ∈ commutant M := by
  intro D hD
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  intro j _
  exact (hLeft i j D hD).mul_left
    (mixedDifferenceOp_mem_commutant M δ (J j) (Vertex i j) (hVertex i j) D hD)

theorem meshDifferenceOp_norm_le {κ η : Type} [Fintype κ] [Fintype η]
    {δ : ℝ} (hδ : 0 < δ) (J : η → Finset α) (Left : κ → η → Op K)
    (Vertex : κ → η → Finset α → Op K) (C : κ → η → ℝ)
    (hC : ∀ i j V, V ⊆ J j → ‖Vertex i j V‖ ≤ C i j) :
    ‖meshDifferenceOp δ J Left Vertex‖ ≤
      ∑ i, ∑ j, ‖Left i j‖ * ((2 / δ) ^ (J j).card * C i j) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (mixedDifferenceOp_norm_le hδ (J j) (Vertex i j) (C i j) (hC i j)) (norm_nonneg _))

/-- The exact Gaussian column on the original space. On a disjoint
family of cells the outer sum selects the common basepoint of its cell. -/
theorem meshDifferenceOp_gaussian_ae {κ η : Type} [Fintype κ] [Fintype η]
    (S : Sectors K) (b : WhiteBasis) (δ : ℝ) (J : η → Finset α) (Left : κ → η → Op K)
    (Vertex : κ → η → Finset α → Op K) (D : κ → Set (ℕ → ℝ)) (v : K.E)
    (m : κ → η → (ℕ → ℝ) → ℂ) (F : κ → η → Finset α → (ℕ → ℝ) → ℂ)
    (hLeft : ∀ i j q, ∀ᵐ y ∂Gaussian.law, S.gaussian b (Left i j q) y =
      m i j y * S.gaussian b q y)
    (hVertex : ∀ i j V, V ⊆ J j → ∀ᵐ y ∂Gaussian.law,
      S.gaussian b (Vertex i j V v) y = (D i).indicator (F i j V) y) :
    ∀ᵐ y ∂Gaussian.law, S.gaussian b (meshDifferenceOp δ J Left Vertex v) y =
      ∑ i, (D i).indicator (fun z => ∑ j, m i j z *
        normalizedDifference δ (J j) (fun V => F i j V z)) y := by
  classical
  let T (i : κ) (j : η) : Op K := Left i j * mixedDifferenceOp δ (J j) (Vertex i j)
  have hAct (i : κ) (j : η) : ∀ᵐ y ∂Gaussian.law, S.gaussian b (T i j v) y =
      (D i).indicator (fun z => m i j z * normalizedDifference δ (J j) (fun V => F i j V z)) y := by
    filter_upwards [hLeft i j (mixedDifferenceOp δ (J j) (Vertex i j) v),
      mixedDifferenceOp_gaussian_ae S b δ (J j) (Vertex i j) v
        (fun V => (D i).indicator (F i j V)) (hVertex i j)] with y hy hV
    change S.gaussian b (Left i j (mixedDifferenceOp δ (J j) (Vertex i j) v)) y = _
    rw [hy, hV]
    by_cases hE : y ∈ D i
    · simp only [Set.indicator_of_mem hE]
    · simp only [Set.indicator_of_notMem hE, normalizedDifference_eq_sum, mul_zero,
        Finset.sum_const_zero]
  have hCell (i : κ) : ∀ᵐ y ∂Gaussian.law,
      S.gaussian b (∑ j, T i j v) y =
        (D i).indicator (fun z => ∑ j, m i j z *
          normalizedDifference δ (J j) (fun V => F i j V z)) y := by
    filter_upwards [gaussian_sum_ae S b Finset.univ (fun j => T i j v),
      ae_all_iff.mpr (hAct i)] with y hy hj
    rw [hy]
    by_cases hE : y ∈ D i
    · simp only [Set.indicator_of_mem hE]
      exact Finset.sum_congr rfl (fun j _ => by simpa only [Set.indicator_of_mem hE] using hj j)
    · simp only [Set.indicator_of_notMem hE]
      exact Finset.sum_eq_zero (fun j _ => by simpa only [Set.indicator_of_notMem hE] using hj j)
  simp only [meshDifferenceOp, _root_.sum_apply]
  filter_upwards [gaussian_sum_ae S b Finset.univ (fun i => ∑ j, T i j v),
    ae_all_iff.mpr hCell] with y hy hi
  change S.gaussian b (∑ i, ∑ j, T i j v) y = _
  rw [hy]
  exact Finset.sum_congr rfl (fun i _ => hi i)

end QG.Scalar.Measurements.Area.Synthesis
