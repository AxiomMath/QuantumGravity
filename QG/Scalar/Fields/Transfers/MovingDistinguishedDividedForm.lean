import QG.Scalar.Fields.Transfers.MovingDistinguishedDivided
import QG.Scalar.Fields.Transfers.MovingDistinguishedMidpoint

/-! The divided hard–soft row before inserting the wait gates. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral
open private movingDistinguished_sum_bound from QG.Scalar.Fields.Transfers.MovingDistinguishedPair
open private movingDistinguished_rows_normSq from QG.Scalar.Fields.Transfers.MovingDistinguishedEnergy
open private movingDistinguished_reindex from QG.Scalar.Fields.Transfers.MovingDistinguishedForm

variable {H : Hilbert} {d e : ℕ}

/-- The full transfer row in a fixed spectator occupation includes the
factorials of the soft ladders and their prescribed endpoint weights. -/
def movingDistinguishedDividedTerm (S : Sectors H) (u v : H.E) (w₁ w₂ s₁ s₂ : Space3 → ℝ)
    (q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3)
    (K : ∀ n, MovingDistinguishedKernel d e n) (n : ℕ) : ℂ :=
  ∫ p, conj (movingDistinguishedDividedWave w₁ s₁ (S.wave (1+(d+n)) u) p) *
    movingDistinguishedTransfer (movingDistinguishedActiveMeasure e) q (K n)
      (movingDistinguishedDividedWave w₂ s₂ (S.wave (1+(e+n)) v)) p
    ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))

/-- The transfer form sums the terms over every original spectator occupancy. -/
def movingDistinguishedDividedForm (S : Sectors H) (u v : H.E) (w₁ w₂ s₁ s₂ : Space3 → ℝ)
    (q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3)
    (K : ∀ n, MovingDistinguishedKernel d e n) : ℂ :=
  ∑' n, movingDistinguishedDividedTerm S u v w₁ w₂ s₁ s₂ q K n

/-- A divided row is bounded by the two hard energy expectations and
the appropriate powers of the soft measurement caps. Both constants
are uniform in every untouched occupation and all spectator momenta. -/
theorem movingDistinguishedDivided_form_bound (S : Sectors H) {u v y z : H.E}
    {w₁ w₂ s₁ s₂ : Space3 → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hs₁ : Measurable s₁) (hs₂ : Measurable s₂)
    {M₁ M₂ N₁ N₂ C₁ C₂ : ℝ}
    (hM₁ : ∀ k, w₁ k ∈ Set.Icc 0 M₁) (hM₂ : ∀ k, w₂ k ∈ Set.Icc 0 M₂)
    (hN₁ : ∀ k, s₁ k ∈ Set.Icc 0 N₁) (hN₂ : ∀ k, s₂ k ∈ Set.Icc 0 N₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hU : ∀ m, ∀ᵐ p ∂dm m, S.wave m u p.1 p.2 ≠ 0 → (∑ i, s₁ (p.1 i)) ≤ C₁)
    (hV : ∀ m, ∀ᵐ p ∂dm m, S.wave m v p.1 p.2 ≠ 0 → (∑ i, s₂ (p.1 i)) ≤ C₂)
    (hy : Graph (Spectrum.operator ((sharpAdditiveObservable w₁ hw₁).spectral S)) u y)
    (hz : Graph (Spectrum.operator ((sharpAdditiveObservable w₂ hw₂).spectral S)) v z)
    {q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3} (hq : Measurable q)
    {K : ∀ n, MovingDistinguishedKernel d e n}
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hK : ∀ n, AEStronglyMeasurable (K n)
      (((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
        (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ n, ∀ᵐ p ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure e), ‖K n p‖ ≤ ‖D (p.1.1,p.2)‖) :
    Summable (fun n => ‖movingDistinguishedDividedTerm S u v w₁ w₂ s₁ s₂ q K n‖) ∧
    ‖movingDistinguishedDividedForm S u v w₁ w₂ s₁ s₂ q K‖ ≤
      Real.sqrt (∫ p, ‖D p‖^2
        ∂(movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)) *
      (Real.sqrt (C₁^d * (⟪u,y⟫_ℂ).re) * Real.sqrt (C₂^e * (⟪v,z⟫_ℂ).re)) := by
  let μ := movingDistinguishedActiveMeasure d
  let ν := movingDistinguishedActiveMeasure e
  let C := Real.sqrt (∫ p, ‖D p‖^2 ∂μ.prod ν)
  let a (n : ℕ) := ∫ p, ‖movingDistinguishedWave w₁ (S.wave (1+n) u) p‖^2
    ∂(dm 1).prod (dm n)
  let b (n : ℕ) := ∫ p, ‖movingDistinguishedWave w₂ (S.wave (1+n) v) p‖^2
    ∂(dm 1).prod (dm n)
  let U (n : ℕ) := movingDistinguishedDividedWave w₁ s₁ (S.wave (1+(d+n)) u)
  let V (n : ℕ) := movingDistinguishedDividedWave w₂ s₂ (S.wave (1+(e+n)) v)
  let t (n : ℕ) := ∫ p, conj (U n p) * movingDistinguishedTransfer ν q (K n) (V n) p
    ∂μ.prod (volume.prod (dm n))
  have ha₀ (n : ℕ) : 0 ≤ a n := integral_nonneg fun _ => sq_nonneg _
  have hb₀ (n : ℕ) : 0 ≤ b n := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨ha,ha'⟩ := movingDistinguished_reindex
    ((movingDistinguished_rows_normSq S hw₁ hM₁ hy).mul_left (C₁^d))
    (fun n => mul_nonneg (pow_nonneg hC₁ _) (ha₀ n)) d
  obtain ⟨hb,hb'⟩ := movingDistinguished_reindex
    ((movingDistinguished_rows_normSq S hw₂ hM₂ hz).mul_left (C₂^e))
    (fun n => mul_nonneg (pow_nonneg hC₂ _) (hb₀ n)) e
  have hTerm (n : ℕ) :
      ‖t n‖ ≤ C * (Real.sqrt (C₁^d * a (d+n)) * Real.sqrt (C₂^e * b (e+n))) := by
    obtain ⟨hUL,hUa⟩ := movingDistinguishedDivided_norm (d := d) hw₁ hs₁ hM₁ hN₁
      (S.valid (1+(d+n)) u) (hU (1+(d+n)))
    obtain ⟨hVL,hVb⟩ := movingDistinguishedDivided_norm (d := e) hw₂ hs₂ hM₂ hN₂
      (S.valid (1+(e+n)) v) (hV (1+(e+n)))
    rw [← (movingDistinguished_sector_norm hw₁ hM₁ (S.valid (1+(d+n)) u)).2] at hUa
    rw [← (movingDistinguished_sector_norm hw₂ hM₂ (S.valid (1+(e+n)) v)).2] at hVb
    exact (movingDistinguished_pair_bound μ ν (dm n) hq (hK n) hD hUL hVL (hMajor n)).2.trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hUa) (Real.sqrt_le_sqrt hVb)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  obtain ⟨hSum,hPrice⟩ := movingDistinguished_sum_bound (Real.sqrt_nonneg _)
    (fun n => mul_nonneg (pow_nonneg hC₁ _) (ha₀ (d+n)))
    (fun n => mul_nonneg (pow_nonneg hC₂ _) (hb₀ (e+n)))
    ha.hasSum hb.hasSum hTerm
  exact ⟨hSum, hPrice.trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt ha') (Real.sqrt_le_sqrt hb')
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))⟩

end QG.Scalar.Fields
