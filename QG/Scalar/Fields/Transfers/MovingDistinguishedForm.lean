import QG.Scalar.Fields.Transfers.MovingDistinguishedPair
import QG.Scalar.Fields.Transfers.MovingDistinguishedCoordinates

/-! Two-ended distinguished-mode forms summed on the original carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral
open private movingDistinguished_sum_bound from QG.Scalar.Fields.Transfers.MovingDistinguishedPair
open private movingDistinguished_rows_normSq from QG.Scalar.Fields.Transfers.MovingDistinguishedEnergy

variable {H : Hilbert} {d e : ℕ}

/-- The matrix kernel acts between the actual hard-spin columns and
the outgoing and incoming active soft modes. Hard momentum and the
other spectators are kept as separate Cartesian variables. -/
abbrev MovingDistinguishedKernel (d e n : ℕ) :=
  (MovingDistinguishedActive d × (Space3 × Modes n)) × MovingDistinguishedActive e → ℂ

/-- The exact two-ended form with one distinguished transfer and all
original spectator occupations. -/
def movingDistinguishedForm (S : Sectors H) (u v : H.E) (w₁ w₂ : Space3 → ℝ)
    (q : MovingDistinguishedActive d × MovingDistinguishedActive e → Space3)
    (K : ∀ n, MovingDistinguishedKernel d e n) : ℂ :=
  ∑' n : ℕ, ∫ p, conj (movingDistinguishedCoordinates w₁ (S.wave (1+(d+n)) u) p) *
    movingDistinguishedTransfer (movingDistinguishedActiveMeasure e) q (K n)
      (movingDistinguishedCoordinates w₂ (S.wave (1+(e+n)) v)) p
    ∂(movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))

private theorem movingDistinguished_reindex {f : ℕ → ℝ} {a : ℝ}
    (h : HasSum f a) (h₀ : ∀ n, 0 ≤ f n) (k : ℕ) :
    Summable (fun n => f (k+n)) ∧ (∑' n, f (k+n)) ≤ a := by
  have hi : Function.Injective (k+· : ℕ → ℕ) := fun _ _ => Nat.add_left_cancel
  have hs := h.summable.comp_injective hi
  exact ⟨hs, h.tsum_eq ▸ hs.tsum_le_tsum_of_inj _ hi (fun n _ => h₀ n) (fun _ => le_rfl) h.summable⟩

set_option maxHeartbeats 900000 in
/-- If the divided soft kernel has a common square-integrable majorant,
the two-ended form is controlled by the square roots of the two measured
energies. The statement includes a different frequency weight at each
physical endpoint and the full spectator sum. -/
theorem movingDistinguished_form_bound (S : Sectors H) {u v y z : H.E}
    {w₁ w₂ : Space3 → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {M₁ M₂ : ℝ} (hM₁ : ∀ k, w₁ k ∈ Set.Icc 0 M₁) (hM₂ : ∀ k, w₂ k ∈ Set.Icc 0 M₂)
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
    ‖movingDistinguishedForm S u v w₁ w₂ q K‖ ≤
      Real.sqrt (∫ p, ‖D p‖^2
        ∂(movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)) *
      (Real.sqrt (⟪u,y⟫_ℂ).re * Real.sqrt (⟪v,z⟫_ℂ).re) := by
  let μ := movingDistinguishedActiveMeasure d
  let ν := movingDistinguishedActiveMeasure e
  let C := Real.sqrt (∫ p, ‖D p‖^2 ∂μ.prod ν)
  let a (n : ℕ) := ∫ p, ‖movingDistinguishedWave w₁ (S.wave (1+n) u) p‖^2
    ∂(dm 1).prod (dm n)
  let b (n : ℕ) := ∫ p, ‖movingDistinguishedWave w₂ (S.wave (1+n) v) p‖^2
    ∂(dm 1).prod (dm n)
  let U (n : ℕ) := movingDistinguishedCoordinates w₁ (S.wave (1+(d+n)) u)
  let V (n : ℕ) := movingDistinguishedCoordinates w₂ (S.wave (1+(e+n)) v)
  let t (n : ℕ) := ∫ p, conj (U n p) * movingDistinguishedTransfer ν q (K n) (V n) p
    ∂μ.prod (volume.prod (dm n))
  have ha₀ (n : ℕ) : 0 ≤ a n := integral_nonneg fun _ => sq_nonneg _
  have hb₀ (n : ℕ) : 0 ≤ b n := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨ha,ha'⟩ := movingDistinguished_reindex (movingDistinguished_rows_normSq S hw₁ hM₁ hy) ha₀ d
  obtain ⟨hb,hb'⟩ := movingDistinguished_reindex (movingDistinguished_rows_normSq S hw₂ hM₂ hz) hb₀ e
  have hTerm (n : ℕ) : ‖t n‖ ≤ C * (Real.sqrt (a (d+n)) * Real.sqrt (b (e+n))) := by
    obtain ⟨hU,hUa⟩ := movingDistinguishedCoordinates_norm hw₁ hM₁ (S.valid (1+(d+n)) u)
    obtain ⟨hV,hVb⟩ := movingDistinguishedCoordinates_norm hw₂ hM₂ (S.valid (1+(e+n)) v)
    have h := (movingDistinguished_pair_bound μ ν (dm n) hq (hK n) hD hU hV (hMajor n)).2
    change ‖t n‖ ≤ C * (Real.sqrt (∫ p, ‖U n p‖ ^ 2 ∂μ.prod (volume.prod (dm n))) *
      Real.sqrt (∫ p, ‖V n p‖ ^ 2 ∂ν.prod (volume.prod (dm n)))) at h
    exact h.trans_eq (by congr 2 <;> simp only [U,V,μ,ν,hUa,hVb,a,b])
  exact (movingDistinguished_sum_bound (Real.sqrt_nonneg _) (fun n => ha₀ (d+n))
    (fun n => hb₀ (e+n)) ha.hasSum hb.hasSum hTerm).2.trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt ha') (Real.sqrt_le_sqrt hb')
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end QG.Scalar.Fields
