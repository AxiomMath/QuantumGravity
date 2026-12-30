import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhitePhysicalGraph
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteBandProjections
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraphTransport
import QG.Scalar.Laboratory.Resets.PathResetWeightedFrame
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.DyadicWhiteBasis

/-! The actual three reset quadrature families sit in the first prefix
after a regular finite-rank adjustment of the physical dyadic basis. -/

noncomputable section

open Set Submodule Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Boson.Removal
open private labelWeightedWhite_mem from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhitePhysicalGraph

private theorem resetLabelMoment {f : Amp} (h : Amplitude (weightAmp (labelWeight 2) f))
    (hf : Amplitude f) (a : Component) :
    Integrable (fun p : Space3 => (1 + ‖p‖ ^ 2) ^ 2 * ‖f p a‖ ^ 2) := by
  let F (p : Space3) := ((1 + ‖p‖ ^ 2 : ℝ) : ℂ) * f p a
  have hFm : AEStronglyMeasurable F volume := by
    apply AEStronglyMeasurable.mul _ (hf.1 a).aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hdom (p : Space3) : 1 + ‖p‖ ^ 2 ≤ labelWeight 2 p := by
    have hp : 1 + ‖p‖ ^ 2 ≤ (1 + ‖p‖) ^ 2 := by nlinarith [norm_nonneg p]
    exact hp.trans (le_mul_of_one_le_right (by positivity) (by
      have hx := Real.rpow_nonneg (norm_nonneg p) (-3 / 4 : ℝ)
      linarith))
  have hFLp : MemLp F 2 volume :=
    (h.1 a).norm.mono' hFm (ae_of_all _ fun p => by
      change ‖F p‖ ≤ ‖weightAmp (labelWeight 2) f p a‖
      simp only [F, norm_mul, Complex.norm_real, weightAmp, Pi.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg (show 0 ≤ 1 + ‖p‖ ^ 2 by positivity),
        Real.norm_of_nonneg ((by positivity : 0 ≤ 1 + ‖p‖ ^ 2).trans (hdom p))]
      exact mul_le_mul_of_nonneg_right (hdom p) (norm_nonneg _))
  refine (Recognition.sqInt hFLp).congr (ae_of_all _ fun p => ?_)
  simp only [F, norm_mul, Complex.norm_real, mul_pow,
    Real.norm_of_nonneg (show 0 ≤ 1 + ‖p‖ ^ 2 by positivity)]

/-- Adapt any dyadic basis to the actual reset quadratures by a correction
whose range is contained in a finite-dimensional subspace of the physical graph. -/
theorem pathReset_moveDyadicWhiteBasis_withMoments {c : Constants} {l : Layout} {r : ℝ} (R : Reset l r c)
    (b : WhiteBasis) (band : ℕ → ℤ) (hb : ∀ i, WhiteSupported (whiteDyadicBand (band i)) (b i)) :
    ∃ (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (d : ℕ) (C : ℝ)
      (K : Submodule ℝ realFrameSpace),
      FiniteDimensional ℝ K ∧ K ≤ whiteWeightedDomain (whiteGraphWeight c.hbar) ∧
      (∀ x, U x - x ∈ K) ∧
      (∀ i : Paths.Slot,
        let V := span ℝ (whiteBasisMove b U '' Iio d)
        shift (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ V) ∧
      (∀ i : ℕ, whiteBasisMove b U i ∈ whiteWeightedDomain (whiteGraphWeight c.hbar)) ∧
      (∀ i < d, ∀ a : Component, Integrable (fun p : Space3 =>
        (1 + ‖p‖ ^ 2) ^ 2 * ‖Boson.frame (whiteBasisMove b U) i p a‖ ^ 2)) ∧
      0 ≤ C ∧ WhitePrefixGraphBound (whiteGraphWeight c.hbar) (whiteBasisMove b U) C := by
  classical
  let w := whiteGraphWeight c.hbar
  have hh := c.quantum.le
  obtain ⟨target, d, hR, hr⟩ := pathReset_weightedWhiteSpan R
  let e (i : Fin d) := b i.val
  let f (i : Fin d) := target i.val
  let K := span ℝ (range e ∪ range f)
  have hKdim : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite _ ((finite_range e).union (finite_range f))
  have hbG (i : ℕ) : b i ∈ whiteWeightedDomain w :=
    (whiteWeighted_dyadic_vector hh (b i) (hb i)).choose
  have hK : K ≤ whiteWeightedDomain w := by
    apply span_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hbG i.val
    · exact labelWeightedWhite_mem hh (hr i.val i.isLt 1)
  obtain ⟨U, hUf, hU⟩ := orthogonalAdjustment e f
    (b.orthonormal.comp Fin.val Fin.val_injective)
    (target.orthonormal.comp Fin.val Fin.val_injective) Finset.univ K
    (fun i _ => subset_span (Or.inl (mem_range_self i)))
    (fun i _ => subset_span (Or.inr (mem_range_self i)))
  have hmove (i : ℕ) (hi : i < d) : whiteBasisMove b U i = target i :=
    (whiteBasisMove_apply b U i).trans (hUf ⟨i, hi⟩ (Finset.mem_univ _))
  have hprefix : (whiteBasisMove b U '' Iio d) = target '' Iio d := by
    apply Set.image_congr
    exact fun i hi => hmove i hi
  obtain ⟨C, hC, hbounded⟩ := whitePrefixGraphBound_move (Real.sqrt_nonneg 2)
    (dyadicWhitePrefixGraphBound b band hb hh) K hK U hU
  refine ⟨U, d, C, K, hKdim, hK, hU, ?_, ?_, ?_, hC, hbounded⟩
  · intro i
    rw [hprefix]
    exact hR i
  · intro i
    change U (b i) ∈ whiteWeightedDomain w
    exact sub_add_cancel (U (b i)) (b i) ▸
      (whiteWeightedDomain w).add_mem (hK (hU (b i))) (hbG i)
  · intro i hi a
    change Integrable (fun p : Space3 => (1 + ‖p‖ ^ 2) ^ 2 *
      ‖frameRep (whiteBasisMove b U i) p a‖ ^ 2)
    rw [hmove i hi]
    exact resetLabelMoment (hr i hi 2) (frameRep_real (target i)).1 a

/-- The actual reset directions admit an initial white prefix, with a
uniform graph constant on every prefix and every required physical energy mode. -/
theorem pathReset_dyadicWhiteBasis_withMoments {c : Constants} {l : Layout} {r : ℝ} (R : Reset l r c) :
    ∃ (b : WhiteBasis) (d : ℕ) (C : ℝ),
      (∀ i : Paths.Slot,
        let V := span ℝ (b '' Iio d)
        shift (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ V) ∧
      (∀ i : ℕ, b i ∈ whiteWeightedDomain (whiteGraphWeight c.hbar)) ∧
      (∀ i < d, ∀ a : Component, Integrable (fun p : Space3 =>
        (1 + ‖p‖ ^ 2) ^ 2 * ‖Boson.frame b i p a‖ ^ 2)) ∧
      0 ≤ C ∧ WhitePrefixGraphBound (whiteGraphWeight c.hbar) b C := by
  obtain ⟨b, band, hb⟩ := exists_dyadicWhiteBasis
  obtain ⟨U, d, C, _, _, _, _, hR, he, hm, hC, hbdd⟩ := pathReset_moveDyadicWhiteBasis_withMoments R b band hb
  exact ⟨whiteBasisMove b U, d, C, hR, he, hm, hC, hbdd⟩

end QG.Scalar.Laboratory
