import QG.Scalar.Laboratory.Resets.CubicGaussianExhaustion
import QG.Scalar.Laboratory.Resets.FiniteResetGauge
import QG.Scalar.Laboratory.Resets.FiniteResetPolynomial

/-! The actual projected Wick cubic converges and implements all displacements
in a chosen finite-dimensional white span. -/

noncomputable section

open Filter MeasureTheory Submodule Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

open private cubicEntry from QG.Scalar.Laboratory.Resets.FiniteResetShear

variable {c : Constants} (A : Shear c) (b : WhiteBasis) (m : ℕ)

private def resetGaussianCoeff (i j k : ℕ) : ℝ := finiteResetCubicEntry A b m (i,j,k)

private theorem resetGaussianCoeff_symm : CubicSymmetric (resetGaussianCoeff A b m) := by
  constructor
  · intro i j k
    simp only [resetGaussianCoeff, finiteResetCubicEntry,
      show (j < m ∨ i < m ∨ k < m) ↔ (i < m ∨ j < m ∨ k < m) by tauto,
      cubicEntry, A.swap₁ (b i) (b j) (b k)]
  · intro i j k
    simp only [resetGaussianCoeff, finiteResetCubicEntry,
      show (i < m ∨ k < m ∨ j < m) ↔ (i < m ∨ j < m ∨ k < m) by tauto,
      cubicEntry, A.swap₂ (b i) (b j) (b k)]

/-- The projected physical polynomial satisfies the Gaussian Cauchy test
for every finite white prefix, including the empty prefix. -/
theorem finiteResetCubic_convergence : ResetCubicConvergence A b m := by
  let B := resetGaussianCoeff A b m
  have hB : Summable (fun u : ℕ × ℕ × ℕ => B u.1 u.2.1 u.2.2 ^ 2) :=
    (finiteResetCubic_square A b m).1
  obtain ⟨v, hv, _⟩ := wickCubicVector_limit B (resetGaussianCoeff_symm A b m) hB
  refine ⟨?_, ?_⟩
  · intro n
    have he : finiteResetCubic A b (n := n) m = wickCubicPrefix B n :=
      funext (finiteResetCubic_eq_wick A b m)
    rw [he]
    exact wickCubic_memLp _
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hv.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨N, fun n hn => ?_⟩
    simp_rw [finiteResetCubic_eq_wick A b m]
    change (∫ x, (wickCubicPrefix B n x - wickCubicPrefix B N (initial hn x)) ^ 2
      ∂gaussLaw 0) < ε
    rw [← wickCubicVector_sub_norm_sq_eq_integral B hn, ← Real.sq_sqrt hε.le]
    have h := hN n hn
    rw [dist_eq_norm] at h
    exact (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h

/-- One gauge works on the full real span of any finite list of white directions
and implements the cut action in the prescribed original basis. -/
theorem resetGauge_on_finite_directions {H : Hilbert} (S : Sectors H)
    {ι : Type*} [Finite ι] (u : ι → realFrameSpace) :
    ∃ V : Unitary H H, ∀ f : Amp, Amplitude f → shift f ∈ span ℝ (range u) →
      ∀ v : H.E, V (S.displacement f (V.symm v)) = A.W S b f v := by
  obtain ⟨e, q, hq⟩ := resetWhiteSpan_exists u
  let h := finiteResetCubic_convergence A e q
  refine ⟨resetGauge A e q S h (-1 / c.hbar), ?_⟩
  intro f hf hs v
  have hi : span ℝ (range u) ≤ span ℝ (e '' Iio q) := span_le.mpr (range_subset_iff.mpr hq)
  rw [resetGauge_inverse A e q S h, neg_div, neg_neg, ← A.W_independent S e b]
  simpa only [neg_div] using resetGauge_conjugation A e q S h hf (hi hs) v

end QG.Scalar.Laboratory
