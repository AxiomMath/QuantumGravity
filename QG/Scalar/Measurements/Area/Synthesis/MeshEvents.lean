import QG.Scalar.Measurements.Area.Synthesis.MeshGaussian

/-! A uniform event bound for finitely many Gaussian variables. -/

noncomputable section

open MeasureTheory Set Filter Finset QG.ScalarModel QG.Boson QG.Recognition

namespace QG.Scalar.Measurements.Area.Synthesis

/-- Form one measurable good event on the original law from finitely
many measurable scalar bounds, with the summed failure probabilities. -/
theorem gaussian_finite_good_event {ι : Type*} [Fintype ι]
    (f : ι → (ℕ → ℝ) → ℝ) (hMeas : ∀ i, Measurable (f i)) (r q : ι → ℝ)
    (hProb : ∀ i, Gaussian.law.real {y | r i < f i y} ≤ q i) :
    ∃ G : Set (ℕ → ℝ), MeasurableSet G ∧
      (∀ y ∈ G, ∀ i, f i y ≤ r i) ∧ Gaussian.law.real Gᶜ ≤ ∑ i, q i := by
  classical
  let G : Set (ℕ → ℝ) := ⋂ i, {y | f i y ≤ r i}
  refine ⟨G, MeasurableSet.iInter (fun i => measurableSet_le (hMeas i) measurable_const), ?_, ?_⟩
  · intro y hy i
    exact mem_iInter.mp hy i
  · change Gaussian.law.real (⋂ i, {y | f i y ≤ r i})ᶜ ≤ _
    rw [compl_iInter]
    simp only [compl_ofPred, not_le]
    exact (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun i _ => hProb i)

variable {K : Hilbert}

/-- The clipped centre box has a failure probability proportional to the
number of coordinates. No orthogonality of the corrected centre labels
is needed for this step. -/
theorem white_centre_box_prob {ι : Type*} [Fintype ι] (S : Sectors K) (b : WhiteBasis)
    (u : ι → realFrameSpace) {σ A : ℝ} (hσ : 0 < σ) (hu : ∀ i, ‖u i‖ ≤ σ)
    (hA : 0 ≤ A) :
    ∃ G : Set (ℕ → ℝ), MeasurableSet G ∧
      (∀ y ∈ G, ∀ i, |whiteLinear b (u i) y| ≤ A * σ) ∧
      Gaussian.law.real Gᶜ ≤ Fintype.card ι * (2 * Real.exp (-A^2 / 2)) := by
  have hh (i : ι) : Measurable (fun y => |whiteLinear b (u i) y|) :=
    (Lp.stronglyMeasurable _).measurable.abs
  obtain ⟨G, hG, hCut, hProb⟩ := gaussian_finite_good_event _ hh (fun _ => A*σ)
    (fun _ => 2 * Real.exp (-A^2 / 2)) (fun i => by
      have hSub : {y | A*σ < |whiteLinear b (u i) y|} ⊆
          {y | A*σ ≤ |whiteLinear b (u i) y|} := by
        intro y hy
        simp only [Set.mem_ofPred_eq] at hy ⊢
        exact le_of_lt hy
      exact (measureReal_mono hSub (measure_ne_top Gaussian.law _)).trans
        (whiteLinear_abs_tail S b (u i) hσ (hu i) hA))
  refine ⟨G, hG, hCut, hProb.trans_eq ?_⟩
  rw [sum_const, card_univ, nsmul_eq_mul]

end QG.Scalar.Measurements.Area.Synthesis
