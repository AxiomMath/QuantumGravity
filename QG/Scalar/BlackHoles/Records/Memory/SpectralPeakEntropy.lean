import QG.Scalar.BlackHoles.Records.Memory.CentralSpectrumRotation

/-! The retained Page comparison for a normalized input column in arbitrary
coordinates. Zero spectral weights are omitted only inside the proof. -/

noncomputable section
open Filter
open scoped Classical ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

private theorem sum_support_eq_of_zero {ι : Type} [Fintype ι] (p : ι → ℝ) (f : ι → ℝ)
    (hf : ∀ i, p i = 0 → f i = 0) :
    (∑ i : {j // p j ≠ 0}, f i.val) = ∑ i, f i := by
  rw [← Finset.subtype_univ (fun j => p j ≠ 0), Finset.sum_subtype_eq_sum_filter f]
  exact Finset.sum_filter_of_ne fun i _ hi hn => hi (hf i hn)

/-- The uniform all-prefix retained estimate accepts arbitrary loaded
coordinates and uses the eigenvalues of their actual Gram. -/
theorem thermalPeakRetainedEntropy_eventually_allPrefixes_spectral {d : Mesh} {F : Barrier}
    {M B lo : ℝ} (hM : d.θ ≤ M) (hB : 0 < B) (hlo : 0 < lo) (hlive : lo < d.θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ B * R ^ 2 → ∀ {last : ℕ}, last ≤ t.slots * t.rounds →
        thermalPrefixDate t last ≤ t.endDate →
        ∀ {ι : Type} [Fintype ι] (τ : Path t) (X : Matrix (Fin (D d R s₀)) ι ℂ),
          (Xᴴ * X).trace = 1 →
          let p := (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues
          1 - ε ≤ probabilityOf (fun z : Draw t => ∀ m ≤ last,
            let U := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m X
            ∃ hW : 0 < (Uᴴ * U).trace.re,
              |thermalPeakRetainedEntropy t m τ z X hW - thermalPeakNumericalEntropy t m p| ≤
                C * (1 + Real.log R)) := by
  obtain ⟨C, hC, hprob⟩ := thermalPeakRetainedEntropy_eventually_allPrefixes (F := F) hM hB hlo hlive
  refine ⟨C, hC, fun ε hε => ?_⟩
  filter_upwards [hprob ε hε] with R hprob
  intro s₀ t hstart hround last hl hd ι _ τ X hX p
  let I := {j // p j ≠ 0}
  let q (j : I) := p j.val
  obtain ⟨hcard, Y, hY, hG⟩ := loadedColumn_diagonalGram_support X
  have hG' : Yᴴ * Y = @Matrix.diagonal I ℂ (Classical.decEq I) _ (fun j => (q j : ℂ)) := by
    rw [hG]
    ext a b
    simp only [Matrix.diagonal, Matrix.of_apply]
    split_ifs <;> rfl
  have hpsum : ∑ j, p j = 1 := by
    have ht := congrArg Complex.re
      (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian.trace_eq_sum_eigenvalues
    change (Xᴴ * X).trace.re = (∑ j, (p j : ℂ)).re at ht
    rw [hX, Complex.one_re, Complex.re_sum] at ht
    simpa only [Complex.ofReal_re] using ht.symm
  have hq : ∑ j, q j = 1 := (sum_support_eq_of_zero p p fun _ hi => hi).trans hpsum
  refine (hprob t hstart hround hl hd hcard τ Y q hG' hq).trans (probabilityOf_mono ?_)
  intro z hz m hm
  obtain ⟨hw, herr⟩ := hz m hm
  have htr := selectedHistoryColumn_trace_of_body_eq t z (historyScoreGridPaths t m τ) m X Y hY.symm
  have hwX : 0 < ((selectedHistoryColumn t z (historyScoreGridPaths t m τ) m X)ᴴ *
      selectedHistoryColumn t z (historyScoreGridPaths t m τ) m X).trace.re :=
    by simpa only [htr] using hw
  refine ⟨hwX, ?_⟩
  rw [thermalPeakRetainedEntropy_of_body_eq t m τ z X Y hY.symm hwX hw]
  have hscore : thermalPeakNumericalEntropy t m q = thermalPeakNumericalEntropy t m p := by
    let f (j : ι) := p j * ∑ π : Path t, probability t π *
      min (-Real.log (p j) - Real.log (pathLaw t π m)) (Real.log (D d R (prior t π m) : ℝ))
    change (∑ j : I, f j.val) = ∑ j, f j
    refine sum_support_eq_of_zero p f fun j hj => ?_
    change p j * _ = 0
    rw [hj, zero_mul]
  rwa [hscore] at herr

end QG.Scalar.Records
