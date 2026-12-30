import QG.Recognition.Positive

/-! K1 identifies all finite combination measures, also when the mass
goes to zero. The mixed assertion compares their complex polarizations. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {hbar : ℝ} {A : Arrays hbar} {k : Gram Label}
    {D : Dynamics H hbar} {J : ∀ i, Unitary (A.H i) H}

theorem boundedPolarized (B : Spectrum H) {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v w : H.E) :
    polarized B.law f v w = ⟪v, B.bounded f w⟫_ℂ := by
  unfold polarized
  simp only [← boundedDiag B hf, map_add, map_sub, map_smul]
  exact (polarPair v w (B.bounded f v) (B.bounded f w)).symm

theorem comboLimit (hc : ColumnLimits A.net D.S J) (c : Coeff) :
    Tendsto (fun i => J i (combo (A.osc i).dyn c)) A.grid.tail (𝓝 (combo D c)) := by
  simp only [combo, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  exact tendsto_finsetSum _ fun w _ => (columnAt hc w).const_smul _

theorem mixedLimit (hc : ColumnLimits A.net D.S J)
    (hl : CharLimits (fun i => (A.osc i).dyn.energy) D.energy J A.grid.tail)
    (c d : Coeff) {f : ℝ → ℂ} (hf : Continuous f) (hb : IsBoundedBorel f) :
    Tendsto (fun i => let M := (A.osc i).dyn
      polarized M.energy.law f (combo M c) (combo M d)) A.grid.tail
      (𝓝 (polarized D.energy.law f (combo D c) (combo D d))) := by
  let := gridCountable A.grid
  obtain ⟨M, hm, he⟩ := bbBound hb
  have hx := movingInput (c := M) (fun _ => (carryBound _ _).trans (boundedNorm _ hb hm he))
    (calculusLimits hl hf hb) (comboLimit hc d)
  have hs := (comboLimit hc c).inner (𝕜 := ℂ) hx
  simpa only [boundedPolarized _ hb, carryAt, LinearIsometryEquiv.inner_map_map] using hs

theorem lawsOfColumns (hc : ColumnLimits A.net D.S J)
    (ht : Total D.S.column) (hu : ∀ v, Continuous fun t => D.S.act (.wait t) v)
    (hg : Matrix.gram ℂ D.S.column = k) :
    ∃ μ, FourierLaws hbar k μ ∧ ∀ c,
      WeakReadings A.grid.tail (fun i => wordLaws (A.osc i).dyn c) (μ c) := by
  subst k
  have hl := waitCharLimits hc ht hu D.wait
  refine ⟨wordLaws D, canonicalLaws D, ?_⟩
  intro c f hf hb
  simpa only [wordLaws, boundedPolarized _ hb, boundedDiag _ hb] using mixedLimit hc hl c c hf hb

theorem lawsOfContinuity (h : K1 A.net k) :
    ∃ μ, FourierLaws hbar k μ ∧ ∀ c,
      WeakReadings A.grid.tail (fun i => wordLaws (A.osc i).dyn c) (μ c) := by
  obtain ⟨D, J, he, hc⟩ := dynamicsOfContinuity h
  apply lawsOfColumns hc
  · rw [he]
    exact reconstructedTotal h
  · rw [he]
    exact fun v => (orbitTest h v).2
  · rw [he]
    exact Matrix.ext (reconstructedGram h)

end QG.Recognition
