import QG.Recognition.Stone

/-! Obtaining the missing one-parameter scalar laws by tightness. Convergence
uses the full countably generated filter, tested on every cofinal sequence. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {H : Hilbert} {hbar : ℝ}

theorem gridCountable (G : Grid) : G.tail.IsCountablyGenerated := by
  unfold Grid.tail
  infer_instance

theorem unitLaw (B : Spectrum H) (v : H.E) (hv : ‖v‖ ^ 2 = 1) :
    IsProbabilityMeasure (B.law v) :=
  ⟨(ENNReal.toReal_eq_one_iff _).mp ((lawMass B v).trans hv)⟩

theorem levyExists [l.NeBot] (μ : ι → Measure ℝ) (hp : ∀ i, IsProbabilityMeasure (μ i))
    {f : ℝ → ℂ} (hc : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun i => charFun (μ i) t) l (𝓝 (f t))) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ t, f t = charFun ν t := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto l
  let p : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ (u n), hp _⟩
  have ht (t : ℝ) : Tendsto (fun n => charFun (p n) t) atTop (𝓝 (f t)) :=
    (h t).comp hu
  have hk : IsCompact (closure (Set.range p)) := by
    apply isCompact_closure_of_isTightMeasureSet
    simp [Set.mem_range]
    exact (isTightMeasureSet_of_tendsto_charFun (μ := fun n => (p n : Measure ℝ)) hc ht)
  obtain ⟨ν, _, k, hk', hν⟩ := hk.tendsto_subseq fun n => subset_closure (Set.mem_range_self n)
  exact ⟨ν, inferInstance, fun t => tendsto_nhds_unique ((ht t).comp hk'.tendsto_atTop)
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν t)⟩

theorem levyIntegral {μ : ι → Measure ℝ} (hp : ∀ i, IsProbabilityMeasure (μ i))
    {ν : Measure ℝ} (hq : IsProbabilityMeasure ν)
    (h : ∀ t, Tendsto (fun i => charFun (μ i) t) l (𝓝 (charFun ν t)))
    {f : ℝ → ℂ} (hc : Continuous f) (hb : IsBoundedBorel f) :
    Tendsto (fun i => ∫ e, f e ∂μ i) l (𝓝 (∫ e, f e ∂ν)) := by
  let p : ι → ProbabilityMeasure ℝ := fun i => ⟨μ i, hp i⟩
  let q : ProbabilityMeasure ℝ := ⟨ν, hq⟩
  have hl : Tendsto p l (𝓝 q) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    exact ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => (h t).comp hu
  obtain ⟨C, hf⟩ := hb.2
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hl
    (BoundedContinuousFunction.ofNormedAddCommGroup f hc C hf)

theorem fieldLaw (D : Dynamics H hbar) (z : Label) (v : H.E) (b : ℝ) :
    charFun ((D.field z).law v) b = ⟪v, D.S.act (.disp (b • z)) v⟫_ℂ := by
  rw [← waveChar, ← boundedDiag _ (waveBB _), (D.stone z).1]
  rfl

theorem energyLaw (D : Dynamics H hbar) (v : H.E) (b : ℝ) :
    charFun (D.energy.law v) b = ⟪v, D.S.act (.wait (-b * hbar)) v⟫_ℂ := by
  rw [← waveChar, waveForward D.S.hbar_pos, ← boundedDiag _ (forwardBB _ _), D.wait]

end QG.Recognition
