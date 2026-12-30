import QG.Witness.MovingActions
import QG.Spectral.Comparison

/-! Borel spectral tests in the presence of crossings. Use the
norm topology of the raw resolvent and the actual bottom. The
resolved values of the pointwise operator family have separable range. -/

noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Topology
namespace QG.Witness
open ScalarModel Cutoffs Recognition

variable {Y : Type} [MeasurableSpace Y]

theorem measuredByLimits {E F : Type} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [TopologicalSpace F] [T2Space F] {q : Y → E} (hq : StronglyMeasurable q)
    {f : Y → F} (h : ∀ {p : ℕ → Y} {y}, Tendsto (q ∘ p) atTop (𝓝 (q y)) →
      Tendsto (f ∘ p) atTop (𝓝 (f y))) : StronglyMeasurable f := by
  borelize E
  have := hq.isSeparable_range.secondCountableTopology
  have hr : StronglyMeasurable (Set.rangeFactorization q) :=
    hq.measurable.subtype_mk.stronglyMeasurable
  let g := Set.rangeSplitting q
  have hc : Continuous (f ∘ g) := by
    apply continuous_iff_seqContinuous.mpr
    intro p y hp
    apply h (p := g ∘ p) (y := g y)
    simpa only [g,Function.comp_def,Set.apply_rangeSplitting] using
      (continuous_subtype_val.tendsto _).comp hp
  have eq (y : Y) : f (g (Set.rangeFactorization q y)) = f y := by
    apply tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ)))
    apply h (p := fun _ => g (Set.rangeFactorization q y))
    simp only [g,Function.comp_def,Set.apply_rangeSplitting,Set.rangeFactorization]
    exact tendsto_const_nhds
  exact (show (f ∘ g) ∘ Set.rangeFactorization q = f from funext eq) ▸
    hc.comp_stronglyMeasurable hr

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ} {O : Y → ScalarModel.Oscillator H hbar g s}
    {x : Y → H.E}

theorem measuredFlight (hr : StronglyMeasurable fun y => ScalarModel.resolvent (O y))
    (hb : StronglyMeasurable fun y => (O y).bottom) {z : Y → Date × ℝ}
    (hz : StronglyMeasurable z) (hx : StronglyMeasurable x) :
    StronglyMeasurable fun y => flight (O y).dyn (z y).1 (z y).2 (x y) := by
  apply measuredByLimits ((hr.prodMk hb).prodMk (hz.prodMk hx))
  intro p y hp
  have ht := Spectral.subtractedStrong (O y) (Oᵢ := O ∘ p)
    (fun v => ((ContinuousLinearMap.apply ℂ H.E v).continuous.tendsto _).comp
      hp.fst_nhds.fst_nhds) hp.fst_nhds.snd_nhds
  exact flightSequence hbar ht hp.snd_nhds.fst_nhds hp.snd_nhds.snd_nhds

theorem measuredEnergy (hr : StronglyMeasurable fun y => ScalarModel.resolvent (O y))
    (hb : StronglyMeasurable fun y => (O y).bottom) {f : ℝ → ℂ}
    (hf : Continuous f) (hb' : IsBoundedBorel f) (hx : StronglyMeasurable x) :
    StronglyMeasurable fun y => (O y).dyn.energy.bounded f (x y) := by
  apply measuredByLimits ((hr.prodMk hb).prodMk hx)
  intro p y hp
  have ht := Spectral.subtractedStrong (O y) (Oᵢ := O ∘ p)
    (fun v => ((ContinuousLinearMap.apply ℂ H.E v).continuous.tendsto _).comp
      hp.fst_nhds.fst_nhds) hp.fst_nhds.snd_nhds
  obtain ⟨M,hM⟩ := hb'.2
  exact movingInput (fun _ => boundedNorm _ hb' ((norm_nonneg _).trans (hM 0)) hM)
    (Spectral.boundedContinuousLimits ht hf hb') hp.snd_nhds

end QG.Witness
