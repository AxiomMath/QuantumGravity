import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxWeights
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A complete space for a priced Fourier potential. The weighted value
and its weighted derivatives are carried in separate Lp coordinates.
Their relationships are closed multiplier graphs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev HarmonicLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  lp (fun _ : ℤ => Lp ℂ p (volume : Measure Space3)) 1

abbrev ModeAmbient := HarmonicLp 1 × (Axis → HarmonicLp 1) × (Axis → HarmonicLp 2)

private theorem multiplier_graph_closed {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (m : Space3 → ℂ) :
    IsClosed {z : Lp ℂ p (volume : Measure Space3) × Lp ℂ q (volume : Measure Space3) |
      ∀ᵐ k ∂volume, z.2 k = m k * z.1 k} := by
  apply IsSeqClosed.isClosed
  intro z w hmem ht
  have ht₁ : Tendsto (fun n => (z n).1) atTop (𝓝 w.1) :=
    (continuous_fst.tendsto w).comp ht
  have ht₂ : Tendsto (fun n => (z n).2) atTop (𝓝 w.2) :=
    (continuous_snd.tendsto w).comp ht
  obtain ⟨ns, hns, hfirst⟩ := (tendstoInMeasure_of_tendsto_Lp ht₁).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hsecond⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (ht₂.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hpoint : ∀ᵐ k ∂volume, ∀ n, (z n).2 k = m k * (z n).1 k :=
    ae_all_iff.mpr hmem
  filter_upwards [hfirst, hsecond, hpoint] with k hk₁ hk₂ hk
  have htprod : Tendsto (fun n => m k * (z (ns (ms n))).1 k) atTop (𝓝 (m k * w.1 k)) :=
    tendsto_const_nhds.mul (hk₁.comp hms.tendsto_atTop)
  have ht' : Tendsto (fun n => (z (ns (ms n))).2 k) atTop (𝓝 (m k * w.1 k)) :=
    htprod.congr (fun n => (hk (ns (ms n))).symm)
  exact tendsto_nhds_unique hk₂ ht'

def ModeGraph (Q : ℝ) : Submodule ℂ ModeAmbient where
  carrier := {z | (∀ i l, ∀ᵐ k ∂volume, z.2.1 i l k = auxModeMultiplier Q i l k * z.1 l k) ∧
    ∀ i l, ∀ᵐ k ∂volume, z.2.2 i l k = auxModeMultiplier Q i l k * z.1 l k}
  zero_mem' := by
    constructor
    · intro i l
      filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure Space3)] with k hk
      change (0 : Lp ℂ 1 (volume : Measure Space3)) k = auxModeMultiplier Q i l k * (0 : Lp ℂ 1 (volume : Measure Space3)) k
      rw [hk, Pi.zero_apply, mul_zero]
    · intro i l
      filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure Space3),
        Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with k h1 h2
      change (0 : Lp ℂ 2 (volume : Measure Space3)) k = auxModeMultiplier Q i l k * (0 : Lp ℂ 1 (volume : Measure Space3)) k
      rw [h1, h2, Pi.zero_apply, mul_zero]
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i l => ?_, fun i l => ?_⟩
    · filter_upwards [ha.1 i l, hb.1 i l, Lp.coeFn_add (a.2.1 i l) (b.2.1 i l),
        Lp.coeFn_add (a.1 l) (b.1 l)] with k h1 h2 h3 h4
      change (a.2.1 i l + b.2.1 i l) k = auxModeMultiplier Q i l k * (a.1 l + b.1 l) k
      rw [h3, h4, Pi.add_apply, Pi.add_apply, h1, h2, mul_add]
    · filter_upwards [ha.2 i l, hb.2 i l, Lp.coeFn_add (a.2.2 i l) (b.2.2 i l),
        Lp.coeFn_add (a.1 l) (b.1 l)] with k h1 h2 h3 h4
      change (a.2.2 i l + b.2.2 i l) k = auxModeMultiplier Q i l k * (a.1 l + b.1 l) k
      rw [h3, h4, Pi.add_apply, Pi.add_apply, h1, h2, mul_add]
  smul_mem' := by
    intro c a ha
    refine ⟨fun i l => ?_, fun i l => ?_⟩
    · filter_upwards [ha.1 i l, Lp.coeFn_smul c (a.2.1 i l), Lp.coeFn_smul c (a.1 l)] with k h1 h2 h3
      change (c • a.2.1 i l) k = auxModeMultiplier Q i l k * (c • a.1 l) k
      rw [h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1]
      ring
    · filter_upwards [ha.2 i l, Lp.coeFn_smul c (a.2.2 i l), Lp.coeFn_smul c (a.1 l)] with k h1 h2 h3
      change (c • a.2.2 i l) k = auxModeMultiplier Q i l k * (c • a.1 l) k
      rw [h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1]
      ring

theorem modeGraph_isClosed (Q : ℝ) : IsClosed (ModeGraph Q : Set ModeAmbient) := by
  have h₁ (l : ℤ) : Continuous (fun z : ModeAmbient => z.1 l) :=
    (lp.evalCLM ℂ _ 1 l).continuous.comp continuous_fst
  have h₂ (i : Axis) (l : ℤ) : Continuous (fun z : ModeAmbient => z.2.1 i l) :=
    (lp.evalCLM ℂ _ 1 l).continuous.comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have h₃ (i : Axis) (l : ℤ) : Continuous (fun z : ModeAmbient => z.2.2 i l) :=
    (lp.evalCLM ℂ _ 1 l).continuous.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  change IsClosed ({z : ModeAmbient |
    (∀ i l, ∀ᵐ k ∂volume, z.2.1 i l k = auxModeMultiplier Q i l k * z.1 l k) ∧
    (∀ i l, ∀ᵐ k ∂volume, z.2.2 i l k = auxModeMultiplier Q i l k * z.1 l k)})
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun l =>
    (multiplier_graph_closed (p := 1) (q := 1) (auxModeMultiplier Q i l)).preimage
      ((h₁ l).prodMk (h₂ i l))).inter
    (isClosed_iInter fun i => isClosed_iInter fun l =>
      (multiplier_graph_closed (p := 1) (q := 2) (auxModeMultiplier Q i l)).preimage
        ((h₁ l).prodMk (h₃ i l)))

instance modeGraph_complete (Q : ℝ) : CompleteSpace (ModeGraph Q) :=
  (modeGraph_isClosed Q).completeSpace_coe

end QG.Scalar.Geometry.AuxiliaryPrice
