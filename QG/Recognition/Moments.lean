import QG.Recognition.Truncation

/-! The first-moment criterion for positive finite laws. Uniform tails also
imply integrability of the limiting energy. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {ι : Type} {l : Filter ι} {μ : ι → Measure ℝ} {ν : Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (hp : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ x) (hq : ∀ᵐ x ∂ν, 0 ≤ x)
    (hi : ∀ i, Integrable (fun x => x) (μ i)) (hw : WeakReadings l μ ν)

include hp hq hi hw

omit [IsFiniteMeasure ν] in
theorem tailsOfMean (hv : Integrable (fun x => x) ν)
    (hl : Tendsto (fun i => ∫ x, x ∂μ i) l (𝓝 (∫ x, x ∂ν))) :
    QG.Targets.FirstMomentTail l μ := by
  apply (tailControl hi).mpr
  intro ε hε
  obtain ⟨b, hb, he⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((clipTendsto hq hv).eventually_const_lt (show (∫ x, x ∂ν) - ε/2 < ∫ x, x ∂ν by linarith))).exists
  refine ⟨2*b, by positivity, ?_⟩
  have ht := (hl.sub (clipReading hw hb)).const_mul 2
  filter_upwards [ht.eventually_lt_const (show _ < ε by linarith)] with i hh
  exact (tailBelow (hp i) (hi i) hb).trans_lt hh

omit [IsFiniteMeasure ν] in
theorem meanOfTails (hv : Integrable (fun x => x) ν) (ht : QG.Targets.FirstMomentTail l μ) :
    Tendsto (fun i => ∫ x, x ∂μ i) l (𝓝 (∫ x, x ∂ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha, he⟩ := (tailControl hi).mp ht (ε/3) (by positivity)
  obtain ⟨b, hab, hb⟩ := ((eventually_ge_atTop a).and
    (Metric.tendsto_nhds.mp (clipTendsto hq hv) (ε/3) (by positivity))).exists
  have hb' := ha.trans hab
  filter_upwards [he, Metric.tendsto_nhds.mp (clipReading hw hb') (ε/3) (by positivity)] with i ht' hh
  have hm : (∫ x, clip b x ∂μ i) ≤ ∫ x, x ∂μ i :=
    integral_mono_ae (clipInt _ hb') (hi i) ((hp i).mono fun x hx => clipLtId hx _)
  have hr := tailAbove (hp i) (hi i) ha hab
  rw [Real.dist_eq, abs_sub_lt_iff] at hb hh ⊢
  constructor <;> linarith

theorem momentFinite [l.NeBot] (ht : QG.Targets.FirstMomentTail l μ) :
    Integrable (fun x => x) ν := by
  obtain ⟨a, ha, he⟩ := (tailControl hi).mp ht 1 one_pos
  have hb (b : ℝ) (hb : 0 ≤ b) :
      (∫ x, clip b x ∂ν) ≤ (∫ x, clip a x ∂ν) + 1 := by
    apply le_of_tendsto_of_tendsto (clipReading hw hb) ((clipReading hw ha).add_const 1)
    filter_upwards [he] with i hh
    have hm : (∫ x, clip b x ∂μ i) ≤ ∫ x, x ∂μ i :=
      integral_mono_ae (clipInt _ hb) (hi i) ((hp i).mono fun x hx => clipLtId hx _)
    linarith [tailAbove (hp i) (hi i) ha le_rfl]
  have hf : MemLp rad 2 ν := by
    apply sqFatou (l := atTop) (u := fun n : ℕ => clippedRoot n)
      (fun n => bbLp _ (clippedBB (Nat.cast_nonneg n))) radMeas _
      (C := (∫ x, clip a x ∂ν) + 1)
    · apply Frequently.of_forall
      intro n
      rw [sqNorm (bbLp _ (clippedBB (Nat.cast_nonneg n)))]
      have eq (x : ℝ) : ‖clippedRoot n x‖ ^ 2 = clip n x :=
        radSq (clipNonneg _ _)
      simp only [eq]
      exact hb _ (Nat.cast_nonneg n)
    · apply sqTendstoOfEq
      filter_upwards [hq] with x hx
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
      rw [clippedRoot, clipEq hx hn, rad]
  exact (integrable_congr (hq.mono fun _ h => radSq h)).mp (sqInt hf)

theorem tailsIffMean [l.NeBot] :
    QG.Targets.FirstMomentTail l μ ↔ Integrable (fun x => x) ν ∧
      Tendsto (fun i => ∫ x, x ∂μ i) l (𝓝 (∫ x, x ∂ν)) := by
  constructor
  · intro ht
    have hv := momentFinite hp hq hi hw ht
    exact ⟨hv, meanOfTails hp hq hi hw hv ht⟩
  exact fun h => tailsOfMean hp hq hi hw h.1 h.2

end QG.Recognition
