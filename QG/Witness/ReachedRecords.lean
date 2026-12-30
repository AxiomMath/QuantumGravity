import QG.Witness.RecordWords

/-! Integrated comparisons on an arbitrary earlier record law.
The record can choose different dates, shapes and levels at each
count pair. One threshold precedes all these choices. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Witness
open ScalarModel Cutoffs Recognition QG.Approximation

variable {Y R : Type} [MeasurableSpace Y] {μ : Measure Y} {n g s : ℕ}
    {K : Set (Fin n → ℝ)} {J : ℕ → ℕ → ℕ}

structure RecordTrial (Y : Type) [MeasurableSpace Y] (g s : ℕ)
    (J : ℕ → ℕ → ℕ) (K : Set (Fin n → ℝ)) where
  counts : Counts
  choice : RecordLevel Y g s J counts
  dates : Y → Fin n → ℝ
  measured : StronglyMeasurable dates
  withinBox : ∀ y, dates y ∈ K

variable {c : Constants} {P : WeightedAxes} {L : Bands} {t : Counts → Demand}
    {m : ℕ → ℕ} (b : TestedSeries c P L t m)
    {C : Continuum c.hbar} {V : SiteMap C.H}

def reachedColumn (C : Continuum c.hbar) (V : SiteMap C.H)
    (w : List (BoundedLetter n)) (i : RecordTrial Y g s b.series.threshold K)
    (u : Y → Idle C.H R) (y : Y) :=
  amplify R (registeredError b C V w (i.choice.index y) (i.dates y)) (u y)

variable (h : FullFit b.data.regulator C V) (w : List (BoundedLetter n)) (hK : IsCompact K)
    {u : Y → Idle C.H R}

include h hK in
theorem recordLimit {ι : Type} {l : Filter ι}
    (i : ι → RecordTrial Y g s b.series.threshold K)
    (hi : Tendsto (fun a => min (i a).counts.g (i a).counts.s) l atTop)
    (u : Y → Idle C.H R) (y : Y) :
    Tendsto (fun a => reachedColumn b C V w (i a) u y) l (𝓝 0) := by
  have ht : Tendsto (fun a => (i a).choice.index y) l (levelGrid g s b.series.threshold).tail :=
    tendsto_comap_iff.mpr hi
  have hp := (allLevelsOfFit h g s).simultaneous.2.2.1.products
  have hc := registeredWord hp w hK (z := fun _ => u y) continuousOn_const
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (Metric.tendstoUniformlyOn_iff.mp hc ε hε)] with a ha
  rw [dist_comm]
  exact ha _ ((i a).withinBox y)

theorem recordBound (C : Continuum c.hbar) (V : SiteMap C.H) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ H : Hilbert, ∀ (D : Dynamics H c.hbar) p, ‖boundedWord D w p‖ ≤ M)
    (i : RecordTrial Y g s b.series.threshold K) (u : Y → Idle C.H R) (y : Y) :
    ‖reachedColumn b C V w i u y‖ ≤ 2 * ‖(M • u) y‖ := by
  let T := registeredError b C V w (i.choice.index y) (i.dates y)
  have ht : ‖T‖ ≤ M + M :=
    norm_sub_le_of_le ((includeBound _ _).trans (hb _ _ _)) (hb _ _ _)
  have hu := (amplifyBound R T).trans ht
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hM]
  exact ((amplify R T).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_eq (by ring))

variable [Countable R] (B : BorelPlacement V) (hu : MemLp u 2 μ)

include h B hu hK in
theorem recordRectangle (g s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ i : RecordTrial Y g s b.series.threshold K, N ≤ i.counts.g → N ≤ i.counts.s →
      (∫ y, ‖reachedColumn b C V w i u y‖ ^ 2 ∂μ) < ε := by
  let T := RecordTrial Y g s b.series.threshold K
  let a (i : T) := min i.counts.g i.counts.s
  let l := comap a atTop
  obtain ⟨M,hM,hb⟩ := wordBound c.hbar w
  have hm (i : T) : AEStronglyMeasurable (fun y => ‖reachedColumn b C V w i u y‖ ^ 2) μ :=
    (reachedIdleError b B i.choice w i.measured hu.aestronglyMeasurable).norm.pow 2
  have ht := flagIntegral (l := l) (hu.const_smul M)
    (e := fun i : T => reachedColumn b C V w i u) (.of_forall hm)
    (.of_forall fun i => ae_of_all _ (recordBound b w C V hM hb i u))
    (ae_of_all _ (recordLimit b h w hK (fun i : T => i) tendsto_comap u))
  have hf := ht.eventually (gt_mem_nhds he)
  rw [eventually_comap,eventually_atTop] at hf
  obtain ⟨N,hN⟩ := hf
  exact ⟨N,fun i hg hs => hN _ (le_min hg hs) i rfl⟩

end QG.Witness
