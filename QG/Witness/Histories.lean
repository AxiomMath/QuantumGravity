import QG.Witness.AdaptiveTesting

/-! Volume I · Histories of arbitrary finite length with varying quantum systems and
standard Borel records. Later settings are functions of the whole record. Each stage
retains its full outcome. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace QG.Witness
open ScalarModel Recognition

variable {H K L F : Hilbert} {X Y Z S : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace S]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z] [StandardBorelSpace S]
    {n m : ℕ}

theorem advanceRectangle (W : Ensemble H X) (I : Instrument H K X Y)
    {A : Set X} (ha : MeasurableSet A) {B : Set Y} (hb : MeasurableSet B) (T : Op K) :
    (advance W I).read (A ×ˢ B) T =
      ∫ x in A, (W.state x).read ((I.event x B).pull T) ∂W.law := by
  classical
  rw [advanceRead W I (ha.prod hb), ← integral_indicator ha]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [Set.mk_preimage_prod_right_eq_if,Set.indicator_apply]
  split
  · rfl
  exact SigmaAdditive.empty (L := fun D => (W.state x).read ((I.event x D).pull T))
    (fun D hd hp => I.countable x D hd hp _ _)

theorem advanceMarginal (W : Ensemble H X) (I : Instrument H K X Y) :
    (advance W I).law.map Prod.fst = W.law := by
  apply Measure.ext
  intro A ha
  rw [Measure.map_apply measurable_fst ha, show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Y) by
    ext p; simp]
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply Complex.ofReal_injective
  rw [← Ensemble.readUnit,advanceRectangle W I ha .univ,← Ensemble.readUnit]
  simp only [I.total,Ensemble.read]

def initial (s : S) (ρ : State H) : Ensemble H S where
  law := Measure.dirac s
  normalized := inferInstance
  state _ := ρ
  readings _ := measurable_const

theorem initialAffine : AffineLaw (initial (S := S) (H := H)) := by
  classical
  intro D hd T
  have he (s : S) (ρ : State H) :
      (initial s ρ).read D T = D.indicator (fun _ => ρ.read T) s := by
    simp only [initial,Ensemble.read,setIntegral_dirac,Set.indicator_apply]
  simp_rw [he]
  refine ⟨fun _ => measurable_const.indicator hd, ?_⟩
  intro s j _ p ρ σ hm
  by_cases hs : s ∈ D
  · simp only [Set.indicator_of_mem hs, hm.2.2]
  simp [Set.indicator_of_notMem hs]

/-- X is the whole record on entry, Z the whole record on exit.
An instrument may include its policy via `controlled`. -/
inductive Adaptive : (H : Hilbert) → (X : Type) → [MeasurableSpace X] → [StandardBorelSpace X] →
    (L : Hilbert) → (Z : Type) → [MeasurableSpace Z] → [StandardBorelSpace Z] → ℕ → Type 1 where
  | done {H : Hilbert} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] :
      Adaptive H X H X 0
  | step {H K L : Hilbert} {X Y Z : Type}
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
      [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
      {n : ℕ} (I : Instrument H K X Y) (tail : Adaptive K (X × Y) L Z n) :
      Adaptive H X L Z (n + 1)

namespace Adaptive

def run (P : Adaptive H X K Y n) : Ensemble H X → Ensemble K Y := by
  induction P with
  | done => exact id
  | step I _ runTail => exact fun W => runTail (advance W I)

def prior (P : Adaptive H X K Y n) : Y → X := by
  induction P with
  | done => exact id
  | step _ _ projection => exact Prod.fst ∘ projection

theorem priorMeasurable (P : Adaptive H X K Y n) : Measurable P.prior := by
  induction P with
  | done => exact measurable_id
  | step _ _ h => exact measurable_fst.comp h

/-- Discarding an entire suffix recovers every prefix event. -/
theorem marginal (P : Adaptive H X K Y n) (W : Ensemble H X) :
    (P.run W).law.map P.prior = W.law := by
  induction P with
  | done => exact Measure.map_id
  | step I tail ih =>
    change (tail.run (advance W I)).law.map (Prod.fst ∘ tail.prior) = _
    rw [← Measure.map_map measurable_fst tail.priorMeasurable,ih,advanceMarginal]

def idle (P : Adaptive H X K Y n) (R : Type) [Countable R] :
    Adaptive (joint H R) X (joint K R) Y n := by
  induction P with
  | done => exact .done
  | step I _ fullTail => exact .step (extendInstrument R I) fullTail

omit [StandardBorelSpace S] in
theorem affine (P : Adaptive H X K Y n) {W : S → State F → Ensemble H X} (h : AffineLaw W) :
    AffineLaw (fun s ρ => P.run (W s ρ)) := by
  induction P with
  | done => exact h
  | step I _ ih => exact ih (h.next I)

variable (P : Adaptive H X K Y n)

def output (s : X) (ρ : State H) : Ensemble K Y := P.run (initial s ρ)

theorem readings : AffineLaw P.output := P.affine initialAffine

def records (ρ : State H) : ProbabilityTheory.Kernel X Y where
  toFun s := (P.output s ρ).law
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro D hd
    have hm := ((P.readings D hd 1).setting ρ).re.ennreal_ofReal
    simpa only [Ensemble.readUnit,RCLike.re_eq_complex_re,Complex.ofReal_re,
      ofReal_measureReal (measure_ne_top _ _)] using hm

theorem markov (ρ : State H) : ProbabilityTheory.IsMarkovKernel (P.records ρ) :=
  ⟨fun s => (P.output s ρ).normalized⟩

theorem mixtureLaw (s : X) {j : Type} [Fintype j] {p : j → ℝ} {ρ : j → State H}
    {σ : State H} (hm : mixture p ρ σ) {D : Set Y} (hd : MeasurableSet D) :
    (P.records σ s).real D = ∑ i, p i * (P.records (ρ i) s).real D := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  have h := (P.readings D hd 1).mix s hm
  simp only [Ensemble.readUnit] at h
  exact h

theorem presentation {ρ σ : State H} (he : SameState ρ σ) (s : X) :
    P.records ρ s = P.records σ s := by
  apply Measure.ext
  intro D hd
  have heq := (P.readings D hd 1).same s he
  simp only [Ensemble.readUnit, Complex.ofReal_inj] at heq
  change (P.output s ρ).law D = (P.output s σ).law D
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp heq

theorem forget (Q : Adaptive K Y L Z m) (s : X) (ρ : State H) :
    (Q.run (P.output s ρ)).law.map Q.prior = P.records ρ s :=
  Q.marginal _

end Adaptive

end QG.Witness
