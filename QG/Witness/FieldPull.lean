import QG.Witness.RecordTables
import QG.Witness.SampledReadings

/-! Weak integration against the earlier instrument. Existence,
measurability and complete positivity use sampled event maps.
They hold without choosing posterior states jointly in the setting. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexOrder
namespace QG.Witness
open ScalarModel

variable {H K : Hilbert} {S Y α : Type} [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y]

def FieldRead (I : Instrument H K S Y) (T : S × Y → Op K) (A : S → Op H) : Prop :=
  ∀ s ρ, ρ.read (A s) = ∫ y, ((outcome I s ρ).state y).read (T (s,y)) ∂(outcome I s ρ).law

omit [StandardBorelSpace S] [StandardBorelSpace Y] in
theorem fieldSamples [Countable α] (T : α → S × Y → Op K)
    (ht : ∀ i u v, Measurable fun p => ⟪u,T i p v⟫_ℂ) (M : α → ℝ) (hb : ∀ i p, ‖T i p‖ ≤ M i) :
    ∃ a : ℕ → SimpleFunc (S × Y) (S × Y), ∀ i p, EntryLimit (fun n => T i (a n p)) (T i p) := by
  obtain ⟨a,ha⟩ := recordSamples T ht M hb
  exact ⟨a,fun i p u v => tendsto_const_nhds.inner (𝕜 := ℂ) (ha i p v)⟩

theorem fieldPull (I : Instrument H K S Y) (T : S × Y → Op K)
    (ht : ∀ u v, Measurable fun p => ⟪u,T p v⟫_ℂ) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ p, ‖T p‖ ≤ M) :
    ∃ A, FieldRead I T A ∧ (∀ s, ‖A s‖ ≤ M) ∧ ∀ ρ : State H, Measurable fun s => ρ.read (A s) := by
  obtain ⟨a,ha⟩ := fieldSamples (fun _ : Unit => T) (fun _ => ht) (fun _ => M) (fun _ => hb)
  have hl := sampledLimit I T hb (ha ())
  choose A hA he using fun s => representReadings (fun n => sampledBound I (a n) T hm hb s) (hl s)
  refine ⟨A,he,hA,fun ρ => ?_⟩
  simp only [he]
  exact measurable_of_tendsto_metrizable' atTop (fun n => sampledSetting I (a n) T ρ)
    (tendsto_pi_nhds.mpr fun s => hl s ρ)

variable {I : Instrument H K S Y} {T : S × Y → Op K} {A : S → Op H}

theorem FieldRead.limit (h : FieldRead I T A) {M : ℝ} (hb : ∀ p, ‖T p‖ ≤ M)
    {a : ℕ → SimpleFunc (S × Y) (S × Y)} (ha : ∀ p, EntryLimit (fun n => T (a n p)) (T p))
    (s : S) : EntryLimit (fun n => sampled I (a n) T s) (A s) := by
  apply entryLimitOfRead
  intro ρ
  rw [h s ρ]
  exact sampledLimit I T hb ha s ρ

theorem fieldPositive {k : ℕ} (F : Fin k → Fin k → S × Y → Op K)
    (ht : ∀ i j u v, Measurable fun p => ⟪u,F i j p v⟫_ℂ)
    (M : Fin k → Fin k → ℝ) (hb : ∀ i j p, ‖F i j p‖ ≤ M i j)
    (hp : ∀ p, MatrixPositive fun i j => F i j p)
    (G : Fin k → Fin k → S → Op H) (h : ∀ i j, FieldRead I (F i j) (G i j)) (s : S) :
    MatrixPositive (fun i j => G i j s) := by
  obtain ⟨a,ha⟩ := fieldSamples (Function.uncurry F) (fun p => ht p.1 p.2)
    (Function.uncurry M) (fun p => hb p.1 p.2)
  intro v
  have hl := fun i j => (h i j).limit (hb i j) (a := a) (ha (i,j)) s (v i) (v j)
  refine ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => hl i j) (.of_forall fun n => ?_)
  exact sampledPositive I (a n) (fun p i j => F i j p) hp s v

end QG.Witness
