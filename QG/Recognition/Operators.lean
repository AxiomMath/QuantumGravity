import QG.Recognition.Functional
import QG.Recognition.Charges

/-! The unitary of fixed-kernel uniqueness transports the full spectral
calculus. For unbounded operators we compare both directions on the graph. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H K : Hilbert} {X : Type} [MeasurableSpace X] {f : X → ℂ}

theorem graphCuts (B : Spectral H X) (hf : Measurable f) (v w : H.E) :
    Graph (B.mult f) v w ↔ Tendsto (fun n => B.bounded (cut f n) v) atTop (𝓝 w) := by
  rw [canonicalMult B hf, (fromSpectral B).limitIff]
  simp only [canonicalBounded B (cutBB hf _)]

variable {B : Spectral H X} {L : Spectral K X} {U : Unitary H K}

theorem transferBounded (h : ∀ v, L.law (U v) = B.law v) (hf : IsBoundedBorel f) (v : H.E) :
    L.bounded f (U v) = U (B.bounded f v) := by
  have he : L.bounded f = carry U (B.bounded f) := by
    refine operatorDiag fun x => ?_
    obtain ⟨y, rfl⟩ := U.surjective x
    rw [carryAt, U.inner_map_map, boundedDiag _ hf, boundedDiag _ hf, h]
  rw [he, carryAt]

theorem transferGraph (h : ∀ v, L.law (U v) = B.law v) (hf : Measurable f) (v w : H.E) :
    Graph (B.mult f) v w ↔ Graph (L.mult f) (U v) (U w) := by
  rw [graphCuts B hf, graphCuts L hf]
  simp only [transferBounded h (cutBB hf _)]
  constructor
  · exact fun hl => (U.continuous.tendsto _).comp hl
  intro hl
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
    (U.symm.continuous.tendsto _).comp hl

variable {hbar : ℝ} {C D : Continuum hbar} {W : Unitary C.H D.H}

theorem energyTransport (h : Intertwines C D W) (v : C.H.E) :
    D.D.energy.law (W v) = C.D.energy.law v := by
  let := C.D.energy.finite v
  let := D.D.energy.finite (W v)
  apply Measure.ext_of_charFun
  ext t
  rw [energyLaw, energyLaw, ← h.2.1, W.inner_map_map]

theorem fieldTransport (h : Intertwines C D W) (z : Label) (v : C.H.E) :
    (D.D.field z).law (W v) = (C.D.field z).law v := by
  let := (C.D.field z).finite v
  let := (D.D.field z).finite (W v)
  apply Measure.ext_of_charFun
  ext t
  rw [fieldLaw, fieldLaw, ← h.2.1, W.inner_map_map]

theorem chargeTransport (h : Intertwines C D W) (he : C.extended = D.extended) (v : C.H.E) :
    D.charge.law (W v) = C.charge.law v := by
  let := C.charge.finite v
  let := D.charge.finite (W v)
  apply charDetermines C.D.S.hbar_pos
  intro a
  rw [← boundedDiag _ (charBB _ _), ← boundedDiag _ (charBB _ _),
    ← D.translates, ← C.translates, ← h.2.2 he, W.inner_map_map]

theorem generatorTransport (h : Intertwines C D W) (v w : C.H.E) :
    (Graph C.D.energy.operator v w ↔ Graph D.D.energy.operator (W v) (W w)) ∧
    (∀ z, Graph (C.D.field z).operator v w ↔ Graph (D.D.field z).operator (W v) (W w)) ∧
    (C.extended = D.extended → ∀ i,
      Graph (C.momentum i) v w ↔ Graph (D.momentum i) (W v) (W w)) :=
  ⟨transferGraph (energyTransport h) freqMeas v w,
    fun z => transferGraph (fieldTransport h z) freqMeas v w,
    fun he i => transferGraph (chargeTransport h he)
      (show Measurable (fun p : Four => (p.2 i : ℂ)) by fun_prop) v w⟩

end QG.Recognition
