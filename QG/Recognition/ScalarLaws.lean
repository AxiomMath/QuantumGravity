import QG.Recognition.Weights

/-! Restrictions, squared weights and zero sets for the actual resolutions. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {X : Type} [MeasurableSpace X] {H : Hilbert} {v w : H.E}
    {f g : X → ℂ} {s : Set X} (B : Spectral H X)

theorem evalCongr (hf : MemLp f 2 (B.law v)) (hg : MemLp g 2 (B.law v))
    (he : f =ᵐ[B.law v] g) : (fromSpectral B).eval f v = (fromSpectral B).eval g v := by
  have he' : sqRep (B.law v) f = sqRep (B.law v) g :=
    Lp.ext ((sqCoe hf).trans (he.trans (sqCoe hg).symm))
  exact congrArg ((fromSpectral B).repr v).iso he'

theorem boundedCongr (hf : IsBoundedBorel f) (hg : IsBoundedBorel g)
    (he : f =ᵐ[B.law v] g) : B.bounded f v = B.bounded g v := by
  let := B.finite v
  rw [boundedEval B hf, boundedEval B hg]
  exact evalCongr B (bbLp _ hf) (bbLp _ hg) he

theorem projLaw (hs : MeasurableSet s) (v : H.E) :
    B.law (B.P s v) = (B.law v).restrict s := by
  let := B.finite v
  let := B.finite (B.P s v)
  apply finiteMeasureExt
  intro t ht
  rw [B.mass _ _ ht, measureReal_def, Measure.restrict_apply ht]
  exact (show ‖(B.P t * B.P s) v‖ ^ 2 = (B.law v).real (t ∩ s) by
    rw [B.mass _ _ (ht.inter hs), B.inter _ _ ht hs])

theorem graphZero (hf : Measurable f) :
    Graph (B.mult f) v 0 ↔ f =ᵐ[B.law v] 0 := by
  rw [graphSpectral B hf]
  constructor
  · rintro ⟨hm, he⟩
    have hn : sqRep (B.law v) f = 0 := by
      let h : Represents (fromSpectral B).action v (B.law v) := (fromSpectral B).repr v
      exact h.iso.injective (he.trans (map_zero h.iso).symm)
    have hc := sqCoe hm
    rw [hn] at hc
    exact hc.symm.trans (Lp.coeFn_zero _ _ _)
  · intro he
    have hm := (memLp_congr_ae he).mpr (MemLp.zero (p := 2))
    refine ⟨hm, (evalCongr B hm MemLp.zero he).trans ?_⟩
    simp [PVM.eval, Represents.vec]

theorem boundedLaw (hf : IsBoundedBorel f) (v : H.E) :
    B.law (B.bounded f v) = weight (B.law v) f := by
  let := B.finite v
  let := B.finite (B.bounded f v)
  let := weightFinite (bbLp (B.law v) hf)
  apply finiteMeasureExt
  intro s hs
  have he : B.P s (B.bounded f v) = B.bounded (s.indicator f) v := by
    have hi : ind s * f = s.indicator f := by
      ext x
      by_cases h : x ∈ s <;> simp [ind, h]
    rw [← boundedInd B hs, boundedMul B (indBB hs) hf, hi]
  rw [B.mass _ _ hs, he, weightReal (bbLp _ hf) hs, boundedEval B (bbInd hs hf),
    ← integral_indicator hs]
  apply (((fromSpectral B).repr v).norm (bbLp (B.law v) (bbInd hs hf))).trans
  apply integral_congr_ae
  exact ae_of_all _ fun x => by by_cases h : x ∈ s <;> simp [h]

theorem projectionFixed (hs : MeasurableSet s) (he : ∀ᵐ x ∂B.law v, x ∈ s) : B.P s v = v := by
  rw [← boundedInd B hs]
  apply (boundedCongr B (indBB hs) bbOne _).trans (boundedOne B v)
  filter_upwards [he] with x hx using Set.indicator_of_mem hx _

end QG.Recognition
