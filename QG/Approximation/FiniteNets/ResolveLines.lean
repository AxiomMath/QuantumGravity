import QG.Approximation.FiniteNets.SplitLines
import QG.Approximation.FiniteNets.SpanNet

/-! Resolve any totally bounded set by one orthonormal list in the prescribed cells. -/

noncomputable section
open Filter Set Submodule
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {α : Type} {F : α → Submodule ℝ H.E} {u : H.E}
    {a : α} {X : Set H.E} {t : ℝ}

theorem SplitLines.resolve (h : SplitLines F)
    (hd : Dense (span ℂ (⋃ i, (F i : Set H.E)) : Set H.E))
    (hu : u ∈ F a) (hn : ‖u‖ = 1) (ht : 0 < t) (hX : TotallyBounded X) :
    ∃ (k : ℕ) (b : Fin k) (s : Fin k → α) (v : Fin k → H.E), s b = a ∧ v b = u ∧
      Orthonormal ℂ v ∧ (∀ i, v i ∈ F (s i)) ∧ Aims v t X := by
  obtain ⟨U,hU,hnear⟩ := dense_span_net hd hX (half_pos ht)
  let f (i : Fin U.card) := (U.equivFin.symm i).val
  choose g hg using fun i => mem_iUnion.mp (hU (U.equivFin.symm i).property)
  have hfg (i) : f i ∈ F (g i) := hg i
  have hf (i) : Fin.cons (α := fun _ => H.E) u f i ∈ F (Fin.cons (α := fun _ => α) a g i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hu
    simpa only [Fin.cons_succ] using hfg j
  obtain ⟨k,b,s,v,hb,hv,ho,hs,hspan⟩ := h.basis hf (by rw [Fin.cons_zero,hn])
  refine ⟨k,b,s,v,hb,hv,ho,hs,span_net_aims hnear ho ?_⟩
  rw [← hspan]
  intro x hx
  obtain ⟨i,hi⟩ := U.equivFin.symm.surjective ⟨x,hx⟩
  exact subset_span ⟨i.succ,by rw [Fin.cons_succ]; exact congrArg Subtype.val hi⟩

end QG.Approximation
