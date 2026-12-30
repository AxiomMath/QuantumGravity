import QG.Approximation.GramKernels.FlagInteraction
import QG.Approximation.GramKernels.FlagSeparation
import QG.Approximation.GramKernels.ProbeLimit

/-! Translate both coherent shifts in a scalar direction. Their limiting mixed word depends on the mark labels only through equality. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel

variable {α : Type} {l : Filter α} {U : Ultrafilter α} {K : Set Label}
    {h : ℝ} {f : α → Test} {n : α → ℕ} {z : α → Label}

theorem shared_expand (G : FormPair) (a b x y : Label) :
    shared G (a+x) (b+y) = shared G a b * shared G x y *
      Complex.exp (G a x + G x a + G b y + G y b - 2*(G a y + G x b)) := by
  simp only [shared,← Complex.exp_add,map_add,LinearMap.add_apply]
  congr 1
  ring

namespace Escape

variable (e : Escape K) {x y : Label} {T : Set Label}

theorem shared_limit (hh : 0 < h) (hx : x ∈ K) (hy : y ∈ K) (p q : FlagPoint) :
    Tendsto (fun i => shared (fullForm h) (x + flag (e.field i) p) (y + flag (e.field i) q))
      atTop (𝓝 ((if p = q then 1 else 0) * shared (fullForm h) x y)) := by
  have hr := e.quiet tendsto_id (z := fun _ => x) (Eventually.of_forall fun _ => hx)
  have hs := e.quiet tendsto_id (z := fun _ => y) (Eventually.of_forall fun _ => hy)
  have hu := ((((hr.right h p).add (hr.left h p)).add (hs.right h q)).add (hs.left h q)).sub
    (((hr.right h q).add (hs.left h p)).const_mul 2)
  have he := ((e.sep_limit hh p q).const_mul (shared (fullForm h) x y)).mul hu.cexp
  simp only [shared_expand]
  simpa only [id_eq,add_zero,mul_zero,sub_zero,Complex.exp_zero,mul_one,
    mul_comm (shared (fullForm h) x y)] using he

theorem limiting_pair (hh : 0 < h) (ht : L2Small T) (hs : T ⊆ K) (hx : x ∈ K) (hy : y ∈ K)
    (hn : Tendsto n U atTop) (p q : FlagPoint) :
    PairLimit U T (fun _ => fullForm h) (fullForm h)
      (fun i => x + flag (e.field (n i)) p) (fun i => y + flag (e.field (n i)) q)
      x y (if p = q then 1 else 0) := by
  refine ⟨(e.shared_limit hh hx hy p q).comp hn,?_,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu⟩ := (CompactInput.const U x).form (ht.input hz) h
    have he := hu.add ((e.quiet hn (z := z) (hz.mono fun _ h => hs h)).left h p)
    exact ⟨u,by simpa only [map_add,LinearMap.add_apply,add_zero] using he,hu⟩
  · intro z hz
    obtain ⟨u,hu⟩ := (ht.input hz).form (CompactInput.const U y) h
    have he := hu.add ((e.quiet hn (z := z) (hz.mono fun _ h => hs h)).right h q)
    exact ⟨u,by simpa only [map_add,add_zero] using he,hu⟩
  intro z w hz hw
  obtain ⟨u,hu⟩ := (ht.input hz).form (ht.input hw) h
  exact ⟨u,hu,hu⟩

end Escape
end QG.Approximation
