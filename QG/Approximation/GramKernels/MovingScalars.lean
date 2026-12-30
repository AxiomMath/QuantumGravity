import QG.Approximation.GramKernels.Snapshot

/-! Extract uniform estimates by testing arbitrary moving inputs along ultrafilters. All scalar convergence below is ordinary metric convergence. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel

variable {α β X Y : Type} {l : Filter α} {U : Ultrafilter α} {s : Set β} {ε : ℝ}

theorem eventual_ultra {p : α → Prop}
    (h : ∀ U : Ultrafilter α, ↑U ≤ l → ∀ᶠ a in U, p a) : ∀ᶠ a in l, p a := by
  change {a | p a} ∈ l
  exact le_principal_iff.mp (le_iff_ultrafilter.mpr fun U hU => le_principal_iff.mpr (h U hU))

theorem uniform_ultra {p : α → β → Prop}
    (h : ∀ U : Ultrafilter (α × β), Tendsto Prod.fst (U : Filter (α × β)) l →
      (∀ᶠ a : α × β in U, a.2 ∈ s) → ∀ᶠ a : α × β in U, p a.1 a.2) :
    ∀ᶠ i in l, ∀ b ∈ s, p i b := by
  apply (eventually_prod_principal_iff (p := Function.uncurry p)).mp
  apply eventual_ultra
  intro U hU
  exact h U (tendsto_fst.mono_left hU)
    ((tendsto_snd.mono_left hU).eventually (eventually_mem_set.mpr (mem_principal_self s)))

theorem ultra_limit [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {x : α → X}
    (hx : ∀ᶠ a in U, x a ∈ K) : ∃ z, Tendsto x U (𝓝 z) := by
  obtain ⟨z,_,hz⟩ := hK.ultrafilter_le_nhds' (U.map x) hx
  exact ⟨z,hz⟩

def Together [TopologicalSpace X] (l : Filter α) (f g : α → X) :=
  ∃ z, Tendsto f l (𝓝 z) ∧ Tendsto g l (𝓝 z)

namespace Together

variable [TopologicalSpace X] [TopologicalSpace Y] {f g : α → X} {r t : α → Y}

theorem const (l : Filter α) (x : X) : Together l (fun _ => x) (fun _ => x) :=
  ⟨x,tendsto_const_nhds,tendsto_const_nhds⟩

theorem congr {f' g' : α → X} (h : Together l f g) (hu : f =ᶠ[l] f') (hv : g =ᶠ[l] g') :
    Together l f' g' := by
  obtain ⟨z,hz,hz'⟩ := h
  exact ⟨z,hz.congr' hu,hz'.congr' hv⟩

theorem map (h : Together l f g) {F : X → Y} (hc : Continuous F) :
    Together l (fun a => F (f a)) (fun a => F (g a)) := by
  obtain ⟨z,hz,hz'⟩ := h
  exact ⟨F z,(hc.tendsto z).comp hz,(hc.tendsto z).comp hz'⟩

theorem prod (h : Together l f g) (h' : Together l r t) :
    Together l (fun a => (f a,r a)) (fun a => (g a,t a)) := by
  obtain ⟨x,hx,hx'⟩ := h
  obtain ⟨y,hy,hy'⟩ := h'
  exact ⟨(x,y),hx.prodMk_nhds hy,hx'.prodMk_nhds hy'⟩

theorem pi {f g : α → β → X} (h : ∀ i, Together l (fun a => f a i) (fun a => g a i)) :
    Together l f g := by
  choose z hz hz' using h
  exact ⟨z,tendsto_pi_nhds.mpr hz,tendsto_pi_nhds.mpr hz'⟩

theorem sum [Fintype β] [AddCommMonoid X] [ContinuousAdd X] {f g : β → α → X}
    (h : ∀ i, Together l (f i) (g i)) : Together l (fun a => ∑ i, f i a) (fun a => ∑ i, g i a) := by
  choose z hz hz' using h
  exact ⟨_,tendsto_finsetSum _ (fun i _ => hz i),tendsto_finsetSum _ (fun i _ => hz' i)⟩

theorem mul [Mul X] [ContinuousMul X] {u v : α → X} (h : Together l f g)
    (h' : Together l u v) : Together l (fun a => f a * u a) (fun a => g a * v a) :=
  (h.prod h').map (continuous_fst.mul continuous_snd)

theorem sub [Sub X] [ContinuousSub X] {u v : α → X} (h : Together l f g)
    (h' : Together l u v) : Together l (fun a => f a - u a) (fun a => g a - v a) :=
  (h.prod h').map (continuous_fst.sub continuous_snd)

theorem add [Add X] [ContinuousAdd X] {u v : α → X} (h : Together l f g)
    (h' : Together l u v) : Together l (fun a => f a + u a) (fun a => g a + v a) :=
  (h.prod h').map (continuous_fst.add continuous_snd)

end Together

theorem Together.close [PseudoMetricSpace X] {f g : α → X} (h : Together l f g)
    (he : 0 < ε) : ∀ᶠ a in l, dist (f a) (g a) ≤ ε := by
  obtain ⟨z,hz,hz'⟩ := h
  exact (hz.dist hz').eventually_le_const (by rwa [dist_self])

end QG.Approximation
