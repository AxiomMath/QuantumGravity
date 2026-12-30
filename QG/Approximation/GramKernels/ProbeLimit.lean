import QG.Approximation.GramKernels.FullPairingStage
import QG.Approximation.GramKernels.MovingScalars

/-! Follow one matrix entry along arbitrary moving words. Only finitely many scripts occur. The labels themselves may vary with every index. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel

variable {α : Type} {U : Ultrafilter α} {G : α → FormPair} {F : FormPair}
    {a b : α → Label} {x y : Label} {c : ℂ} {K : Set Label} {w : α → List Pulse} {m : ℕ}

structure PairLimit (U : Ultrafilter α) (K : Set Label) (G : α → FormPair) (F : FormPair)
    (a b : α → Label) (x y : Label) (c : ℂ) : Prop where
  sharedLimit : Tendsto (fun i => shared (G i) (a i) (b i)) U (𝓝 (c * shared F x y))
  left : ∀ z : α → Label, (∀ᶠ i in U, z i ∈ K) →
    Together U (fun i => G i (a i) (z i)) (fun i => F x (z i))
  right : ∀ z : α → Label, (∀ᶠ i in U, z i ∈ K) →
    Together U (fun i => G i (z i) (b i)) (fun i => F (z i) y)
  tests : ∀ z t : α → Label, (∀ᶠ i in U, z i ∈ K) → (∀ᶠ i in U, t i ∈ K) →
    Together U (fun i => G i (z i) (t i)) (fun i => F (z i) (t i))

theorem PairLimit.script (h : PairLimit U K G F a b x y c) {ι : Type} [Fintype ι]
    (s : Script ι) (z : α → ι → Label) (hz : ∀ᶠ i in U, ∀ j, z i j ∈ K) :
    Together U (fun i => shared (G i) (a i) (b i) * s.test (readings (G i) (z i) (a i) (b i)))
      (fun i => c * (shared F x y * s.test (readings F (z i) x y))) := by
  have he : Together U (fun i => readings (G i) (z i) (a i) (b i))
      (fun i => readings F (z i) x y) := by
    simp only [readings]
    apply Together.prod
    · apply Together.pi
      intro j
      have hj := hz.mono fun i hi => hi j
      exact (Together.const _ (2:ℂ)).mul ((h.right _ hj).sub (h.left _ hj))
    exact Together.pi fun j => Together.pi fun l => h.tests _ _
      (hz.mono fun i hi => hi j) (hz.mono fun i hi => hi l)
  have hs : Together U (fun i => shared (G i) (a i) (b i)) (fun _ => c * shared F x y) :=
    ⟨_,h.sharedLimit,tendsto_const_nhds⟩
  simp_rw [← mul_assoc c]
  exact hs.mul (he.map (Script.smooth_test s).continuous)

theorem choice_eventually {X : Type} [Nonempty X] {l : Filter α}
    {p : α → X → Prop} (h : ∀ᶠ i in l, ∃ x, p i x) : ∃ u : α → X, ∀ᶠ i in l, p i (u i) := by
  classical
  let u (i : α) := if e : ∃ x, p i x then e.choose else Classical.arbitrary X
  exact ⟨u,h.mono fun i e => by simp only [u,dite_eq_left e]; exact e.choose_spec⟩

theorem PairLimit.entry (h : PairLimit U K G F a b x y c) (hw : ∀ᶠ i in U, Pack K m (w i)) :
    Together U (fun i => samplePair (G i) (a i) (b i) (w i))
      (fun i => c * samplePair F x y (w i)) := by
  have hp : ∀ᶠ i in U, ∃ n ∈ Iic m, ∃ s ∈ {v : Script (Fin n) | v.length ≤ m},
      ∃ z : Fin n → Label, (∀ j, z j ∈ K) ∧
        samplePair (G i) (a i) (b i) (w i) =
          shared (G i) (a i) (b i) * s.test (readings (G i) z (a i) (b i)) ∧
        samplePair F x y (w i) = shared F x y * s.test (readings F z x y) := by
    filter_upwards [hw] with i hi
    exact ⟨_,hi.1,asScript (w i),(asScript_length _).le.trans hi.1,inputs (w i),
      fun _ => hi.2 _ (List.get_mem ..),rfl,rfl⟩
  obtain ⟨n,_,hn⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_Iic m)).mp hp
  obtain ⟨s,_,hs⟩ := (Ultrafilter.eventually_exists_mem_iff (List.finite_length_le _ m)).mp hn
  obtain ⟨z,hz⟩ := choice_eventually hs
  apply (h.script s z (hz.mono fun _ ha => ha.1)).congr
  · exact hz.mono fun _ ha => ha.2.1.symm
  exact hz.mono fun _ ha => congrArg _ ha.2.2.symm

end QG.Approximation
