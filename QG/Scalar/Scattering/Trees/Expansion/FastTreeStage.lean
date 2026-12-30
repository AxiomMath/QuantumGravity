import QG.Scalar.Scattering.Trees.Expansion.FastTreeEvent
import QG.Scalar.Scattering.Trees.Expansion.FastTreeOutputChart

/-! A prefix of a branch in which every operation gains one tensor.
There are two scalar lines before the join and none afterwards.
The integrand retains the order of the daughters and the clock cut. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

structure FastTreeStage (c : Constants) (D : RareGapCut) (r t : ℕ → ℝ) (U : ℕ → Sector 2)
    (n : ℕ) (b : Bool) {m : ℕ} (i : Spins m) (v : ℕ → Shell m → ℂ) where
  N : ℕ
  H : List FastTreeEvent
  s : Spins 7
  l : Fin m → Fin 7
  S : Finset (Fin 7)
  d : Fin 7
  C : Finset (Fin 7)
  f : ℕ → Shell m → Space3 → ℂ
  trace : FastTreeTrace N (Finset.univ.image l) S (H.map FastTreeEvent.node)
  size : 2*N = 3*n + m + 2
  length : H.length = n
  initial : 2 ≤ N
  inj : Function.Injective l
  slots : s ∘ l = i
  zero : s 0 = sc
  one : s 1 = sc
  even : ∀ e ∈ H, e.Even s
  scalar : ∀ k, l k ∈ S ↔ i k = sc
  count : S.card + n = m
  rank : m = n ∨ m = n+2
  early : b = false → C = ∅
  mark : ∀ e ∈ H, e.node.fst < e.node.parent →
    m = n ∧ (d = e.node.fst ∨ d = e.node.snd)
  before : m ≠ n → ∀ j k p, f j k p = v j k
  after : m = n → ∀ j k, v j k = ∫ p, f j k p
  eval : ∀ j g, fastTreeConserves H g →
    f j (g ∘ l) (g d) =
      (H.map fun e => e.value c D j s g).prod *
      cis (-((t j - r j) * ∑ i ∈ C, ‖g i‖)) *
      labTimedSector (r j) (U j) (g ∘ fastTreeStart) (s ∘ fastTreeStart)

namespace FastTreeStage

variable {c : Constants} {D : RareGapCut} {r t : ℕ → ℝ} {U : ℕ → Sector 2}
    {n m : ℕ} {b : Bool} {i : Spins m} {v : ℕ → Shell m → ℂ}
    (T : FastTreeStage c D r t U n b i v)

theorem born (k : Fin m) : (T.l k).val < T.N :=
  T.trace.born.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- Changing the spins of unused edges preserves the prefix. -/
theorem extend (s' : Spins 7) (hs : ∀ k : Fin 7, k.val < T.N → s' k = T.s k) :
    s' ∘ T.l = i ∧ s' 0 = sc ∧ s' 1 = sc ∧ (∀ e ∈ T.H, e.Even s') ∧
    ∀ j g, fastTreeConserves T.H g →
      T.f j (g ∘ T.l) (g T.d) =
        (T.H.map fun e => e.value c D j s' g).prod *
        cis (-((t j - r j) * ∑ i ∈ T.C, ‖g i‖)) *
        labTimedSector (r j) (U j) (g ∘ fastTreeStart) (s' ∘ fastTreeStart) := by
  have h₀ := hs 0 (lt_of_lt_of_le (by decide : (0 : Fin 7).val < 2) T.initial)
  have h₁ := hs 1 (lt_of_lt_of_le (by decide : (1 : Fin 7).val < 2) T.initial)
  have hstart : s' ∘ fastTreeStart = T.s ∘ fastTreeStart := by
    funext k
    fin_cases k
    · exact h₀
    · exact h₁
  have hold (e) (he : e ∈ T.H) :=
    T.trace.born.2.1 e.node (List.mem_map.mpr ⟨e,he,rfl⟩)
  refine ⟨funext fun k => (hs _ (T.born k)).trans (congrFun T.slots k),
    h₀.trans T.zero,h₁.trans T.one,?_,?_⟩
  · intro e he
    obtain ⟨hx,hy,hp⟩ := hold e he
    unfold FastTreeEvent.Even
    rw [hs _ hx,hs _ hy,hs _ hp]
    exact T.even e he
  · intro j g hg
    rw [T.eval j g hg,hstart]
    have hmap : T.H.map (fun e => e.value c D j s' g) =
        T.H.map (fun e => e.value c D j T.s g) := by
      apply List.map_congr_left
      intro e he
      obtain ⟨hx,hy,hp⟩ := hold e he
      have hx' : e.first.val < T.N := by unfold FastTreeEvent.first; split <;> assumption
      have hy' : e.second.val < T.N := by unfold FastTreeEvent.second; split <;> assumption
      simp only [FastTreeEvent.value,hs _ hx',hs _ hy',hs _ hp]
    rw [hmap]

end FastTreeStage

end QG.Scalar.Scattering
