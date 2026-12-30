import QG.Approximation.GramKernels.MovingPairs
import QG.Approximation.GramKernels.CoherentRecipe

/-! Uniform realization of the scalar tests by the shaped resolution on every sufficiently large rectangle. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel


variable {α : Type} {U : Ultrafilter α} {h : ℝ} {P : WeightedAxes}
    {K : Set Label} {j k : ℕ} {L : LabelLists} {ε : ℝ}

namespace Recipe

variable (P : WeightedAxes) (h : ℝ) (R : Recipe k) (d : Levels k)

theorem site_response {p : α → BoxSite j} (hp : Tendsto (depth ∘ p) U atTop)
    (ht : L2Small K) (i t) {w : α → List Pulse} {m : ℕ} (hw : ∀ᶠ a in U, Pack K m (w a)) :
    Together U (fun a => R.response d (localForm P h (p a)) i t (w a))
      (fun a => R.response d (fullForm h) i t (w a)) := by
  unfold response
  apply Together.sum
  intro x
  apply Together.sum
  intro y
  apply Together.mul (Together.const _ _)
  simpa only [one_mul] using
    (site_limit P hp ht h (R.shift i x) (R.shift t y)).entry hw

theorem site_uniform (ht : L2Small (L.pool j)) (he : 0 < ε) :
    ∃ N : ℕ, ∀ B : Counts, N ≤ min B.g B.s → ∀ θ : Box j j,
    ∀ i t u w, L.tested j u → L.tested j w →
      dist (R.response d (localForm P h (B,θ)) i t (foldPair u w))
        (R.response d (fullForm h) i t (foldPair u w)) ≤ ε := by
  have hall : ∀ᶠ a in comap (depth (j := j)) atTop, ∀ i t,
      ∀ w, Pack (L.signedPool j) (j+j) w →
        dist (R.response d (localForm P h a) i t w) (R.response d (fullForm h) i t w) ≤ ε := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro t
    exact uniform_ultra (s := {w | Pack (L.signedPool j) (j+j) w}) fun U hn hw =>
      (R.site_response P h d (tendsto_comap_iff.mp hn) ht.signed i t (w := Prod.snd) hw).close he
  rw [eventually_comap,eventually_atTop] at hall
  obtain ⟨N,hN⟩ := hall
  exact ⟨N,fun B hb θ i t u w hu hw =>
    hN _ hb (B,θ) rfl i t _ (LabelLists.fold_pack hu hw)⟩

end Recipe
end QG.Approximation
