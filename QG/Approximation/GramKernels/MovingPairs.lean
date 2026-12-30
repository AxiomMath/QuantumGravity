import QG.Approximation.GramKernels.MovingSites

/-! Apply the moving-label limits to each coherent matrix coefficient. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel


variable {α : Type} {U : Ultrafilter α} {h : ℝ} {P : WeightedAxes}
    {K : Set Label} {j k : ℕ} {L : LabelLists} {ε : ℝ}

variable {p : α → BoxSite j}

theorem site_fixed (P : WeightedAxes) (hp : Tendsto (depth ∘ p) U atTop)
    (h : ℝ) (a b : Label) :
    Tendsto (fun i => localForm P h (p i) a b) U (𝓝 (fullForm h a b)) := by
  obtain ⟨z,ha,hb⟩ := moving_form P hp h (CompactInput.const U a) (CompactInput.const U b)
  rwa [tendsto_nhds_unique hb tendsto_const_nhds] at ha

theorem site_limit (P : WeightedAxes) (hp : Tendsto (depth ∘ p) U atTop) (ht : L2Small K)
    (h : ℝ) (a b : Label) :
    PairLimit U K (fun i => localForm P h (p i)) (fullForm h) (fun _ => a) (fun _ => b) a b 1 := by
  refine ⟨?_,fun z hz => moving_form P hp h (CompactInput.const U a) (ht.input hz),
    fun z hz => moving_form P hp h (ht.input hz) (CompactInput.const U b),
    fun x y hx hy => moving_form P hp h (ht.input hx) (ht.input hy)⟩
  rw [one_mul]
  exact (((site_fixed P hp h a a).add (site_fixed P hp h b b)).sub
    ((site_fixed P hp h a b).const_mul 2)).cexp

end QG.Approximation
