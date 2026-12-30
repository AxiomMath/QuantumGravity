import QG.Scalar.Fields.Returns.Closing.LargeReturnMoments

/-! The vacuum contraction recursion for ordered field products. -/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace QG.Scalar.Dynamics.Radiation

variable {ι : Type*}

/-- Sum over the pairings of a list. At each step pair the first entry
with one of the remaining entries. Entries retain their original order
and repeated labels count separately. -/
def wickSum (cov : ι → ι → ℂ) (l : List ι) : ℂ :=
  match l with
  | [] => 1
  | i :: rest => ∑ j : Fin rest.length, cov i rest[j.val] * wickSum cov (rest.eraseIdx j.val)
termination_by l.length
decreasing_by
  have hn := List.length_eraseIdx_add_one j.isLt
  simp only [List.length_cons]
  omega

theorem wickSum_odd {cov : ι → ι → ℂ} (l : List ι) (hOdd : Odd l.length) :
    wickSum cov l = 0 := by
  cases hList : l with
  | nil => simp [hList] at hOdd
  | cons i rest =>
    rw [hList] at hOdd
    rw [wickSum]
    apply Finset.sum_eq_zero
    intro j _
    have hn := List.length_eraseIdx_add_one j.isLt
    have ho : Odd (rest.eraseIdx j.val).length := by
      obtain ⟨k,hk⟩ := hOdd
      have hk' : rest.length + 1 = 2*k + 1 := by simpa only [List.length_cons, two_mul] using hk
      refine ⟨k-1, ?_⟩
      omega
    rw [wickSum_odd _ ho,mul_zero]
termination_by l.length
decreasing_by
  have _hn := List.length_eraseIdx_add_one j.isLt
  rw [hList]
  simp only [List.length_cons]
  omega

theorem wickSum_tendsto {α : Type*} {l : Filter α} {cov : α → ι → ι → ℂ} {cov₀ : ι → ι → ℂ}
    (h : ∀ i j, Tendsto (fun n => cov n i j) l (𝓝 (cov₀ i j))) (xs : List ι) :
    Tendsto (fun n => wickSum (cov n) xs) l (𝓝 (wickSum cov₀ xs)) := by
  cases xs with
  | nil => simpa only [wickSum] using tendsto_const_nhds
  | cons i rest =>
    simp only [wickSum]
    apply tendsto_finsetSum
    intro j _
    exact (h i rest[j.val]).mul (wickSum_tendsto h _)
termination_by xs.length
decreasing_by
  have hn := List.length_eraseIdx_add_one j.isLt
  simp only [List.length_cons]
  omega

end QG.Scalar.Dynamics.Radiation
