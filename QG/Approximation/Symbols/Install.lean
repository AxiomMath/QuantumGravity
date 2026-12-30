import QG.Approximation.Symbols.Affordable
import QG.Approximation.Symbols.Schedule

/-! Temporary finite prefixes and one positive tolerance for an arity update. The later schedule installs the common threshold and wall. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

def startSeries :=
  seriesOfBounds (fun _ => []) (fun _ _ => rfl) (fun _ => 0)
    (by simp [blockPrice]) summable_zero (by simp) (fun _ _ => 4) (fun _ _ => le_rfl)
    (fun d => Real.exp (-((d : ℝ)+2)^2)) (fun _ => ⟨Real.exp_pos _,le_rfl⟩)

def Through (d : ℕ) (β : Series) : Prop :=
  ∀ j, d < j → β.coeff j = []

def remaining (β : Series) := 1 - ∑' j, blockPrice (β.coeff j)

theorem remaining_pos (β : Series) : 0 < remaining β := sub_pos.mpr β.budget

variable {d J : ℕ} {β : Series}

theorem install (hd : 4 ≤ d) (hβ : Through d β) (l : Correction (d+1))
    (hl : blockPrice l < remaining β) :
    ∃ β' : Series, Through (d+1) β' ∧ AgreesThrough d β'.coeff β.coeff ∧
      β'.coeff (d+1) = l := by
  let q := Function.update β.coeff (d+1) l
  let f := fun j => blockPrice (β.coeff j)
  let p := fun j => f j + if j = d+1 then blockPrice l else 0
  have hs : HasSum p ((∑' j, f j) + blockPrice l) :=
    (show Summable f from β.summable).hasSum.add (hasSum_ite_eq (d+1) (blockPrice l))
  have hp : ∑' j, p j < 1 := hs.tsum_eq.trans_lt ((lt_sub_iff_add_lt'.mp hl))
  have he (j : ℕ) (hj : j ≠ d+1) : q j = β.coeff j := Function.update_of_ne hj _ _
  have hq (j : ℕ) (hj : j < 5) : q j = [] := (he j (by omega)).trans (β.protect j hj)
  have hb (j : ℕ) : blockPrice (q j) ≤ p j := by
    by_cases hj : j = d+1
    · subst j
      simp [q,p,f,hβ _ (Nat.lt_succ_self d),blockPrice]
    rw [he j hj]
    simp [p,f,hj]
  refine ⟨seriesOfBounds q hq p hb hs.summable hp β.threshold β.jet β.wall β.confine,
    fun j hj => ?_,fun j hj => he j (by omega),Function.update_self ..⟩
  exact (he j (by omega)).trans (hβ j (by omega))

theorem AgreesThrough.trans {α β γ : ArityBlocks}
    (h : AgreesThrough d α β) (h' : AgreesThrough d β γ) : AgreesThrough d α γ :=
  fun j hj => (h j hj).trans (h' j hj)

theorem AgreesThrough.mono {α β : ArityBlocks} (h : AgreesThrough d α β) (hJ : J ≤ d) :
    AgreesThrough J α β :=
  fun j hj => h j (hj.trans hJ)

end QG.Approximation
