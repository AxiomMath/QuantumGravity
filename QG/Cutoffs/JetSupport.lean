import QG.Cutoffs.RadialScale
import QG.Oscillator.EntryBounds

/-! The matrix of an arbitrary integer jet is supported in its
occupation band. The bound is independent of the list ordering. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
    (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

private theorem wordOutside (l : List (Variable n)) (i j : Occupation n)
    (h : ¬ Shift l.length i j) : coreEntry hh U (polyWord hbar l) i j = 0 := by
  induction l generalizing i with
  | nil =>
    have he : i ≠ j := by rintro rfl; exact h (Shift.refl _ _)
    rw [show polyWord hbar [] = (1 : CoreOp n) from rfl,coreEntry_one,ite_eq_right he]
  | cons v l ih =>
    have hz (m : Occupation n) (hm : Shift 1 m i) : coreEntry hh U (polyWord hbar l) m j = 0 := by
      apply ih
      intro hs
      exact h (by rw [List.length_cons,add_comm]; exact hm.symm.trans hs)
    have h₁ := hz _ (Shift.down i (direction v))
    have h₂ := hz _ (Shift.up i (direction v))
    unfold coreEntry at *
    rw [show polyWord hbar (v :: l) = polyOp hbar v * polyWord hbar l from rfl,
      Module.End.mul_apply, ← core_symmetric hh U, letter_on_unitPoly hh U]
    simp only [map_add,map_smul,inner_add_left,inner_smul_left,h₁,h₂,mul_zero,add_zero]

theorem quantOutside (q : SymbolPoly n) (d : ℕ) (hq : ∀ a ∈ q, a.2.length ≤ d)
    (i j : Occupation n) (h : ¬ Shift d i j) : coreEntry hh U (polyQuant hbar q) i j = 0 := by
  induction q with
  | nil => simp [polyQuant,coreEntry]
  | cons a q ih =>
    have hs := hq a (List.mem_cons_self)
    have ht := ih (fun b hb => hq b (List.mem_cons_of_mem _ hb))
    rw [show polyQuant hbar (a :: q) = (a.1 : ℂ) • polyOrder hbar a.2 + polyQuant hbar q from rfl,
      coreEntry_add, ht, add_zero, coreEntry_smul, polyOrder, coreEntry_smul, coreEntry_sum]
    rw [Finset.sum_eq_zero, mul_zero, mul_zero]
    intro σ _
    apply wordOutside
    rw [List.length_ofFn]
    exact fun h' => h (h'.mono hs)

variable {hh U} {P : Expansion n}

theorem RadialTests.logSteps (R : RadialTests hh U P) {b : Series} {k : ℕ} {w : Wall} {L : ℝ}
    (h : LogProfile (R.scaled b k w) L) : LogSteps (R.axis b k w) L := by
  intro m i
  rw [axis,axis,level_add_step]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (coord_le_shiftLevel m i))
    (abs_nonneg _)).trans (h.increment _)

end QG.Cutoffs
