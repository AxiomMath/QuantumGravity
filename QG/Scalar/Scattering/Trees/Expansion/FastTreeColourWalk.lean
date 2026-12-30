import QG.Scalar.Scattering.Trees.Expansion.FastTreeColour
import QG.Scalar.Scattering.Trees.Expansion.FastTreeDown
import QG.Scalar.Scattering.Trees.Expansion.FastTreeWave

/-! The bounded chronological colour coefficients act by finite ordered walks. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private fastTreeColour_blockAdjoint from QG.Scalar.Scattering.Trees.Expansion.FastTreeColour

variable {ι : Type} {n d : ℕ} {c : Constants} {D : RareGapCut}
    {x : Realized c} {S : Sectors x.H} {u : ℕ → ι → Sector n} {v : ℕ → ι → x.H.E}
    {V : FastTreeVertex} {β : ℂ} {B : ℕ → Op x.H}

private theorem fastTreeColourWalk_other {m l : ℕ} (hm : m ≠ l)
    (hv : ∀ j a, orderedCount S l (v j a) = v j a) :
    FastTreeWalk c D u d (fun j a => S.wave m (v j a)) := by
  apply (FastTreeWalk.wave_zero S m).congr
  intro j a
  have h := orderedCount_wave_other S hm (v j a)
  rw [hv j a] at h
  exact (Fields.wave_zero S m).trans h.symm

private theorem fastTreeColourWalk_block (hF : x.F = S.fock c.hbar)
    (hB : ∀ j, V.Realizes S c (lateShear c).cut D j β (B j))
    (h : ∀ m, FastTreeWalk c D u d (fun j a => S.wave m (v j a))) (K m : ℕ) :
    FastTreeWalk c D u (d+1) (fun j a => S.wave m (fastTreeColourBlock S K (B j) (v j a))) := by
  simp only [fastTreeColourBlock, sum_apply, add_apply]
  apply FastTreeWalk.wave_sum
  intro l _
  have hUp : FastTreeWalk c D u (d+1)
      (fun j a => S.wave m (datedGapBlock S l (B j) (v j a))) := by
    by_cases hm : m = l+2
    · subst m
      exact (((h (l+1)).split V).symm.smul
        ((Real.sqrt ((l+2).choose 2 : ℝ) : ℂ) * (Real.sqrt (l+1 : ℝ) : ℂ) * β)).congr
        fun j a => ((hB j).up hF l (v j a)).symm
    · apply fastTreeColourWalk_other hm
      intro j a
      rw [Nat.add_comm l 2]
      exact orderedBlock_output S 2 1 (B j) l (v j a)
  have hDown : FastTreeWalk c D u (d+1)
      (fun j a => S.wave m ((datedGapBlock S l (B j)).adjoint (v j a))) := by
    by_cases hm : m = l+1
    · subst m
      exact (((h (l+2)).join V).symm.smul
        (conj ((Real.sqrt ((l+2).choose 2 : ℝ) : ℂ) * (Real.sqrt (l+1 : ℝ) : ℂ) * β))).congr
        fun j a => ((hB j).down hF (V.regular c (lateShear c) D j) l (v j a)).symm
    · apply fastTreeColourWalk_other hm
      intro j a
      rw [fastTreeColour_blockAdjoint, Nat.add_comm l 1]
      exact orderedBlock_output S 1 2 (B j).adjoint l (v j a)
  exact hUp.wave_add hDown

/-- A bounded colour coefficient contributes one cubic step per power, at every output occupation. -/
theorem FastTreeWalk.colour (hF : x.F = S.fock c.hbar)
    (hB : ∀ j, V.Realizes S c (lateShear c).cut D j β (B j))
    (h : ∀ m, FastTreeWalk c D u d (fun j a => S.wave m (v j a))) (K k m : ℕ) :
    FastTreeWalk c D u (d+k) (fun j a => S.wave m (fastTreeColourTerm c S K k (B j) (v j a))) := by
  have hPow (k m : ℕ) : FastTreeWalk c D u (d+k)
      (fun j a => S.wave m ((fastTreeColourBlock S K (B j) ^ k) (v j a))) := by
    induction k generalizing m with
    | zero => simpa only [Nat.add_zero, pow_zero, one_apply_eq_self] using h m
    | succ k ih =>
      simpa only [Nat.add_succ, pow_succ', mul_apply_eq_comp] using
        fastTreeColourWalk_block hF hB ih K m
  unfold fastTreeColourTerm
  simpa only [smul_apply] using (hPow k m).wave_smul
    (((((-1 : ℝ) / c.hbar : ℝ) : ℂ) * Complex.I)^k / (k.factorial : ℂ))

end QG.Scalar.Scattering
