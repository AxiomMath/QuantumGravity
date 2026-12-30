import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightPrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalSpectrum
import QG.Scalar.Laboratory.Communication.WorkingSpace.ResetGraph

/-! Square-summable columns on the low occupations extend to the full
enumeration by assigning zero to every nonzero high occupation. -/

noncomputable section
open Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Spectral OccupationSeries

set_option autoImplicit false

variable {ι : Type} {c : Constants} {x : Realized c}

/-- Put the low column at the original full index with zero high input. -/
def zeroExtendColumn {V : Type*} [Zero V] (e : ℕ ≃ ((ι ⊕ Fin 40) → ℕ))
    (v : (ι → ℕ) → V) (i : ℕ) : V :=
  if e i ∘ Sum.inr = 0 then v (e i ∘ Sum.inl) else 0

private def zeroHighIndex (e : ℕ ≃ ((ι ⊕ Fin 40) → ℕ)) : (ι → ℕ) ↪ ℕ where
  toFun b := e.symm (Sum.elim b 0)
  inj' := by
    intro b b' h
    have he := e.symm.injective h
    exact funext fun i => congrFun he (.inl i)

private theorem zeroExtendColumn_tsum {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    (e : ℕ ≃ ((ι ⊕ Fin 40) → ℕ)) (v : (ι → ℕ) → V) :
    (∑' i, zeroExtendColumn e v i) = ∑' b, v b := by
  let k := zeroHighIndex e
  have he : zeroExtendColumn e v = Function.extend k v 0 := by
    funext i
    by_cases hi : e i ∘ Sum.inr = 0
    · have hk : k (e i ∘ Sum.inl) = i := by
        apply e.injective
        change e (e.symm (Sum.elim (e i ∘ Sum.inl) 0)) = e i
        rw [e.apply_symm_apply]
        funext t
        rcases t with t | t
        · rfl
        · exact (congrFun hi t).symm
      rw [zeroExtendColumn, ite_eq_left hi]
      conv_rhs => rw [← hk]
      rw [k.injective.extend_apply]
    · have hk : i ∉ range k := by
        rintro ⟨b, rfl⟩
        apply hi
        change e (e.symm (Sum.elim b 0)) ∘ Sum.inr = 0
        rw [e.apply_symm_apply]
        rfl
      rw [zeroExtendColumn, ite_eq_right hi, Function.extend_apply' (f := k) v 0 i hk]
      rfl
  rw [he, tsum_extend_zero k.injective]

variable [Fintype ι]

private theorem zeroExtendColumn_square_bound (e : ℕ ≃ ((ι ⊕ Fin 40) → ℕ))
    {f : ℕ → ℝ} {C : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ zeroExtendColumn e (fun b => C * decay b) i) :
    (∑' i, ENNReal.ofReal ((f i)^2)) ≤ ENNReal.ofReal (ResetGraph.squareFactor ι * C^2) := by
  have hMajorant : Summable (fun b : ι → ℕ => C^2 * decay b^2) :=
    ResetGraph.decay_sq_summable.mul_left _
  calc
    _ ≤ ∑' i, zeroExtendColumn e (fun b => ENNReal.ofReal (C^2 * decay b^2)) i := by
      apply ENNReal.tsum_le_tsum
      intro i
      have hSq := pow_le_pow_left₀ (h₀ i) (h i) 2
      apply (ENNReal.ofReal_le_ofReal hSq).trans_eq
      by_cases hi : e i ∘ Sum.inr = 0
      · simp only [zeroExtendColumn, ite_eq_left hi, mul_pow]
      · simp [zeroExtendColumn, hi]
    _ = ∑' b : ι → ℕ, ENNReal.ofReal (C^2 * decay b^2) := zeroExtendColumn_tsum e _
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => mul_nonneg (sq_nonneg _) (sq_nonneg (decay b)))
        hMajorant, tsum_mul_left, ResetGraph.squareFactor, mul_comm]

/-- Zero extension retains the square-summed graph budget at every lower
nonnegative power of the ordinary joint energy. -/
theorem zeroExtendColumn_columnGraph (S : Sectors x.H)
    (e : ℕ ≃ ((ι ⊕ Fin 40) → ℕ)) (v : (ι → ℕ) → x.H.E) {m p C : ℝ}
    (hp : p ∈ Icc 0 m) (h : ∀ b, (physicalSpectrum x S).graphBound m (v b) (C * decay b)) :
    ColumnGraph x S p (zeroExtendColumn e v) (ENNReal.ofReal (ResetGraph.squareFactor ι * C^2)) := by
  have hGraph (b : ι → ℕ) : (S.jointEnergy c.hbar 1).graphBound p (x.J.symm (v b)) (C * decay b) := by
    obtain ⟨w, hw, hNorm⟩ := (physicalSpectrum_graphBound_iff x S _ _ _).mp (h b)
    obtain ⟨z, hz, hZ⟩ := powerMono (S.joint_nonnegative c.quantum zero_le_one) hp.2 hw
    exact ⟨z, hz, hZ.trans hNorm⟩
  choose y hy hNorm using hGraph
  refine ⟨zeroExtendColumn e y, fun i => ?_,
    zeroExtendColumn_square_bound e (fun i => norm_nonneg _) (fun i => ?_)⟩
  · by_cases hi : e i ∘ Sum.inr = 0
    · simp only [zeroExtendColumn, ite_eq_left hi]
      exact hy _
    · simp only [zeroExtendColumn, ite_eq_right hi, map_zero]
      exact graphMem.mpr ((S.jointEnergy c.hbar 1).power p).graph.zero_mem
  · by_cases hi : e i ∘ Sum.inr = 0
    · simp only [zeroExtendColumn, ite_eq_left hi]
      exact hNorm _
    · simp [zeroExtendColumn, hi]

end QG.Scalar.Measurements.Laboratory
