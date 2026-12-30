import QG.Scalar.Scattering.LateTime.Groups.LateGrouped

/-! Change of the spatial modulation when the first two slots are
contracted at fixed parent momentum. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

variable {n m : ℕ}

/-- Distinct labels expose two opposite shifts in the contracted
momentum. All remaining groups contribute a constant phase. -/
theorem late_group_daughters (ρ : Fin (m+2) → Fin n) (h : ρ 0 ≠ ρ 1)
    (k : Shell (m+1)) :
    ∃ (q : Space3 × Space3) (r : ℝ), ∀ p : Space3,
      lateGrouped ρ (fastTreeDaughters k p) (ρ 0) = q.1 + p ∧
      ∀ t, lateGroupPhase ρ t (fastTreeDaughters k p) =
        cis (-t*r) * cis (-t*(‖q.1+p‖ + ‖q.2+p‖)) := by
  let X (p : Space3) := lateGrouped ρ (fastTreeDaughters k p)
  let A := ρ 0
  let B := ρ 1
  have hAB : A ≠ B := h
  have he (p : Space3) (i : Fin n) :
      X p i = X 0 i + (if A = i then p else 0) - (if B = i then p else 0) := by
    let z := Fin.tail (Fin.tail ρ)
    have hρ : ρ = Fin.cons A (Fin.cons B z) := by
      simp only [z,show B = Fin.tail ρ 0 from rfl,Fin.cons_self_tail,show A = ρ 0 from rfl]
    dsimp only [X]
    rw [hρ]
    simp only [fastTreeDaughters,lateGrouped_cons,sub_zero,ite_self]
    split_ifs <;> abel
  have hA (p) : X p A = X 0 A + p := by simp [he p A,hAB.symm]
  have hB (p) : X p B = X 0 B - p := by simp [he p B,hAB]
  let I := (Finset.univ.erase A).erase B
  let r := ∑ i ∈ I, ‖X 0 i‖
  refine ⟨(X 0 A, -X 0 B),r,fun p => ⟨hA p,fun t => ?_⟩⟩
  have hs : ∑ i, ‖X p i‖ = r + (‖X 0 A + p‖ + ‖-X 0 B + p‖) := by
    have hsum : ∑ i ∈ I, ‖X p i‖ = r := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h₁ := (Finset.mem_erase.mp hi).1
      have h₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [he,ite_eq_right h₂.symm,ite_eq_right h₁.symm]
      simp only [add_zero,sub_zero]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ A),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hAB.symm,Finset.mem_univ B⟩),
      hsum,hA,hB,show -X 0 B + p = -(X 0 B - p) by abel,norm_neg]
    ring
  change cis (-t * ∑ i, ‖X p i‖) = _
  rw [hs,mul_add]
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- A split carries its incident phase exactly. -/
theorem late_group_split_mode (K : FastTreeKernel) (ρ : Fin (m+1) → Fin n)
    (u : Sector (m+1)) (t : ℝ) :
    fastTreeSplit K (lateGroupMode ρ u t) =
      lateGroupMode (Fin.cons (ρ 0) ρ) (fastTreeSplit K u) t := by
  funext k i
  simp only [fastTreeSplit,lateGroupMode,lateGroupPhase,lateGrouped_split,Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _

/-- For a contraction inside one group the common phase may be taken
outside the relative integral. -/
theorem late_group_join_mode (K : FastTreeKernel) (ρ : Fin (m+2) → Fin n)
    (h : ρ 0 = ρ 1) (u : Sector (m+2)) (t : ℝ) :
    fastTreeJoin K (lateGroupMode ρ u t) =
      lateGroupMode (Fin.tail ρ) (fastTreeJoin K u) t := by
  funext k i
  simp only [fastTreeJoin,lateGroupMode,lateGroupPhase,lateGrouped_join ρ h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p => mul_left_comm _ _ _)

end QG.Scalar.Scattering
