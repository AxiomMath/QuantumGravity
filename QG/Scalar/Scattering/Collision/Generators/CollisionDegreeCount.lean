import QG.Scalar.Scattering.Collision.Generators.LiftCoreClosure

/-! A finite range of active arities bounds the occupation increase on the collision core. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private dense_core_coe from QG.Scalar.Scattering.Collision.Generators.LiftCoreClosure

variable {c : Constants} {x : Realized c} {p : Packets x} {M : BlockLaw}

private theorem liftElement_upper_jump_zero (p : Packets x)
    (B : BlockLaw) (J : ℕ) (hB : ∀ r s, r + J < s → B r s = 0) (N M : ℕ)
    {u v : x.H.E} (hu : finiteCount x N u)
    (hv : ∀ n ≤ N + J, x.F.wave n v =ᵐ[volume] 0) :
    liftElement p B M u v = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  by_cases ha : N < a
  · exact lifted_zero_wave p _ _ _ (.inl ((finiteCount_iff N u).mp hu _ (by omega)))
  by_cases hb : b ≤ N + J
  · exact lifted_zero_wave p _ _ _ (.inr (hv _ (by omega)))
  exact lifted_zero_block p _ _ _ _ _ _ (hB _ _ (by omega))

theorem collisionLiftCoreOperator_count_of_upper_jump (hs : SymmetricBlocks M)
    (J : ℕ) (hstep : ∀ r s, r + J < s → M r s = 0)
    (hi : CollisionLiftIntegrable p M)
    (hb : CollisionLiftCountBound p M) {N : ℕ}
    (u : collisionCoreSubmodule x) (hu : finiteCount x N u) :
    finiteCount x (N + J) (collisionLiftCoreOperator hs hi hb u) := by
  let T := collisionLiftCoreOperator hs hi hb
  let y := T u
  let b : ℝ := ((N + J : ℕ) : ℝ)
  let Q := x.F.number.P (Ioi b)
  have hzero : Q y = 0 := by
    apply (dense_core_coe (x := x)).eq_zero_of_inner_right ℂ
    intro v
    let w : collisionCoreSubmodule x := ⟨Q v, numberCutCore_mem b v⟩
    obtain ⟨K, _, _, hw⟩ := w.property
    let L := max N K
    have huL : finiteCount x L u := (finiteCount_iff L _).mpr fun n hn =>
      (finiteCount_iff N _).mp hu n ((le_max_left N K).trans_lt hn)
    have hwL : finiteCount x L w := (finiteCount_iff L _).mpr fun n hn =>
      (finiteCount_iff K _).mp hw n ((le_max_right N K).trans_lt hn)
    have hwlow (n : ℕ) (hn : n ≤ N + J) : x.F.wave n w =ᵐ[volume] 0 := by
      have hn' : ¬ (n : ℝ) ∈ Ioi b := by simpa only [b, Set.mem_Ioi, not_lt, Nat.cast_le] using hn
      change ∀ᵐ k ∂volume, x.F.wave n (Q v) k = (0 : Spins n → ℂ)
      simpa only [Q, hn', ite_false] using x.F.count (Ioi b) measurableSet_Ioi n v
    change ⟪(v : x.H.E), Q y⟫_ℂ = 0
    calc
      _ = ⟪(w : x.H.E), y⟫_ℂ := by
        change ⟪(v : x.H.E), Q y⟫_ℂ = ⟪Q v, y⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_right, (x.F.number.symm _ measurableSet_Ioi).adjoint_eq]
      _ = collisionCoreElement p M u w :=
        collisionLiftCoreOperator_inner _ hi hb _ _
      _ = liftElement p M L u w :=
        collisionCoreElement_eq p _ _ _ huL hwL
      _ = 0 := liftElement_upper_jump_zero p M J hstep N L hu hwlow
  apply (finiteCount_iff (N + J) y).mpr
  intro n hn
  have hn' : (n : ℝ) ∈ Ioi b := by
    change (((N + J : ℕ) : ℝ)) < (n : ℝ)
    exact_mod_cast hn
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hz : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa using S.wave_smul n 0 (0 : x.H.E)
  have hQ : x.F.wave n (Q y) =ᵐ[volume] x.F.wave n y := by
    change ∀ᵐ k ∂volume, x.F.wave n (Q y) k = x.F.wave n y k
    simpa only [Q, hn', ite_true] using x.F.count (Ioi b) measurableSet_Ioi n y
  rw [hzero] at hQ
  exact hQ.symm.trans hz


end QG.Scalar.Scattering
