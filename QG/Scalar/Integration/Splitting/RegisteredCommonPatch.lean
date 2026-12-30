import QG.Scalar.Integration.Splitting.RegisteredCommonAction
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs

/-! Patching inverse common actions on uniformly energy-bounded families. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Recognition Scattering Fields Canonical.CellFrame
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

private theorem dyadic_patch_tail {B : ℝ} (hB : 0 < B) (S : ℕ → Set ℝ)
    (hS : S = rareReturn_outerDyadicSlab B ∨ S = rareReturn_outerDyadicBoundaryWindow B)
    (d : ℝ) :
    ∃ N : ℕ, ∀ j ≥ N, Disjoint (S j) (Iic d) := by
  have hLim : Tendsto (rareReturn_outerDyadicBoundary B) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hB
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hLim (max d (5 * d / 4) + 1))
  refine ⟨N + 1, ?_⟩
  rcases hS with rfl | rfl
  · rintro (_ | j) hj
    · omega
    · refine Set.disjoint_left.mpr fun e he hd => ?_
      have h := hN j (by omega)
      have hEd : rareReturn_outerDyadicBoundary B j ≤ d := he.1.trans hd
      linarith [le_max_left d (5 * d / 4)]
  · intro j hj
    refine Set.disjoint_left.mpr fun e he hd => ?_
    have h := hN j (by omega)
    have hEd : 4 * rareReturn_outerDyadicBoundary B j / 5 ≤ d := he.1.trans hd
    linarith [le_max_right d (5 * d / 4)]

/-- On either physical dyadic partition the two installed inverse maps
have common action on a submodule stable under the window projections. The energy ceiling
may depend on the family but is uniform in its time parameter. -/
theorem commonAction_patch_inverse {c : Constants} (x : Realized c) {B : ℝ}
    (hB : 0 < B) (S : ℕ → Set ℝ)
    (hS : S = rareReturn_outerDyadicSlab B ∨ S = rareReturn_outerDyadicBoundaryWindow B)
    (T U : Unitary x.H x.H) (A D : ℕ → Unitary x.H x.H)
    (hOnT : ∀ j v, T (x.F.energy.P (S j) v) = A j (x.F.energy.P (S j) v))
    (hOffT : ∀ v, T (x.F.energy.P (⋃ j, S j)ᶜ v) = x.F.energy.P (⋃ j, S j)ᶜ v)
    (hReduceT : ∀ j v, x.F.energy.P (S j) (A j v) = A j (x.F.energy.P (S j) v))
    (hOnU : ∀ j v, U (x.F.energy.P (S j) v) = D j (x.F.energy.P (S j) v))
    (hOffU : ∀ v, U (x.F.energy.P (⋃ j, S j)ᶜ v) = x.F.energy.P (⋃ j, S j)ᶜ v)
    (hReduceU : ∀ j v, x.F.energy.P (S j) (D j v) = D j (x.F.energy.P (S j) v))
    (out : Bool) (P : Submodule ℂ (ℝ → x.H.E))
    (hEnergy : ∀ u ∈ P, ∃ d : ℝ, ∀ t, boundedEnergy x d (u t))
    (hCuts : ∀ j, ∀ u ∈ P, (fun t => x.F.energy.P (S j) (u t)) ∈ P)
    (hLocal : ∀ j, CommonAction out P (unitaryOp (A j).symm) (unitaryOp (D j).symm)) :
    CommonAction out P (unitaryOp T.symm) (unitaryOp U.symm) := by
  let E := x.F.energy
  let R := (⋃ j, S j)ᶜ
  have ⟨hMeas, hApart⟩ : (∀ j, MeasurableSet (S j)) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) := by
    rcases hS with rfl | rfl
    · exact ⟨(rareReturn_outerDyadicSlab_laws hB).1, (rareReturn_outerDyadicSlab_laws hB).2.1⟩
    · exact ⟨(rareReturn_outerDyadicBoundaryWindow_laws hB).1,
        (rareReturn_outerDyadicBoundaryWindow_laws hB).2.1⟩
  have hWrite (u : ℝ → x.H.E) (hu : u ∈ P) :
      ∃ N : ℕ, (∀ t, E.P R (u t) + ∑ j ∈ Finset.range N, E.P (S j) (u t) = u t) ∧
        ∀ (Q : Unitary x.H x.H) (L : ℕ → Unitary x.H x.H),
        (∀ j v, Q (E.P (S j) v) = L j (E.P (S j) v)) →
        (∀ v, Q (E.P R v) = E.P R v) →
        (∀ j v, E.P (S j) (L j v) = L j (E.P (S j) v)) →
        ∀ t, Q.symm (u t) =
          E.P R (u t) + ∑ j ∈ Finset.range N, (L j).symm (E.P (S j) (u t)) := by
    obtain ⟨d, hd⟩ := hEnergy u hu
    obtain ⟨N, hN⟩ := dyadic_patch_tail hB S hS d
    have hDecomp (t : ℝ) : E.P R (u t) + ∑ j ∈ Finset.range N, E.P (S j) (u t) = u t := by
      have hZero (j : ℕ) (hj : j ∉ Finset.range N) : E.P (S j) (u t) = 0 := by
        have hv : E.P (Iic d) (u t) = u t := hd t
        have hDis := hN j (Nat.le_of_not_gt fun h => hj (Finset.mem_range.mpr h))
        rw [← hv]
        change (E.P (S j) * E.P (Iic d)) (u t) = 0
        have hEmpty : S j ∩ Iic d = ∅ := hDis.eq_bot
        rw [← E.inter _ _ (hMeas j) measurableSet_Iic, hEmpty]
        exact (lawZero E MeasurableSet.empty (u t)).mp measure_empty
      have hSum := (E.add S hMeas hApart (u t)).unique (hasSum_sum_of_ne_finset_zero hZero)
      rw [← hSum, add_comm]
      exact outer_projection_compl E (MeasurableSet.iUnion hMeas) (u t)
    refine ⟨N, hDecomp, fun Q L hOn hOff hReduce t => ?_⟩
    have hInvOn (j : ℕ) (v : x.H.E) : Q.symm (E.P (S j) v) = (L j).symm (E.P (S j) v) := by
      have hInvReduce : E.P (S j) ((L j).symm v) = (L j).symm (E.P (S j) v) := by
        apply (L j).injective
        rw [← hReduce j, (L j).apply_symm_apply, (L j).apply_symm_apply]
      apply Q.injective
      rw [Q.apply_symm_apply, ← hInvReduce, hOn, ← hReduce j, (L j).apply_symm_apply]
    have hInvOff (v : x.H.E) : Q.symm (E.P R v) = E.P R v := by
      apply Q.injective
      rw [Q.apply_symm_apply, hOff]
    calc
      Q.symm (u t) = Q.symm (E.P R (u t) + ∑ j ∈ Finset.range N, E.P (S j) (u t)) :=
        congrArg Q.symm (hDecomp t).symm
      _ = _ := by simp only [map_add, map_sum, hInvOff, hInvOn]
  constructor
  · intro u hu
    obtain ⟨N, hDecomp, hRead⟩ := hWrite u hu
    have hOffMem : (fun t => E.P R (u t)) ∈ P := by
      have hOffEq : (fun t => E.P R (u t)) =
          u - ∑ j ∈ Finset.range N, fun t => E.P (S j) (u t) := by
        funext t
        simpa only [Pi.sub_apply, Finset.sum_apply] using eq_sub_of_add_eq (hDecomp t)
      rw [hOffEq]
      exact P.sub_mem hu (Submodule.sum_mem _ fun j _ => hCuts j u hu)
    have hEq : (fun t => U.symm (u t)) =
        (fun t => E.P R (u t)) + ∑ j ∈ Finset.range N, fun t => (D j).symm (E.P (S j) (u t)) := by
      funext t
      simpa only [Pi.add_apply, Finset.sum_apply] using hRead U D hOnU hOffU hReduceU t
    change (fun t => U.symm (u t)) ∈ fieldClose out P
    rw [hEq]
    exact (fieldClose out P).add_mem (fieldClose_base out hOffMem)
      (Submodule.sum_mem _ fun j _ => (hLocal j).1 _ (hCuts j u hu))
  · intro u hu
    obtain ⟨N, _, hRead⟩ := hWrite u hu
    have hSum := tendsto_finsetSum (Finset.range N) (fun j _ => (hLocal j).2 _ (hCuts j u hu))
    rw [Finset.sum_const_zero] at hSum
    refine hSum.congr fun t => ?_
    change (∑ j ∈ Finset.range N, ((A j).symm (E.P (S j) (u t)) -
      (D j).symm (E.P (S j) (u t)))) = T.symm (u t) - U.symm (u t)
    rw [hRead T A hOnT hOffT hReduceT, hRead U D hOnU hOffU hReduceU, add_sub_add_left_eq_sub,
      Finset.sum_sub_distrib]

end QG.Scalar.Integration.RegisteredSplitting
