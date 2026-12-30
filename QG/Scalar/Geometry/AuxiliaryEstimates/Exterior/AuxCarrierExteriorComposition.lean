import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorJetNorm

/-! Tame bounds for analytic coefficient jets on the harmonic carrier. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem exterior_partition_sum {m : ℕ} (c : OrderedFinpartition m) :
    ∑ i, c.partSize i = m := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one,Nat.cast_id] using
    c.sum_sigma_eq_sum (fun _ => (1 : ℕ))

/-- Every positive-order derivative of a composition uses one high
derivative of the inner map. All remaining factors have order at most
half the total order. -/
theorem exterior_iteratedFDeriv_comp_tame {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : F → G} {x : E}
    {m : ℕ} (hm : 0 < m) (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x))
    {A B H : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (hOuter : ∀ k ≤ m, ‖iteratedFDeriv ℝ k g (f x)‖ ≤ A)
    (hLow : ∀ k, 0 < k → k ≤ (m + 2) / 2 → k ≤ m → ‖iteratedFDeriv ℝ k f x‖ ≤ B)
    (hHigh : ∀ k, 0 < k → k ≤ m → ‖iteratedFDeriv ℝ k f x‖ ≤ H) :
    ‖iteratedFDeriv ℝ m (g ∘ f) x‖ ≤ (Fintype.card (OrderedFinpartition m) : ℝ) * (A * B^m * H) := by
  classical
  rw [iteratedFDeriv_comp hg hf le_rfl,FormalMultilinearSeries.taylorComp]
  have hr : 0 ≤ B := zero_le_one.trans hB
  have hTerm (c : OrderedFinpartition m) :
      ‖(ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) c‖ ≤
        A * B^m * H := by
    have hSum := exterior_partition_sum c
    have hPair (i j : Fin c.length) (hij : i ≠ j) : c.partSize i + c.partSize j ≤ m := by
      have hIn : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩
      exact (add_le_add_right (Finset.single_le_sum (f := c.partSize)
        (fun _ _ => Nat.zero_le _) hIn) _).trans_eq
        ((Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans hSum)
    have hSelect : ∃ j : Fin c.length, ∀ i, i ≠ j → c.partSize i ≤ (m + 2) / 2 := by
      by_cases h : ∃ j, (m + 2) / 2 < c.partSize j
      · obtain ⟨j,hj⟩ := h
        refine ⟨j,fun i hij => ?_⟩
        have hs := hPair i j hij
        omega
      · refine ⟨c.index ⟨0,hm⟩,fun i _ => ?_⟩
        exact le_of_not_gt fun hi => h ⟨i,hi⟩
    obtain ⟨j,hj⟩ := hSelect
    have hProd : (∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖) ≤ H * B^m := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hErase : (∏ i ∈ Finset.univ.erase j, ‖iteratedFDeriv ℝ (c.partSize i) f x‖) ≤ B^m := by
        calc
          _ ≤ ∏ _i ∈ Finset.univ.erase j, B :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi =>
              hLow _ (c.partSize_pos i) (hj i (Finset.mem_erase.mp hi).1) (c.partSize_le i))
          _ ≤ _ := by
            rw [Finset.prod_const]
            exact pow_le_pow_right₀ hB ((Finset.card_erase_le.trans
              (by rw [Finset.card_univ,Fintype.card_fin])).trans c.length_le)
      exact mul_le_mul (hHigh _ (c.partSize_pos j) (c.partSize_le j)) hErase (by positivity) hH
    unfold FormalMultilinearSeries.compAlongOrderedFinpartition
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    change ‖iteratedFDeriv ℝ c.length g (f x)‖ *
      (∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖) ≤ _
    calc
      _ ≤ A * (H * B^m) := mul_le_mul (hOuter _ c.length_le) hProd (by positivity) hA
      _ = _ := by ring
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hTerm c).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]))

end QG.Scalar.Geometry.AuxiliaryPrice
