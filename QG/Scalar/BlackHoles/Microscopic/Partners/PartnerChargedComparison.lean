import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSpectatorNorm
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! A common charge decomposition transfers uniform finite contact bounds
to the entire Hilbert sum of physical spectators. -/

noncomputable section

open Filter
open scoped Classical BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private abbrev SlotSum (ι E : Type*) [NormedAddCommGroup E] := lp (fun _ : ι => E) 2

private theorem norm_sq_sum_of_charge (charge : ι → κ) (u : κ → SlotSum ι E)
    (S : Finset κ) (hu : ∀ p ∈ S, ∀ i, charge i ≠ p → u p i = 0) :
    ‖∑ p ∈ S, u p‖ ^ 2 = ∑ p ∈ S, ‖u p‖ ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hs (q : κ) (hq : q ∈ S) := hu q (Finset.mem_insert_of_mem hq)
    have horth : ⟪u p, ∑ q ∈ S, u q⟫_ℂ = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro q hq
      rw [lp.inner_eq_tsum]
      refine (tsum_congr (g := fun _ : ι => (0 : ℂ)) (fun i => ?_)).trans tsum_zero
      by_cases hi : charge i = p
      · rw [hs q hq i (hi.trans_ne (fun h => hp (h ▸ hq))), inner_zero_right]
      · rw [hu p (Finset.mem_insert_self _ _) i hi, inner_zero_left]
    rw [Finset.sum_insert hp, Finset.sum_insert hp, ← ih hs]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

omit [InnerProductSpace ℂ E] in
private theorem sum_single_read (S : Finset ι) (u : ι → E) (i : ι) :
    (∑ j ∈ S, lp.single (E := fun _ : ι => E) 2 j (u j)) i = if i ∈ S then u i else 0 := by
  classical
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem i hi, lp.single_apply_self]
    exact fun j _ hj => lp.single_apply_ne _ _ _ (Ne.symm hj)
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj => lp.single_apply_ne _ _ _ (fun h => hi (h ▸ hj))

private theorem norm_sq_sum_single (S : Finset ι) (u : ι → E) :
    ‖∑ j ∈ S, lp.single (E := fun _ : ι => E) 2 j (u j)‖ ^ 2 = ∑ j ∈ S, ‖u j‖ ^ 2 := by
  classical
  rw [norm_sq_sum_of_charge id _ S (fun p _ i hi => lp.single_apply_ne _ _ _ hi)]
  simp only [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

/-- A uniform comparison on every finite sum in one charge sector
bounds a charge-preserving map on the whole spectator Hilbert sum. -/
theorem chargedOperator_norm_le (charge : ι → κ) (T : SlotSum ι E →L[ℂ] SlotSum ι E)
    {R : ℝ} (hR : 0 ≤ R)
    (hcharge : ∀ (i j : ι) (v : E), charge i ≠ charge j → T (lp.single 2 j v) i = 0)
    (hbound : ∀ (p : κ) (S : Finset ι) (v : ι → E), (∀ j ∈ S, charge j = p) →
      ‖T (∑ j ∈ S, lp.single 2 j (v j))‖ ≤ R * ‖∑ j ∈ S, lp.single 2 j (v j)‖) :
    ‖T‖ ≤ R := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro v
  have hsum : Tendsto (fun S : Finset ι => ∑ j ∈ S, lp.single 2 j (v j)) Filter.atTop (nhds v) :=
    lp.hasSum_single ENNReal.ofNat_ne_top v
  apply le_of_tendsto_of_tendsto' ((T.continuous.tendsto v).comp hsum).norm
    (tendsto_const_nhds.mul hsum.norm)
  intro S
  let u (p : κ) : SlotSum ι E := ∑ j ∈ S.filter (fun j => charge j = p), lp.single 2 j (v j)
  have hu : (∑ p ∈ S.image charge, u p) = ∑ j ∈ S, lp.single 2 j (v j) :=
    Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem charge) _
  have hinput (p : κ) (_ : p ∈ S.image charge) (i : ι) (hi : charge i ≠ p) : u p i = 0 := by
    dsimp only [u]
    have hn : i ∉ S.filter (fun j => charge j = p) := fun h => hi (Finset.mem_filter.mp h).2
    rw [sum_single_read, ite_eq_right hn]
  have houtput (p : κ) (_ : p ∈ S.image charge) (i : ι) (hi : charge i ≠ p) :
      T (u p) i = 0 := by
    dsimp only [u]
    rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => hcharge i j (v j) (fun h =>
      hi (h.trans (Finset.mem_filter.mp hj).2))
  change ‖T (∑ j ∈ S, lp.single 2 j (v j))‖ ≤ R * ‖∑ j ∈ S, lp.single 2 j (v j)‖
  rw [← hu, map_sum]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
  rw [mul_pow, norm_sq_sum_of_charge charge _ _ houtput, norm_sq_sum_of_charge charge _ _ hinput,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hbound p _ v (fun j hj => (Finset.mem_filter.mp hj).2)) 2


/-- Compare the finite compressions in their actual coordinates. The
difference vanishes on the unused coordinates at each charge. -/
theorem chargedOperator_norm_le_of_matrices (charge : ι → κ)
    (T : SlotSum ι E →L[ℂ] SlotSum ι E) {R : ℝ} (hR : 0 ≤ R)
    (hblock : ∀ p : κ, ∃ S : Finset ι, ∃ M : Matrix S S ℂ,
      ‖M‖ ≤ R ∧ (∀ i ∈ S, charge i = p) ∧
        ∀ (i j : ι) (v : E), charge j = p →
          T (lp.single 2 j v) i = if hj : j ∈ S then
            if hi : i ∈ S then M ⟨i, hi⟩ ⟨j, hj⟩ • v else 0 else 0) :
    ‖T‖ ≤ R := by
  classical
  apply chargedOperator_norm_le charge T hR
  · intro i j v hij
    obtain ⟨S, M, _, hS, hread⟩ := hblock (charge j)
    have hi : i ∉ S := fun hs => hij (hS i hs)
    by_cases hj : j ∈ S <;> simp [hread i j v rfl, hi, hj]
  · intro p U v hU
    obtain ⟨S, M, hM, hS, hread⟩ := hblock p
    let input (j : ι) := if j ∈ U then v j else 0
    let output (i : ι) : E := if hi : i ∈ S then ∑ j : S, M ⟨i, hi⟩ j • input j.val else 0
    have hreindex :
        T (∑ j ∈ U, lp.single 2 j (v j)) =
          ∑ j : S, T (lp.single 2 j.val (input j.val)) := by
      rw [map_sum, Finset.univ_eq_attach,
        Finset.sum_attach S (fun j => T (lp.single 2 j (input j)))]
      calc
        ∑ j ∈ U, T (lp.single 2 j (v j)) =
          ∑ j ∈ U.filter (· ∈ S), T (lp.single 2 j (v j)) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j hj
            split_ifs with hs
            · rfl
            · apply lp.ext
              funext i
              rw [hread i j (v j) (hU j hj), dite_eq_right hs]
              rfl
        _ = ∑ j ∈ S.filter (· ∈ U), T (lp.single 2 j (v j)) := by
            congr 1
            ext j
            simp [and_comm]
        _ = ∑ j ∈ S, T (lp.single 2 j (input j)) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hu : j ∈ U <;> simp [input, hu]
    have hout :
        T (∑ j ∈ U, lp.single 2 j (v j)) = ∑ i ∈ S, lp.single 2 i (output i) := by
      rw [hreindex]
      apply lp.ext
      funext i
      rw [lp.coeFn_sum, Finset.sum_apply, sum_single_read]
      by_cases hi : i ∈ S
      · simp [output, hi, fun j : S => hread i j.val (input j.val) (hS j.val j.property),
          fun j : S => j.property]
      · simp [hi, fun j : S => hread i j.val (input j.val) (hS j.val j.property),
          fun j : S => j.property]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
    rw [hout, norm_sq_sum_single, mul_pow, norm_sq_sum_single,
      ← Finset.sum_attach S (fun i => ‖output i‖ ^ 2), ← Finset.univ_eq_attach]
    have hv : (∑ j : S, ‖input j.val‖ ^ 2) ≤ ∑ j ∈ U, ‖v j‖ ^ 2 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun j => ‖input j‖ ^ 2)]
      calc
        _ = ∑ j ∈ S.filter (· ∈ U), ‖v j‖ ^ 2 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hu : j ∈ U <;> simp [input, hu]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hj => (Finset.mem_filter.mp hj).2) (fun _ _ _ => sq_nonneg _)
    have houtread (i : S) : output i.val = ∑ j : S, M i j • input j.val :=
      dite_eq_left i.property
    simp_rw [houtread]
    exact
      (partnerSpectator_sum_sq_norm_le_of_le M (fun j => input j.val) hM).trans
        (mul_le_mul_of_nonneg_left hv (sq_nonneg R))

end QG.Scalar.Microscopic
