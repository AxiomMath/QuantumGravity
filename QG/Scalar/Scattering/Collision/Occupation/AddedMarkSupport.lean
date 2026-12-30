import QG.Scalar.Scattering.Collision.Occupation.AddedMarkSlots

/-! The canonical added mark is supported on its own regular conserving
chart, including for arbitrary outgoing labels. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

private theorem minkowski_sub_null (P : Four) (k : Space3) :
    minkowski (P - nullVec k) (P - nullVec k) =
      minkowski P P - 2 * minkowski P (nullVec k) := by
  simp only [minkowski, nullVec, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm k P.2]
  ring

theorem pairTripleBranch_of_markedWindow_ne_zero (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) {p : Shell 2} {q : Shell 3}
    (hp : massShell p) (hq : massShell q) (hcon : total p = total q)
    (hn : markedWindow A c p q 2 ≠ 0) :
    (p, q) ∈ pairTripleBranch := by
  let P := total p
  let m := invariantMass P
  let z := c.vertex * m
  let ρ := markedRho p q 2
  have hm : 0 < m := hp.2
  have hc := markedWindow_cuts A c p q 2 hm hn
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hz₁ : z < 1/2 := hc.ceiling.trans_le hA
  have hρ : ρ < 1/2 := by
    refine hc.softUpper.trans_le ((pow_le_pow_left₀ hz.le hz₁.le 4).trans ?_)
    norm_num
  have hρ' := (div_lt_iff₀ (sq_pos_of_pos hm)).mp hρ
  have hm₂ : m^2 = -minkowski P P := Real.sq_sqrt (Real.sqrt_pos.mp hm).le
  have hQ : P - nullVec (q 2) = nullVec (q 0) + nullVec (q 1) := by
    rw [show P = total q from hcon, total, Fin.sum_univ_three, add_sub_cancel_right]
  have hs : minkowski (P - nullVec (q 2)) (P - nullVec (q 2)) < 0 := by
    rw [minkowski_sub_null]
    change -minkowski P (nullVec (q 2)) < 1/2 * m^2 at hρ'
    nlinarith only [hm₂, hρ']
  have hE : 0 ≤ (P - nullVec (q 2)).1 := by
    rw [hQ]
    simp only [Prod.fst_add, nullVec]
    positivity
  have hN : ‖(P - nullVec (q 2)).2‖ < (P - nullVec (q 2)).1 := by
    rw [minkowski, real_inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (P - nullVec (q 2)).2]
  have hhard : q ∈ tripleHardTimelike := by
    change ‖(total (fun r : Fin 2 => q (r.castAdd 1))).2‖ <
      (total (fun r : Fin 2 => q (r.castAdd 1))).1
    rw [total, Fin.sum_univ_two]
    rwa [hQ] at hN
  exact ⟨future_total_of_massShell hp, hhard, hq.1 2⟩

theorem ae_addedMarkSlot_two_eq_zero_off_branch (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (i : Spins 2) (j : Spins 3) :
    ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranch →
      addedMarkSlot A c z.1 z.2 2 i j = 0 := by
  filter_upwards [(conservingMeasure_spec 2 3).1] with z hz hout
  apply addedMarkSlot_eq_zero_of_window_zero
  by_contra h
  exact hout (pairTripleBranch_of_markedWindow_ne_zero A c hA hz.1 hz.2.1 hz.2.2 h)

theorem ae_addedMarkSlot_eq_zero_off_branch (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranchAt a →
      addedMarkSlot A c z.1 z.2 a i j = 0 := by
  let τ := markedOutputPermutation a
  have he := conservation_permute_preserving (conservingMeasure_spec 2 3) (Equiv.refl (Fin 2)) τ
  filter_upwards [he.quasiMeasurePreserving.ae
    (ae_addedMarkSlot_two_eq_zero_off_branch A c hA i (j ∘ τ))] with z hz hnot
  have h := hz hnot
  change addedMarkSlot A c z.1 (z.2 ∘ τ) 2 i (j ∘ τ) = 0 at h
  rwa [addedMarkSlot_output_permute, show τ 2 = a from markedOutputPermutation_two a] at h

/-- Removing the chart restriction changes no integral of a squared
slot coefficient on a measurable common-total localization. -/
theorem lintegral_addedMarkSlot_full_eq_branch (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    {U : Set (Shell 2 × Shell 3)} :
    (∫⁻ z in U, ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 a i j‖^2) ∂conservingMeasure 2 3) =
      ∫⁻ z in pairTripleBranchAt a ∩ U,
        ENNReal.ofReal (‖addedMarkSlot A c z.1 z.2 a i j‖^2) ∂conservingMeasure 2 3 := by
  have he := conservation_permute_preserving (conservingMeasure_spec 2 3)
    (Equiv.refl (Fin 2)) (markedOutputPermutation a)
  have hbranch : MeasurableSet (pairTripleBranchAt a) :=
    he.measurable isOpen_pairTripleBranch.measurableSet
  rw [← Measure.restrict_restrict hbranch, ← lintegral_indicator hbranch]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_addedMarkSlot_eq_zero_off_branch A c hA a i j)] with z hz
  by_cases h : z ∈ pairTripleBranchAt a
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, hz h]
    simp

end QG.Scalar.Scattering
