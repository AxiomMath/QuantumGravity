import QG.Scalar.Fields.Transfers.MovingHardSpectatorMixedProduct
import QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation

/-! Reversal, conservation and energy transfer for the mixed spectator
cutoff on the original Cartesian sector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering
open private hardSpectatorTransferMeasure hardSpectatorSignedDensity hardSpectatorAllTransfer
  hardSpectatorAllTransfer_support from QG.Scalar.Fields.Transfers.MovingHardSpectatorProduct
open private hardSpectatorReverse hardSpectatorReverse_preserving hardSpectatorSignedDensity_reversal
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorAdjoint
open private hardMixedTransfer hardMixedAverage_integrable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorMixedProduct
open private hardMomentumEvent hardMomentumEvent_measurable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation

variable {a l : ℕ}

private theorem hardMixedTransfer_neg (H : Finset (Fin (a+1))) (r : ℝ) (q : Shell l) :
    hardMixedTransfer H r (hardSpectatorReverse l q) = -hardMixedTransfer H r q := by
  have hq : hardSpectatorAllTransfer r (hardSpectatorReverse l q) = -hardSpectatorAllTransfer r q := by
    funext i
    exact smul_neg _ _
  rw [hardMixedTransfer, hardMixedTransfer, hq]
  generalize hardSpectatorAllTransfer r q = p
  funext i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin (a+1) ⊕ Fin l ≃ Fin ((a+1)+l)).surjective i
  cases i with
  | inl i =>
    by_cases hi : i ∈ H <;>
      simp [hardMixedDisplacement, hardMixedActiveDisplacement, hi, Finset.sum_neg_distrib]
  | inr i => simp [hardMixedDisplacement]

private theorem hardMixedTranslate_inner {j : ℕ} (d : Shell j) (u v : Lp ℂ 2 (dm j)) :
    ⟪hardMixedTranslate d u, v⟫_ℂ = ⟪u, hardMixedTranslate (-d) v⟫_ℂ := by
  have h : hardMixedTranslate d (hardMixedTranslate (-d) v) = v := by
    apply Lp.ext
    filter_upwards [hardMixedTranslate_ae d (hardMixedTranslate (-d) v),
      (hardMixedShift_preserving d).quasiMeasurePreserving.ae (hardMixedTranslate_ae (-d) v)]
      with z hz hv
    rw [hz, Function.comp_apply, hv, Function.comp_apply]
    simp [hardMixedShift]
  simpa only [h] using (hardMixedTranslate d).inner_map_map u (hardMixedTranslate (-d) v)

/-- The complete mixed position cutoff is self-adjoint, through
simultaneous reversal of only the actual spectator transfers. -/
theorem hardMixedSeparatedProduct_selfAdjoint (H : Finset (Fin (a+1))) (r : ℝ) :
    IsSelfAdjoint (hardMixedSeparatedProduct (l := l) H r) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, hardMixedSeparatedProduct_apply,
    hardMixedSeparatedProduct_apply, ← inner_conj_symm,
    ← integral_inner (hardMixedAverage_integrable H r v), ← integral_conj,
    ← integral_inner (hardMixedAverage_integrable H r u)]
  conv_rhs => rw [← (hardSpectatorReverse_preserving l).integral_comp
    (hardSpectatorReverse l).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have hw : (∏ j, hardSpectatorSignedDensity r ((hardSpectatorReverse l q) j)) =
      conj (∏ j, hardSpectatorSignedDensity r (q j)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => hardSpectatorSignedDensity_reversal r (q j)
  dsimp only
  rw [inner_smul_right, map_mul, hw, hardMixedTransfer_neg, inner_smul_right, ← inner_conj_symm,
    hardMixedTranslate_inner, Complex.conj_conj]

private theorem hardMixedDisplacement_normSum (H : Finset (Fin (a+1))) (hH : H.Nonempty)
    (q : Shell l) : ∑ i, ‖hardMixedDisplacement H q i‖ ≤ 2 * ∑ j, ‖q j‖ := by
  have hc : (0 : ℝ) < H.card := by exact_mod_cast hH.card_pos
  have hAct : (∑ i : Fin (a+1), ‖hardMixedActiveDisplacement H q i‖) = ‖∑ j, q j‖ := by
    classical
    simp only [hardMixedActiveDisplacement, apply_ite (‖·‖), norm_zero,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hardMixedDisplacement, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hAct, two_mul]
  exact add_le_add_left (norm_sum_le Finset.univ q) _

/-- A mixed translation changes energy by at most twice the summed
spectator transfer. Unchanged soft legs contribute zero. -/
theorem hardMixedShift_energy (h : ℝ) (H : Finset (Fin (a+1))) (hH : H.Nonempty)
    (q : Shell l) (p : Modes ((a+1)+l)) :
    |(freeTotal h (hardMixedShift (hardMixedDisplacement H q) p).1).1 -
      (freeTotal h p.1).1| ≤ 2 * |h| * ∑ j, ‖q j‖ := by
  simp only [freeTotal_time, ← Finset.mul_sum, ← mul_sub, abs_mul]
  have hDiff : |(∑ i, ‖(hardMixedShift (hardMixedDisplacement H q) p).1 i‖) -
      ∑ i, ‖p.1 i‖| ≤ ∑ i, ‖hardMixedDisplacement H q i‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    simp [hardMixedShift]
  calc
    _ ≤ |h| * (2 * ∑ j, ‖q j‖) :=
      mul_le_mul_of_nonneg_left (hDiff.trans (hardMixedDisplacement_normSum H hH q)) (abs_nonneg _)
    _ = _ := by ring

/-- Finite energy propagation for the mixed separated cutoff. This support
statement retains the full dyadic scale at the edge of the spectator measure. -/
theorem hardMixedSeparatedProduct_energy (H : Finset (Fin (a+1))) (hH : H.Nonempty)
    {r : ℝ} (hr : 0 < r) (h : ℝ) {S T : Set ℝ} (hT : MeasurableSet T)
    (hSep : ∀ x ∈ T, ∀ y ∈ S, 4 * |h| * l * r ^ (-1/2 : ℝ) < |x-y|)
    {u : HardSpectatorL2 a l}
    (hu : ∀ᵐ p ∂dm ((a+1)+l), (freeTotal h p.1).1 ∉ S → u p = 0) :
    hardModeCut (hT.preimage (((ShellObservable.charge h).measurable ((a+1)+l)).fst.comp measurable_fst))
      (hardMixedSeparatedProduct H r u) = 0 := by
  let M : MeasurableSet {p : Modes ((a+1)+l) | (freeTotal h p.1).1 ∈ T} :=
    hT.preimage (((ShellObservable.charge h).measurable ((a+1)+l)).fst.comp measurable_fst)
  let P := hardModeCut M
  change P (hardMixedSeparatedProduct H r u) = 0
  rw [hardMixedSeparatedProduct_apply, ← P.integral_comp_comm (hardMixedAverage_integrable H r u)]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun q => ?_
  let w : ℂ := ∏ j, hardSpectatorSignedDensity r (q j)
  let v := hardMixedTranslate (hardMixedTransfer H r q) u
  change P (w • v) = 0
  by_cases hw : w = 0
  · simp [hw]
  rw [map_smul]
  suffices P v = 0 by rw [this, smul_zero]
  apply Lp.ext
  filter_upwards [hardModeCut_ae M v, hardMixedTranslate_ae (hardMixedTransfer H r q) u,
    (hardMixedShift_preserving (hardMixedTransfer H r q)).quasiMeasurePreserving.ae hu,
    Lp.coeFn_zero ℂ 2 (dm ((a+1)+l))] with z hz hv hU hzero
  rw [hz, hzero]
  by_cases hzT : z ∈ {p : Modes ((a+1)+l) | (freeTotal h p.1).1 ∈ T}
  · rw [indicator_of_mem hzT]
    change v z = 0
    dsimp only [v]
    rw [hv, Function.comp_apply]
    apply hU
    intro hzS
    have hBound := hardMixedShift_energy h H hH (hardSpectatorAllTransfer r q) z
    have hs : ∑ j : Fin l, ‖hardSpectatorAllTransfer r q j‖ ≤ l * (2 * r ^ (-1/2 : ℝ)) := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l))) fun j _ =>
        hardSpectatorAllTransfer_support hr hw j
    have hBound' := hBound.trans (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * |h| by positivity))
    rw [abs_sub_comm] at hBound'
    have hSep' := hSep _ hzT _ hzS
    exact (not_lt_of_ge (hBound'.trans_eq (by ring))) hSep'
  · simp only [indicator_of_notMem hzT, Pi.zero_apply]

end QG.Scalar.Fields
