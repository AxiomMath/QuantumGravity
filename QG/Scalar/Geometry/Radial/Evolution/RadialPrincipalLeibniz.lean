import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalSpectrum
import QG.Scalar.Geometry.Radial.Evolution.RadialInverseEnergy

/-! No-loss Leibniz remainder after extracting the principal term. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private radial_memLp_mul_of_sup radial_productLists_length from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private radial_diff_word_concat from QG.Scalar.Geometry.Radial.Evolution.RadialReciprocalJets

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

private theorem radial_unsplit_product_sum {E : Type*} [AddMonoid E]
    (l : List Axis) (F : List Axis → E) :
    ((productLists l).map (fun p => if p.1 = [] then F p.2 else 0)).sum = F l := by
  induction l generalizing F with
  | nil => simp [productLists]
  | cons i l ih =>
    simp only [productLists, List.map_append, List.sum_append, List.map_map]
    change ((productLists l).map (fun p => if i :: p.1 = [] then F p.2 else 0)).sum +
      ((productLists l).map (fun p => if p.1 = [] then F (i :: p.2) else 0)).sum = F (i :: l)
    simp only [List.cons_ne_nil, ite_false, List.sum_map_zero, zero_add]
    exact ih (fun a => F (i :: a))

/-- After removing the coefficient times the highest free derivative,
the entire order-six Leibniz difference has order-six cost. Each term
with one derivative on the coefficient pays at most six derivatives
of the original free L² slot, including the displayed principal
derivative. -/
theorem radial_principal_leibniz_remainder {f g : Function3} {B G : ℝ}
    (hf : RadialCoefficientJets B f) (hg : RadialRateJets G g)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (i : Axis) (l : List Axis) (hl : l.length ≤ 6) :
    let e := spatialDerivative (f * partialD g i) l -
      f * spatialDerivative (partialD g i) l
    MemLp e 2 volume ∧ lpNorm e 2 volume ≤ 64 * (B * G) := by
  let v := partialD g i
  let Q := productLists l
  let R (p : List Axis × List Axis) : Function3 :=
    if p.1 = [] then 0 else spatialDerivative f p.1 * spatialDerivative v p.2
  let U (j : Fin Q.length) := R Q[j]
  have hR (p : List Axis × List Axis) (hp : p ∈ Q) :
      MemLp (R p) 2 volume ∧ lpNorm (R p) 2 volume ≤ B * G := by
    by_cases h : p.1 = []
    · rw [show R p = 0 from ite_eq_left h, lpNorm_zero]
      exact ⟨MemLp.zero, mul_nonneg hB hG⟩
    have hPos : 0 < p.1.length := Nat.pos_of_ne_zero (fun he => h (List.length_eq_zero_iff.mp he))
    obtain ⟨h₁, _, hLen⟩ := productLists_spec hp
    have hFit : (p.2 ++ [i]).length ≤ 6 := by simp only [List.length_append, List.length_singleton]; omega
    rw [show R p = spatialDerivative f p.1 * spatialDerivative v p.2 from ite_eq_right h]
    change MemLp (spatialDerivative f p.1 * spatialDerivative (partialD g i) p.2) 2 volume ∧ _
    rw [radial_diff_word_concat]
    obtain ⟨hMem, hNorm⟩ := hg.bound (p.2 ++ [i]) hFit
    exact radial_memLp_mul_of_sup (spatial_smooth hf.smooth p.1 0).continuous hMem hB
      (hf.bound p.1 (h₁.length_le.trans hl)) hNorm
  have he : spatialDerivative (f * v) l - f * spatialDerivative v l = ∑ j, U j := by
    have hv (n : ℕ) := partialD_smooth (hg.smooth (n+1)) i
    rw [show (f * v) = (fun x => f x * v x) from rfl, spatial_product hf.smooth hv]
    funext x
    simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, U]
    rw [← sum_map_eq_finset Q (fun p => R p x)]
    have hSplit : (Q.map (fun p => spatialDerivative f p.1 x * spatialDerivative v p.2 x)).sum =
        (Q.map (fun p => if p.1 = [] then f x * spatialDerivative v p.2 x else 0)).sum +
          (Q.map (fun p => R p x)).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro p _
      by_cases h : p.1 = []
      · simp [R, h, spatialDerivative]
      · simp [R, h]
    change (Q.map (fun p => spatialDerivative f p.1 x * spatialDerivative v p.2 x)).sum -
      f x * spatialDerivative v l x = _
    rw [hSplit, show (Q.map (fun p => if p.1 = [] then f x * spatialDerivative v p.2 x else 0)).sum =
      f x * spatialDerivative v l x from radial_unsplit_product_sum l (fun a => f x * spatialDerivative v a x), add_sub_cancel_left]
  have hU (j : Fin Q.length) := hR Q[j] (List.getElem_mem j.isLt)
  change MemLp (spatialDerivative (f * v) l - f * spatialDerivative v l) 2 volume ∧ _
  rw [he]
  have hMem : MemLp (∑ j, U j) 2 volume := by
    rw [show (∑ j, U j) = (fun x => ∑ j, U j x) from funext fun x => Finset.sum_apply x _ _]
    exact memLp_finsetSum Finset.univ (fun j _ => (hU j).1)
  refine ⟨hMem,
    (lpNorm_sum_le (s := Finset.univ) (fun j _ => (hU j).1) (by norm_num)).trans ?_⟩
  calc
    _ ≤ ∑ _ : Fin Q.length, B * G := Finset.sum_le_sum (fun j _ => (hU j).2)
    _ = (Q.length : ℝ) * (B * G) := by simp
    _ ≤ 64 * (B * G) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB hG)
      change ((productLists l).length : ℝ) ≤ 64
      rw [radial_productLists_length]
      exact_mod_cast (show 2 ^ l.length ≤ 64 from pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hl)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- All three kinds of actual principal coefficient have uniform
ordered spatial sup norms through six on compact continuation dates.
Together with the L² free words this prices the ordinary Leibniz terms
created before commuting the screen. -/
theorem radial_principal_coefficient_jets_on_compact
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      (∀ k, RadialCoefficientJets C ((A.a t).2.2 k)) ∧
      (∀ b j, RadialCoefficientJets C (fun x => radialPrincipalWeight A t x b j)) := by
  obtain ⟨B, hB, hAux⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK 6
  obtain ⟨M, _, _, _, hPlus⟩ := radial_wave_coefficient_jet_spectrum_on_compact A hK (1 / 2)
  obtain ⟨N, _, _, _, hMinus⟩ := radial_wave_coefficient_jet_spectrum_on_compact A hK (-3 / 2)
  let C := max B (max M N)
  have hExtend {D : ℝ} {f : Function3} (h : RadialCoefficientJets D f)
      (hD : D ≤ C) : RadialCoefficientJets C f :=
    ⟨h.smooth, fun l hl x => (h.bound l hl x).trans hD⟩
  refine ⟨C, hB.trans (le_max_left _ _), fun t ht => ⟨fun k => ?_, fun b j => ?_⟩⟩
  · refine ⟨(A.lift t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem (A.a t) (true, some k)) |>.1,
      fun a ha x => ?_⟩
    exact ((hAux t ht (true, some k) a ha).1 x).trans (le_max_left _ _)
  · have hP : RadialCoefficientJets C (fun x => (1 + (A.a t).2.1 x) * conf (A.D t) ‖x‖ ^ 2) := by
      rw [← funext (fun x => (radial_wave_coefficient_physical_readout A t x).1)]
      exact hExtend (hPlus t ht).1 ((le_max_left M N).trans (le_max_right _ _))
    have hN : RadialCoefficientJets C (fun x => (1 + (A.a t).2.1 x) * (conf (A.D t) ‖x‖ ^ 6)⁻¹) := by
      rw [← funext (fun x => (radial_wave_coefficient_physical_readout A t x).2)]
      exact hExtend (hMinus t ht).1 ((le_max_right M N).trans (le_max_right _ _))
    rcases b with b | b <;> cases j <;> first | exact hP | exact hN

end QG.Scalar.Geometry.Dirichlet
