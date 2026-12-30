import QG.Scalar.Measurements.NullFaces.Flux.FaceProfileDomain
import QG.Scalar.Measurements.NullFaces.Flux.FaceReadSupport
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes
import Mathlib.Analysis.PSeries

/-! Energy admission for the actual normalized angular reads. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical.Null QG.Scalar.Barriers
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Laboratory

local instance : Fintype Species where
  elems := {.odd, .polar, .scalar}
  complete s := by cases s <;> simp

private theorem summable_inverse_degree_four :
    Summable (fun j : ModeIndex => (((j.degree : ℝ)+1)^4)⁻¹) := by
  apply modeEquiv.summable_iff.mp
  refine (summable_sigma_of_nonneg (fun p => ?_)).mpr ⟨?_, Summable.of_finite⟩
  · change 0 ≤ ((((modeEquiv p).degree : ℝ) + 1)^4)⁻¹
    positivity
  intro s
  refine (summable_sigma_of_nonneg (fun p => ?_)).mpr ⟨fun _ => Summable.of_finite, ?_⟩
  · change 0 ≤ ((((modeEquiv ⟨s,p⟩).degree : ℝ) + 1)^4)⁻¹
    positivity
  have hc : Summable fun n : ℕ => 2 * (((n + start s + 1 : ℕ) : ℝ)^3)⁻¹ :=
    ((summable_nat_add_iff (start s + 1)).mpr
      ((Real.summable_nat_pow_inv (p := 3)).mpr (by decide))).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun j => ?_) ?_ hc
  · change 0 ≤ ((((multiplet s n j).degree : ℝ) + 1)^4)⁻¹
    positivity
  intro n
  simp only [Function.comp_apply, modeEquiv, multiplet, Equiv.coe_fn_mk,
    tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  let x := (n : ℝ) + (start s : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  change (2 * ((n : ℝ) + start s) + 1) * (x^4)⁻¹ ≤ 2 * (x^3)⁻¹
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hx _) (pow_pos hx _)]
  calc
    _ ≤ (2*x) * x^3 := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx.le _)
      dsimp [x]
      linarith
    _ = _ := by ring

private theorem summable_weighted_envelope (m : ℕ) (C : ℝ) :
    Summable (fun j : ModeIndex =>
      ((j.degree : ℝ)+1)^m * (C / ((j.degree : ℝ)+1)^(m+2))^2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_inverse_degree_four.mul_left (C^2))
  intro j
  let x : ℝ := (j.degree : ℝ)+1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx0 : 0 < x := by linarith
  change x^m * (C / x^(m+2))^2 ≤ C^2 * (x^4)⁻¹
  rw [← div_eq_mul_inv]
  have he : x^m * (C / x^(m+2))^2 = (C^2 / x^4) / x^m := by
    rw [pow_add, pow_succ, pow_succ]
    field_simp
  rw [he]
  exact div_le_self (by positivity) (one_le_pow₀ hx)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}

/-- Every actual angular read of a patch potential supported in a compact
interior affine annulus is admitted to the canonical energy domain. -/
theorem angularRead_energyDomain_supportedPotential (D : Diamond e b z) (positive : Bool)
    {I : Set ℝ} {O : Disk} {a : Species → Function4} (hI : closure I ⊆ Ioo 0 D.B)
    (ha : supportedPotential I O a) :
    energyDomain positive D.B (angularRead modes D a) := by
  let F := angularRead modes D a
  let K := closure I
  have hK : IsCompact K := (isCompact_Icc : IsCompact (Icc (0 : ℝ) D.B)).of_isClosed_subset
    isClosed_closure (hI.trans Ioo_subset_Icc_self)
  obtain ⟨hsmooth,hzero,hdecay⟩ := faceAngularRead_radialBounds D hI ha
  have hFK (j : ModeIndex) : tsupport (F j) ⊆ K := by
    apply closure_minimal _ isClosed_closure
    intro t ht
    by_contra hc
    exact ht (by simpa only [iteratedDeriv_zero] using hzero j 0 t (fun h => hc (subset_closure h)))
  have hsq (v B : ℝ) (h : ‖v‖ ≤ B) : v^2 ≤ B^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg v) h 2
  have hF : smoothList F (Ioo 0 D.B) := by
    refine ⟨⟨K,hK,hI,hFK⟩, hsmooth, fun n m => ?_⟩
    obtain ⟨C, hC, hbound⟩ := hdecay n (m+2)
    exact faceRadialSum_lt_top hK (fun _ => by positivity) (summable_weighted_envelope m C)
      (fun j t => mul_le_mul_of_nonneg_left (hsq _ _ (hbound j t)) (by positivity))
      (fun j t ht => by rw [hzero j n t (fun h => ht (subset_closure h))]; simp)
  obtain ⟨C₀,hC₀,hval⟩ := hdecay 0 (2+2)
  obtain ⟨C₁,hC₁,hderiv⟩ := hdecay 1 (2+2)
  let M (j : ModeIndex) := (C₀+C₁) / ((j.degree : ℝ)+1)^(2+2)
  have hs2 : Summable fun j => ((j.degree : ℝ)+1)^2 * (M j)^2 :=
    summable_weighted_envelope 2 (C₀+C₁)
  have hs : Summable fun j => (M j)^2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun j => le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg j.degree)))) hs2
  refine faceEnergyDomain_of_uniform hF hK hI hFK hs hs2 ?_ ?_
  · intro j t
    simpa only [iteratedDeriv_zero] using
      (hval j t).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₁) (by positivity))
  · intro j t
    simpa only [iteratedDeriv_one] using
      (hderiv j t).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₀) (by positivity))

end QG.Scalar.Laboratory
