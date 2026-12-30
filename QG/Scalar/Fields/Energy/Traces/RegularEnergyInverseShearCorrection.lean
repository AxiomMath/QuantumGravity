import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-! The local complementary-variation term in the Volume IV scalar
correction, before translation integration and quantization. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff

namespace QG.Scalar.Fields

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The symbol retains the derivative in the complementary high-band
direction at the mesh point. -/
def regularEnergyCorrectionLocalJet (U : X → ℝ) (P Pplus : X →L[ℝ] X) (z : X) : ℝ :=
  U (P z) + fderiv ℝ U (P z) ((Pplus - P) z)

/-- The derivative has the full (P^+) on the first-order term. The
remaining term is the Hessian with one complementary leg. -/
theorem regularEnergyCorrectionLocalJet_hasFDerivAt
    (U : X → ℝ) (P Pplus : X →L[ℝ] X) (z : X) (hU : ContDiffAt ℝ 2 U (P z)) :
    HasFDerivAt (regularEnergyCorrectionLocalJet U P Pplus)
      ((fderiv ℝ U (P z)).comp Pplus +
        ((fderiv ℝ (fderiv ℝ U) (P z)).comp P).flip ((Pplus - P) z)) z := by
  have h₁ := ((hU.differentiableAt (by decide)).hasFDerivAt).comp z P.hasFDerivAt
  have h₂ := (((hU.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt).comp z P.hasFDerivAt
  have h := h₁.add (h₂.clm_apply (Pplus - P).hasFDerivAt)
  have he :
      (fderiv ℝ U (P z)).comp P + ((fderiv ℝ U (P z)).comp (Pplus - P) +
        ((fderiv ℝ (fderiv ℝ U) (P z)).comp P).flip ((Pplus - P) z)) =
      (fderiv ℝ U (P z)).comp Pplus +
        ((fderiv ℝ (fderiv ℝ U) (P z)).comp P).flip ((Pplus - P) z) := by
    ext v
    simp only [add_apply, comp_apply, flip_apply, sub_apply, map_sub]
    abel
  exact he ▸ h

/-- On a convex chart the complementary term approximates the
high-band symbol in value and in the operator norm of the derivative.
Both errors are controlled by the single complementary coordinate. -/
theorem regularEnergyCorrectionLocalJet_error
    (U : X → ℝ) (P Pplus : X →L[ℝ] X) (z : X) {V : Set X} (hV : Convex ℝ V)
    (hP : P z ∈ V) (hPplus : Pplus z ∈ V)
    (hU : ∀ w ∈ V, ContDiffAt ℝ 2 U w) {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hFirst : ∀ w ∈ V, ‖fderiv ℝ U w‖ ≤ C₁)
    (hSecond : ∀ w ∈ V, ‖fderiv ℝ (fderiv ℝ U) w‖ ≤ C₂) :
    ‖regularEnergyCorrectionLocalJet U P Pplus z - U (Pplus z)‖ ≤
      2 * C₁ * ‖(Pplus - P) z‖ ∧
    ‖fderiv ℝ (regularEnergyCorrectionLocalJet U P Pplus) z -
        fderiv ℝ (U ∘ Pplus) z‖ ≤
      C₂ * (‖Pplus‖ + ‖P‖) * ‖(Pplus - P) z‖ := by
  have hValue := hV.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hU w hw).differentiableAt (by decide)) hFirst hPplus hP
  have hFirstDiff := hV.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => ((hU w hw).fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    hSecond hPplus hP
  have hDistance : ‖P z - Pplus z‖ = ‖(Pplus - P) z‖ := by
    rw [sub_apply, norm_sub_rev]
  rw [hDistance] at hValue hFirstDiff
  constructor
  · unfold regularEnergyCorrectionLocalJet
    rw [add_sub_right_comm]
    calc
      _ ≤ ‖U (P z) - U (Pplus z)‖ + ‖fderiv ℝ U (P z) ((Pplus - P) z)‖ := norm_add_le _ _
      _ ≤ C₁ * ‖(Pplus - P) z‖ + C₁ * ‖(Pplus - P) z‖ :=
        add_le_add hValue (((fderiv ℝ U (P z)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hFirst _ hP) (norm_nonneg _)))
      _ = _ := by ring
  · rw [(regularEnergyCorrectionLocalJet_hasFDerivAt U P Pplus z (hU _ hP)).fderiv,
      (((hU _ hPplus).differentiableAt (by decide)).hasFDerivAt.comp z Pplus.hasFDerivAt).fderiv]
    apply opNorm_le_bound _ (by positivity)
    intro v
    have hEq :
        ((fderiv ℝ U (P z)).comp Pplus +
          ((fderiv ℝ (fderiv ℝ U) (P z)).comp P).flip ((Pplus - P) z) -
          (fderiv ℝ U (Pplus z)).comp Pplus) v =
        (fderiv ℝ U (P z) - fderiv ℝ U (Pplus z)) (Pplus v) +
          (fderiv ℝ (fderiv ℝ U) (P z) (P v)) ((Pplus - P) z) := by
      simp only [add_apply, sub_apply, comp_apply, flip_apply]
      abel
    rw [hEq]
    calc
      _ ≤ ‖(fderiv ℝ U (P z) - fderiv ℝ U (Pplus z)) (Pplus v)‖ +
          ‖(fderiv ℝ (fderiv ℝ U) (P z) (P v)) ((Pplus - P) z)‖ := norm_add_le _ _
      _ ≤ (C₂ * ‖(Pplus - P) z‖) * (‖Pplus‖ * ‖v‖) +
          (C₂ * (‖P‖ * ‖v‖)) * ‖(Pplus - P) z‖ := by
        refine add_le_add ((le_opNorm _ _).trans
          (mul_le_mul hFirstDiff (Pplus.le_opNorm _) (norm_nonneg _) (by positivity))) ?_
        refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (le_opNorm _ _).trans
          (mul_le_mul (hSecond _ hP) (P.le_opNorm _) (norm_nonneg _) hC₂)
      _ = _ := by ring

end QG.Scalar.Fields
