import QG.Scalar.Laboratory.Dials.LabLowWaitTransport
import Mathlib.Analysis.Calculus.MeanValue

/-! Pointwise comparison of the native moved wait with the centered clock. -/

noncomputable section
open Set NormedSpace
namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Canonical.Timing ContinuousLinearMap

open private labCircle_rescale_selfAdjoint from QG.Scalar.Laboratory.Dials.LabCircleComparison
open private labConj_selfAdjoint from QG.Scalar.Laboratory.Dials.LabLowWaitTransport

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} {A : OscFrame w ι}
  {j : ℕ} {ε : ℝ}

theorem labLowWait_norm (U : Canonical.Timing.StockBand A j ε) (X : Forty) (a : ℝ) (v : x.H.E) :
    ‖lowWait U X a v‖ = ‖v‖ := by
  let V := moved x U.B (physicalS j) X
  let K := V * U.d * V.adjoint
  let t := -(a / physicalS j * U.B.ζ (gram X))
  have hK : IsSelfAdjoint K := labConj_selfAdjoint U.symmetry.1
  have he : lowWait U X a v = faceClippedUnitary K hK t v := by
    rw [faceClippedUnitary_apply, faceClippedEvolution]
    change exp ((-Complex.I * (a / physicalS j * U.B.ζ (gram X) : ℝ)) • K) v =
      exp (t • (Complex.I • K)) v
    congr 2
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    simp only [t, Complex.ofReal_neg, neg_mul]
    ring
  rw [he, LinearIsometryEquiv.norm_map]

/-- Both orders of clock dates use the same constant, on the original
self-adjoint generator and the same input. -/
theorem labAutonomousClock_lipschitz {d : Op x.H} (hD : IsSelfAdjoint d)
    (a b : ℝ) (v : x.H.E) :
    ‖faceClippedUnitary d hD b v - faceClippedUnitary d hD a v‖ ≤ ‖d‖ * ‖v‖ * |b-a| := by
  let u (s : ℝ) := faceClippedUnitary d hD s v
  have hDeriv (s : ℝ) : HasDerivAt u (Complex.I • d (u s)) s :=
    faceClippedUnitary_deriv d hD v s
  have hbound (s : ℝ) : ‖Complex.I • d (u s)‖ ≤ ‖d‖ * ‖v‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, ← (faceClippedUnitary d hD s).norm_map v]
    exact d.le_opNorm _
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := (univ : Set ℝ))
    (fun s _ => (hDeriv s).hasDerivWithinAt) (fun s _ => hbound s) convex_univ
    (mem_univ a) (mem_univ b)
  simpa only [u, Real.norm_eq_abs] using h

/-- Through the actual low wait, preparation and frame motion are paid
on the same columns. Shape error uses signed elapsed time. -/
theorem labLowWait_comparison (U : Canonical.Timing.StockBand A j ε) (X : Forty) (a : ℝ)
    (v init target : x.H.E) :
    let V := moved x U.B (physicalS j) X
    let K := (-(physicalS j)⁻¹ : ℝ) • U.d
    let z := faceClippedUnitary K (labCircle_rescale_selfAdjoint U.symmetry.1 _) a v
    ‖lowWait U X a init - target‖ ≤ ‖init - V v‖ +
      ‖K‖ * ‖v‖ * |a * (U.B.ζ (gram X) - 1)| + ‖V z - z‖ + ‖z - target‖ := by
  let V := moved x U.B (physicalS j) X
  let K := (-(physicalS j)⁻¹ : ℝ) • U.d
  let hK : IsSelfAdjoint K := labCircle_rescale_selfAdjoint U.symmetry.1 _
  let z := faceClippedUnitary K hK a v
  let y := faceClippedUnitary K hK (a * U.B.ζ (gram X)) v
  have hV (w : x.H.E) : ‖V w‖ = ‖w‖ :=
    (V.norm_map_iff_adjoint_comp_self.mpr (labMoved_adjoint_mul U.B (physicalS j) X)) w
  have he : lowWait U X a (V v) = V y := labLowWait_eq_moved U X a v
  have hPrep : ‖lowWait U X a init - V y‖ = ‖init - V v‖ := by
    rw [← he, ← map_sub, labLowWait_norm]
  have hShape : ‖V y - V z‖ ≤ ‖K‖ * ‖v‖ * |a * (U.B.ζ (gram X) - 1)| := by
    rw [← map_sub, hV, show a * (U.B.ζ (gram X) - 1) = a * U.B.ζ (gram X) - a by ring]
    exact labAutonomousClock_lipschitz hK _ _ v
  calc
    _ ≤ ‖lowWait U X a init - V y‖ + ‖V y - target‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖init - V v‖ + (‖V y - V z‖ + (‖V z - z‖ + ‖z - target‖)) := by
      rw [hPrep]
      exact add_le_add_right ((norm_sub_le_norm_sub_add_norm_sub (V y) (V z) target).trans
        (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub (V z) z target) _)) _
    _ ≤ _ := by
      simp only [add_assoc]
      exact add_le_add_right (add_le_add_left hShape _) _

end QG.Scalar.Laboratory
