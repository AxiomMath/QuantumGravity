import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierAccelerationPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressionDefect

/-! A fixed-cutoff derivative bound on the near-flat source chart. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1200000 in
/-- A bounded cutoff state in the small configuration chart has bounded
time derivative in the ambient cylindrical L² norm. The bound depends on the
fixed Fourier cutoff, so it is used for endpoint restart at that cutoff. -/
theorem exists_norm_cylinderCompressedField_le_near_flat {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (Q R : ℝ), 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
        ‖u‖ ≤ R → ‖configurationSources s n a u‖ < δ →
        ‖cylinderMassSource M s (configurationSources s n a u)‖ ≤ 1 / 2 →
        ‖cylinderCompressedField P M s n Q a u‖ ≤ C := by
  obtain ⟨δ,L,hδ,hL,hBound⟩ := exists_carrierOrdinaryWeightedNorm_flatForcing_le P
    (m := 0) (s := s) (by simp)
  refine ⟨δ,hδ,?_⟩
  intro n Q R hR
  let A := ‖cylinderCutToRate s n‖
  let D := ∑ i : Axis, ‖cylinderCutDerivative Q n i‖
  let B := L * (A * (D * R) + (A * R)^2)
  have hA : 0 ≤ A := norm_nonneg (cylinderCutToRate s n)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => norm_nonneg (cylinderCutDerivative Q n i)
  have hB : 0 ≤ B := by positivity
  refine ⟨R + D * R + 3 * B, by positivity, ?_⟩
  intro a u hu hSmall hMass
  have hRate (k : ReducedRate) : ‖sourceRate s n u k‖ ≤ A * R :=
    ((cylinderCutToRate s n).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm u _).trans hu) hA)
  have hCutD (i : Axis) (k : ReducedRate) :
      ‖cylinderCutDerivative Q n i (u (.inr k))‖ ≤ D * R := by
    refine ((cylinderCutDerivative Q n i).le_opNorm _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hD)
    · exact Finset.single_le_sum (f := fun j => ‖cylinderCutDerivative Q n j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    · exact (norm_le_pi_norm u _).trans hu
  have hRateD (i : Axis) (k : ReducedRate) : ‖sourceRateDerivative s n Q u i k‖ ≤ A * (D * R) :=
    ((cylinderCutToRate s n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCutD i k) hA)
  have hAccel (j : ReducedComponent) :
      ‖accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)‖ ≤ B := by
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    have h := (hBound n Q a u j (A * R) (A * (D * R)) (by positivity) (by positivity)
      hSmall hRate hRateD).1
    change eLpNorm (cylinderWeightedMode 0 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B at h
    have hEq : cylinderWeightedMode 0 (fun l k => f (l,k)) = ⇑f := by
      funext p
      simp [cylinderWeightedMode]
    rw [hEq, ← Lp.enorm_def, ← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp h
  have hCut (v : CylinderL2) : ‖cylinderCut n v‖ ≤ ‖v‖ :=
    ((cylinderCut n).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (cylinderCut_norm n) (norm_nonneg _)).trans_eq (one_mul _))
  have hC : 0 ≤ R + D * R + 3 * B := by positivity
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro k
  rcases k with j | ⟨b,j⟩
  · change ‖u (.inr (0,j))‖ ≤ R + D * R + 3 * B
    exact ((norm_le_pi_norm u _).trans hu).trans (by nlinarith [mul_nonneg hD hR])
  · induction b using Fin.cases with
    | succ i =>
      change ‖cylinderCutDerivative Q n i (u (.inr (0,j)))‖ ≤ R + D * R + 3 * B
      exact (hCutD i (0,j)).trans (by nlinarith [mul_nonneg hD hR])
    | zero =>
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let w := cylinderCompressedField P M s n Q a u (.inr (0,j))
      have hDiff : ‖w - cylinderCut n f‖ ≤ ‖f - cylinderCut n f‖ := by
        have h := norm_cylinderCompressed_acceleration_defect_le P M s n Q a u j hMass
        exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
      have h₁ : ‖cylinderCut n f‖ ≤ B := (hCut f).trans (hAccel j)
      have h₂ : ‖f - cylinderCut n f‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add (hAccel j) h₁)
      calc
        ‖w‖ = ‖cylinderCut n f + (w - cylinderCut n f)‖ := congrArg norm (by abel)
        _ ≤ ‖cylinderCut n f‖ + ‖w - cylinderCut n f‖ := norm_add_le _ _
        _ ≤ B + (B + B) := add_le_add h₁ (hDiff.trans h₂)
        _ ≤ R + D * R + 3 * B := by nlinarith

end QG.Scalar.Geometry.AuxiliaryPrice
