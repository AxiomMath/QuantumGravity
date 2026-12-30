import QG.Scalar.Fields.Newton.Profiles.NewtonBlockForm
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial

/-! Transfer the bounded block form estimates to the uncompressed trial graph. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum)
open private coarseTrialEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private boundedCut_contract complement_upper_cut
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails

set_option autoImplicit false

/-- On the physical compression window the unperturbed form agrees
with the trial graph form. The distance from the coarse joint cut and
the norm of its square perturbation control the errors at the two edges. -/
theorem newton_block_edge {c : Constants} (x : Realized c) {a ζ : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C a ζ) {b : ℝ} (hb : 0 < b) (s : ℝ)
    (R : Op x.H) {ε : ℝ} {v w : x.H.E} :
    let B := D.compression (32 * b)
    let T := coarseTrialEnergy x b B s
    let J := coarseTrialJointCut x hb (D.compression_selfAdjoint (32 * b)) s
    ‖T‖ ≤ 33 * b → ‖(s : ℂ) • (B * B)‖ ≤ Real.exp (-b) → ‖R - J‖ ≤ ε →
    Graph D.operator v w → x.F.energy.P (Iic (32 * b)) v = v →
    (R v = v → (⟪v, w⟫_ℂ).re ≤ (b + (34 * b * ε + Real.exp (-b))) * ‖v‖ ^ 2) ∧
    (R v = 0 → coarseSpatialCut x b v = v →
      (b - (34 * b * ε + Real.exp (-b))) * ‖v‖ ^ 2 ≤ (⟪v, w⟫_ℂ).re) := by
  intro B T J hNorm hSquare hNear hGraph hCut
  let F := x.F.energy.P (Iic (32 * b))
  let Y := (s : ℂ) • (B * B)
  have hFree : Graph x.F.energy.operator v (coarseFreeEnergy x b v) := by
    simpa only [hCut] using coarseFreeEnergy_graph x hb v
  let u : x.F.energy.operator.domain := ⟨v, hFree.choose⟩
  have hOperator : coarseFreeEnergy x b v + D.interaction u = w := by
    have h := hGraph.choose_spec
    change x.F.energy.operator u + D.interaction u = w at h
    rwa [show x.F.energy.operator u = coarseFreeEnergy x b v from hFree.choose_spec] at h
  have hFv : F v = v := hCut
  have hDomain : F v ∈ x.F.energy.operator.domain := by
    rw [hFv]
    exact hFree.choose
  have hB : B v = F (D.interaction u) := by
    have h := D.compression_apply (L := 32 * b) (v := v) hDomain
    have hU : (⟨F v, hDomain⟩ : x.F.energy.operator.domain) = u := Subtype.ext hCut
    rwa [hU] at h
  have hFAdj : F.adjoint = F := (x.F.energy.symm _ measurableSet_Iic).star_eq
  have hForm : (⟪v, T v⟫_ℂ).re = (⟪v, w⟫_ℂ).re + (⟪v, Y v⟫_ℂ).re := by
    change (⟪v, coarseFreeEnergy x b v + B v + Y v⟫_ℂ).re = _
    rw [hB, inner_add_right, inner_add_right, ← F.adjoint_inner_left,
      hFAdj, hFv, ← inner_add_right, hOperator, Complex.add_re]
  have hError : |(⟪v, Y v⟫_ℂ).re| ≤ Real.exp (-b) * ‖v‖ ^ 2 := calc
    _ ≤ ‖⟪v, Y v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖Y v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (Real.exp (-b) * ‖v‖) :=
      mul_le_mul_of_nonneg_left (Y.le_of_opNorm_le hSquare v) (norm_nonneg _)
    _ = _ := by ring
  have hT : IsSelfAdjoint T := coarseTrialEnergy_selfAdjoint x hb
    (D.compression_selfAdjoint (32 * b)) s
  let S := boundedSpectrum T hT
  let P := S.P (Iio b)
  let Q := 1 - P
  have hJ : J = P * coarseSpatialCut x b := rfl
  have hNormQ : ‖Q‖ ≤ 1 := by
    rw [show Q = S.P (Ici b) from complement_upper_cut S b]
    exact boundedCut_contract S measurableSet_Ici
  have hPP : P * P = P := by
    change S.P (Iio b) * S.P (Iio b) = S.P (Iio b)
    rw [← S.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have hQJ : Q * J = 0 := by
    rw [hJ, ← mul_assoc, show Q * P = 0 by
      change (1 - P) * P = 0
      rw [sub_mul, one_mul, hPP, sub_self], zero_mul]
  have hDiff : ‖(R - J) v‖ ≤ ε * ‖v‖ := (R - J).le_of_opNorm_le hNear v
  have hBill (z : x.H.E) (hz : ‖z‖ ≤ ε * ‖v‖) :
      (‖T‖ + b) * ‖z‖ * ‖v‖ ≤ (34 * b * ε) * ‖v‖ ^ 2 := calc
    _ ≤ (34 * b) * ‖z‖ * ‖v‖ := by
      have hPrice : ‖T‖ + b ≤ 34 * b := by linarith only [hNorm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)) (norm_nonneg _)
    _ ≤ (34 * b) * (ε * ‖v‖) * ‖v‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz (by positivity)) (norm_nonneg _)
    _ = _ := by ring
  obtain ⟨hLower, hUpper⟩ := newton_block_form T hT hb v
  change b * ‖v‖ ^ 2 - (‖T‖ + b) * ‖P v‖ * ‖v‖ ≤ (⟪v, T v⟫_ℂ).re at hLower
  change (⟪v, T v⟫_ℂ).re ≤ b * ‖v‖ ^ 2 + (‖T‖ + b) * ‖Q v‖ * ‖v‖ at hUpper
  constructor
  · intro hRv
    have hQJv : Q (J v) = 0 := DFunLike.congr_fun hQJ v
    have hLeak : ‖Q v‖ ≤ ε * ‖v‖ := by
      have h := (Q.le_of_opNorm_le hNormQ ((R - J) v)).trans
        (by simpa only [one_mul] using hDiff)
      simpa only [sub_apply, map_sub, hRv, hQJv, sub_zero] using h
    nlinarith only [hForm, hUpper, hBill (Q v) hLeak, (abs_le.mp hError).1]
  · intro hRv hSpatial
    have hJv : J v = P v := by
      change P (coarseSpatialCut x b v) = P v
      rw [hSpatial]
    have hLeak : ‖P v‖ ≤ ε * ‖v‖ := by
      simpa only [sub_apply, hRv, hJv, zero_sub, norm_neg] using hDiff
    nlinarith only [hForm, hLower, hBill (P v) hLeak, (abs_le.mp hError).2]

end QG.Scalar.Fields
