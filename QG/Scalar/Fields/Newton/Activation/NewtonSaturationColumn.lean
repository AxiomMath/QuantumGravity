import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMass
import QG.Scalar.Fields.Newton.Activation.NewtonPolynomialColumn
import QG.Scalar.Fields.Newton.Activation.NewtonPolynomialSlope

/-! The applied column of the selected saturated physical mass. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion
open private trialOrderedBias_range from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMass

set_option autoImplicit false

/-- The identity collar and the global saturation bound control the mass
column on either physical lower edge, with the original bias coefficient. -/
theorem newton_saturation_column {c : Constants} (x : Realized c) (F : Profiles)
    (j : ℕ) (hj : 3 ≤ j) {a : ℝ} (ha : 0 < a) {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (p : ℝ[X]) (hp₀ : p.eval 0 = 0) (L : ℝ) (hL : 0 < L) (β : ℝ)
    (ps : List TrialRealTaylorTerm) (ϑ : Canonical.LogMass.Cutoff)
    {b₀ C t δ : ℝ} {u : x.H.E} (hb₀ : 0 < b₀) (hdC : b₀ * a ^ 3 ≤ C)
    (hNorm : ‖trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps‖ ≤ C)
    (hVal : ∀ s ∈ Icc (-C) C, |p.eval s| ≤ 2 * (b₀ * a ^ 3))
    (hJet : ∀ s ∈ Icc (-(b₀ * a ^ 3)) (b₀ * a ^ 3),
      |iteratedDeriv 1 p.eval s - iteratedDeriv 1 id s| ≤
        Real.exp (-8 * (j : ℝ) ^ 4) * b₀ * a ^ 3)
    (hSmall : Real.exp (-8 * (j : ℝ) ^ 4) * (b₀ * a ^ 3) ≤ 1)
    (ht : |t| ≤ (b₀ * a ^ 3) / 2)
    (hColumn : ‖trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps u - t • u‖ ≤ δ) :
    let d := b₀ * a ^ 3
    let M := trialOrderedPhysicalMass x F j hj ha hq hr p L hL β ps
    let m := (1 - 3 * Real.exp (-(j : ℝ))) * p.eval t
    IsSelfAdjoint M ∧ ‖M‖ ≤ 2 * d ∧ |m| ≤ 2 * d ∧ ‖M u - m • u‖ ≤ 10 * δ := by
  intro d M m
  let A := trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps
  let bias := 1 - 3 * Real.exp (-(j : ℝ))
  have hd : 0 < d := mul_pos hb₀ (pow_pos ha _)
  have hD : 0 ≤ 2 * d := mul_nonneg (by norm_num) hd.le
  have hSpec := trialOrderedPhysicalMass_spec x F j hj ha hq hr p hp₀ L hL β ps ϑ hD hNorm hVal
  have hA : IsSelfAdjoint A := (trialStagePhysicalTaylorWick_spec x F j hj ha hq hr L hL β ps ϑ).1
  have hBias : bias ∈ Icc (0 : ℝ) 1 := trialOrderedBias_range j hj
  have htC : t ∈ Icc (-C) C := abs_le.mp ((ht.trans (half_le_self hd.le)).trans hdC)
  refine ⟨hSpec.1, hSpec.2.1, ?_, ?_⟩
  · change |bias * p.eval t| ≤ _
    rw [abs_mul, abs_of_nonneg hBias.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hBias.2).trans (hVal t htC)
  · have hDeriv := newton_saturation_deriv_bound p j (b₀ := b₀) (a := a) hSmall hJet
    have hConst : (2 : ℝ) + 4 * (2 * d) / d = 10 := by
      field_simp [hd.ne']
      ring
    have hSlope : ∀ s ∈ Icc (-C) C, |p.eval s - p.eval t| ≤ 10 * |s - t| := by
      simpa only [hConst] using
        newton_polynomial_slope p hd hdC hD (by norm_num : (0 : ℝ) ≤ 2) ht hVal hDeriv
    have hPoly := newton_polynomial_column hA hNorm p (by norm_num : (0 : ℝ) ≤ 10) hSlope u
    change ‖bias • ((Polynomial.aeval A p) u) - (bias * p.eval t) • u‖ ≤ _
    rw [mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hBias.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hBias.2).trans
      (hPoly.trans (mul_le_mul_of_nonneg_left hColumn (by norm_num)))

end QG.Scalar.Fields
