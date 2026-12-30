import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRight
import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubic
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLocalClip

/-! Operator norms for the broad finite windows and their correction. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false

theorem broad_newton_wide {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀} (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ l : ℝ in atTop, ∀ {D : ℝ}, 0 ≤ D → D ≤ 2*l^(201/200 : ℝ) →
      ∀ j masked (I : Finset ℕ), (∀ i ∈ I, r (Z.window.d+i) ≤ l^32) →
      ‖broadNewtonSum Y D j masked I‖ ≤ l^101 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_dated_wide Y,
    newton_profile_cardinality (by norm_num : (0 : ℝ) < 1)] with l hl hWide hCard
  intro D hD hDMax j masked I hRadius
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  let P (i : ℕ) : Op completedHilbert := if masked then Y.mask j i else 1
  let S := Z.window.datedShell completedSectors (Y.U D)
  have hTerm (i : ℕ) (hi : i ∈ I) : ‖P i*S i*P i‖ ≤ l^100 := by
    have hP : NewtonColourMask c (P i) := by
      cases masked
      · exact NewtonColourMask.one c
      · exact Y.masks j i
    apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hl₀ _)
    intro v
    change ‖P i (S i (P i v))‖ ≤ l^100*‖v‖
    calc
      _ ≤ ‖S i (P i v)‖ := hP.contract _
      _ ≤ l^100*‖P i v‖ := (S i).le_of_opNorm_le (hWide hD hDMax i (hRadius i hi)) _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hP.contract v) (pow_nonneg hl₀ _)
  change ‖∑ i ∈ I, P i*S i*P i‖ ≤ _
  calc
    _ ≤ ∑ i ∈ I, ‖P i*S i*P i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ I, l^100 := Finset.sum_le_sum hTerm
    _ = (I.card : ℝ)*l^100 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ l^(1 : ℝ)*l^100 :=
      mul_le_mul_of_nonneg_right (hCard Z.window.d I hRadius) (pow_nonneg hl₀ _)
    _ = _ := by rw [Real.rpow_one]; ring

theorem broad_window_price {H : Hilbert} :
    ∀ᶠ l : ℝ in atTop, ∀ {A B U : Op H},
      ‖A‖ ≤ l^101 → ‖B‖ ≤ l^101 → ‖U‖ ≤ 4*(l^8)⁻¹ → ‖A-B+U‖ ≤ l^102 := by
  filter_upwards [eventually_ge_atTop (6 : ℝ)] with l hl
  intro A B U hA hB hU
  have hOne : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 6).trans hl
  have hInv : (l^8)⁻¹ ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ (a := l^8) zero_lt_one (one_le_pow₀ hOne)
  have hSmall : ‖U‖ ≤ 4*l^101 := calc
    _ ≤ 4*(l^8)⁻¹ := hU
    _ ≤ 4 := by linarith only [hInv]
    _ ≤ _ := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hOne)
  calc
    _ ≤ ‖A-B‖ + ‖U‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ‖B‖ + ‖U‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ l^101+l^101+4*l^101 := add_le_add (add_le_add hA hB) hSmall
    _ = 6*l^101 := by ring
    _ ≤ l*l^101 := mul_le_mul_of_nonneg_right hl (pow_nonneg (zero_le_one.trans hOne) _)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
