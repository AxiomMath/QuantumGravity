import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadLowTail
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLocalClip
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRight

/-! Summability of the pure dyadic price and the norm of a finite reference sum. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Fields QG.Scalar.Scattering
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false

theorem broad_pure_summable {c : Constants} {N : ℕ} (w : SplittingWindows N c) :
    Summable (fun i => wickVertexDyadicStageLength (w.J i)^122 * (idealColourCutRadius w i)⁻¹) := by
  have hr : Tendsto (fun i : ℕ => r (w.d+i)) atTop atTop :=
    radialDyad_tendsto.comp ((tendsto_add_atTop_nat w.d).congr fun i => Nat.add_comm i w.d)
  refine (broad_extreme_total w.d).of_norm_bounded_eventually_nat ?_
  filter_upwards [hr.eventually
    (broad_radius_log_power 122 (by norm_num : (0 : ℝ) < 5/8) one_pos)] with i hLog
  let s := idealColourCutRadius w i
  let u := wickVertexDyadicStageLength (w.J i)
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 0 ≤ u := zero_le_one.trans (idealColourCut_stage w i).1
  have hJ₀ : 0 < w.J i := by linarith only [(w.stage i).1]
  have hLogJ : 0 ≤ Real.log (w.J i) := Real.log_nonneg (by linarith only [(w.stage i).1])
  have hLen : u ≤ 1 + w.J i := by
    dsimp only [u, wickVertexDyadicStageLength]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+Real.log (w.J i) by positivity),
      Real.log_le_sub_one_of_pos hJ₀]
  have huBound : u ≤ 2+Real.log (1+s) := by
    have hStage : w.J i ≤ 1+Real.log (1+s) := (w.stage i).2
    linarith only [hLen, hStage]
  have hPower : u^122 ≤ s^(5/8 : ℝ) :=
    (pow_le_pow_left₀ hu huBound 122).trans (by simpa only [one_mul, s, idealColourCutRadius, r] using hLog)
  change ‖u^122*s⁻¹‖ ≤ s^(-3/8 : ℝ)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ u^122*s⁻¹)]
  calc
    _ ≤ s^(5/8 : ℝ)*s⁻¹ := mul_le_mul_of_nonneg_right hPower (inv_nonneg.mpr hs.le)
    _ = _ := by rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; norm_num

theorem broad_reference_sum_price {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∀ᶠ l : ℝ in atTop, ∀ {D : ℝ} (hD : 0 ≤ D), D ≤ 2*l^(201/200 : ℝ) →
      ∀ (I : Finset ℕ), (∀ i ∈ I, r (w.d+i) ≤ l^32) →
      ‖∑ i ∈ I, broadReference C w hD i‖ ≤ l^101 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_reference_wide C w,
    newton_profile_cardinality (by norm_num : (0 : ℝ) < 1)] with l hl hWide hCard
  intro D hD hDMax I hRadius
  calc
    _ ≤ ∑ i ∈ I, ‖broadReference C w hD i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ I, l^100 := Finset.sum_le_sum fun i hi => hWide hD hDMax i (hRadius i hi)
    _ = (I.card : ℝ)*l^100 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ l^(1 : ℝ)*l^100 :=
      mul_le_mul_of_nonneg_right (hCard w.d I hRadius) (pow_nonneg (zero_le_one.trans hl) _)
    _ = _ := by rw [Real.rpow_one]; ring

end QG.Scalar.Dynamics.Radiation
