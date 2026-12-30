import QG.Scalar.BlackHoles.Barriers.Apertures.Evaporation
import QG.Canonical.BlackHoles.Exterior

/-! The frequency integrals are taken before the time integral and mode sum,
as in the fractional loss test on the actual pair. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH (alpha powerBound Barrier occupation sigmaRate boson)
open QG.Canonical.BH
open scoped Topology

namespace QG.Scalar.Barriers

variable {J : ℝ} (a : Pair J) (F : Barrier) (i : Bool)

/-- The complete mode sum through any interval before extinction. -/
theorem fluxLoss_hasSum {u v : ℝ} (huv : u ≤ v) (hv : v < extinction a F i) :
    HasSum (fun j => ∫ y in u..v, ∫ k in Ioi (0 : ℝ),
        k * occupation F j (muLaw a F i y * k) / (2 * Real.pi))
      (muLaw a F i u - muLaw a F i v) := by
  let c := ∫ y in u..v, (muLaw a F i y ^ 2)⁻¹
  have h : alpha F * c = muLaw a F i u - muLaw a F i v := by
    unfold c
    rw [← intervalIntegral.integral_const_mul, ← mass_integral a F i huv hv]
    exact intervalIntegral.integral_congr fun _ _ => (div_eq_mul_inv _ _).symm
  rw [← h]
  convert (hasSum_power F).mul_right c using 1
  funext j
  dsimp only [c]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le huv] at hy
  dsimp only
  rw [power_rescale F j (mass_pos a F i (hy.2.trans_lt hv)), div_eq_mul_inv]

theorem fluxLoss_eq {u v : ℝ} (huv : u ≤ v) (hv : v < extinction a F i) :
    fluxLoss a F i u v = muLaw a F i u - muLaw a F i v :=
  (fluxLoss_hasSum a F i huv hv).tsum_eq

theorem fractional_law (h : powerBound F) {u v : ℝ} (hv : v ∈ Ioo u 100) :
    fluxLoss a F i u v = muLaw a F i u - muLaw a F i v ∧ 0 < fluxLoss a F i u v := by
  have ht : v < extinction a F i :=
    lt_trans (by linarith [hv.2, (sourceEnd_bounds a i).1])
      (sourceEnd_before_extinction a F i (by linarith [h.2.2]))
  rw [fluxLoss_eq a F i hv.1.le ht]
  exact ⟨rfl, sub_pos.mpr (mass_decreasing a F i (hv.1.trans ht) ht hv.1)⟩

end QG.Scalar.Barriers
