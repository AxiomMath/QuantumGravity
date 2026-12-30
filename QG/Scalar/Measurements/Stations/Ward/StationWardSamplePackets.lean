import QG.Scalar.Measurements.Stations.Ward.StationWardSample

/-! Pass from the pointwise time averages to the signed packet bound. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option maxHeartbeats 1200000 in
theorem StationRankCone.WardSample.packets {C : StationRankCone D B θ u v H}
    {T : ℝ} (ht : 0 < T) (hb : T < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T b ψ)
    {F : Tangent} {R A L : ℝ} (hA : 0 ≤ A) (hL : Real.sqrt b * A ≤ L)
    (sample : C.WardSample T ψ F R A 17) :
    C.WardPackets T ψ F R L := by
  intro i y hy n q s hs hExcluded w hw z hz hUnit hSupport ε hε
  let scale := Real.sqrt b * ‖y‖
  let δ := ε / (1 + scale)
  have hScale : 0 ≤ scale := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hOne : 1 ≤ 1 + scale := le_add_of_nonneg_right hScale
  have hDen : 0 < 1 + scale := zero_lt_one.trans_le hOne
  have hδ : 0 < δ := div_pos hε hDen
  have hδε : δ ≤ ε := div_le_self hε.le hOne
  have hError : scale * δ ≤ ε := by
    calc
      _ ≤ (1 + scale) * δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
      _ = ε := by
        change (1 + scale) * (ε / (1 + scale)) = ε
        rw [mul_comm, div_mul_cancel₀ _ hDen.ne']
  obtain ⟨f, g, hf, hg, hfNear, hgNear, Z, W, hZ, hW, hColumn⟩ :=
    sample i s hs w hw z hz hUnit hSupport 0 δ hδ
  rw [xNorm_zero_eq_normAmp] at hfNear hgNear
  refine ⟨f, g, hf, hg, hfNear.trans hδε, hgNear.trans hδε, Z, W, hZ, hW, ?_⟩
  have hPower : 0 ≤ (q + s^2)^17 := by
    dsimp only [q]
    positivity
  have hSize : 0 ≤ A / (q + s^2)^17 + δ :=
    add_nonneg (div_nonneg hA hPower) hδ.le
  have hSignal := hZ.combined hW ht hb cut i hSize (hColumn i.2 (mem_insert ..) hExcluded) hy
  have hLead : scale * (A / (q + s^2)^17) ≤ L * ‖y‖ / (q + s^2)^17 := by
    calc
      _ = (Real.sqrt b * A) * ‖y‖ / (q + s^2)^17 := by
        dsimp only [scale]
        rw [← mul_div_assoc, mul_right_comm (Real.sqrt b) ‖y‖ A]
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hPower
  have hL₀ := (mul_nonneg (Real.sqrt_nonneg b) hA).trans hL
  have hDouble : L * ‖y‖ / (q + s^2)^17 ≤ 2 * (L * ‖y‖ / (q + s^2)^17) := by
    have hTerm := div_nonneg (mul_nonneg hL₀ (norm_nonneg y)) hPower
    rw [two_mul]
    exact le_add_of_nonneg_right hTerm
  calc
    _ ≤ Real.sqrt b * (A / (q + s^2)^17 + δ) * ‖y‖ := hSignal
    _ = scale * (A / (q + s^2)^17) + scale * δ := by
      dsimp only [scale]
      rw [mul_add, add_mul, mul_right_comm (Real.sqrt b) (A / (q + s^2)^17) ‖y‖,
        mul_right_comm (Real.sqrt b) δ ‖y‖]
    _ ≤ 2 * (L * ‖y‖ / (q + s^2)^17) + ε := add_le_add (hLead.trans hDouble) hError

end QG.Scalar.Measurements.Stations
