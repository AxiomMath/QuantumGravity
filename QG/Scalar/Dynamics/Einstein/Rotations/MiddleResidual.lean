import QG.Scalar.Fields.Probes.Moments.ResponseMiddleBand

/-! A signed Taylor estimate on the literal response gives the middle-band residual. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

open private response_middleBand_norm from QG.Scalar.Fields.Probes.Moments.ResponseMiddleBand

/-- On the middle-band lower support, an order-two bound on the response
word fixes the linear coefficient and yields the divided norm estimate. -/
theorem mid_taylor_residual {c : Constants} {x : Realized c} (w : Field x)
    (e : Canonical.Background x) (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E)
    {L b C : ℝ} (hL : 1 ≤ L) (hb : b ≠ 0) (hSmall : |b| * L ≤ 1) (hC : 0 ≤ C)
    (hD : SlopeAt w s L (D L)) {v z : x.H.E}
    (hLower : ∀ᵐ r ∂x.F.energy.law v, L ^ (9/10 : ℝ) ≤ r)
    (hz : Graph (x.F.energy.power (46/15)) v z)
    (ht : ∃ d : x.H.E, ∀ r : ℝ, |r| * L ≤ 1 →
      ‖quantumResponse w s L r v - quantumResponse w s L 0 v - r • d‖ ≤
        C * r^2 * L^(5/2 + 1/20 : ℝ) * ‖v‖) :
    ‖Canonical.residual w e s D L b v‖ ≤
      (C + ‖iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2‖) *
        L^(-(21/100) : ℝ) * ‖z‖ := by
  let O (t : ℝ) := quantumResponse w s L t v
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let P := L ^ (5/2 + 1/20 : ℝ)
  have hLp := zero_lt_one.trans_le hL
  have hP : 1 ≤ P := Real.one_le_rpow hL (by norm_num)
  have hvDom := powerDomainAnti (freeOrbit x.F c.quantum).positive
    (by norm_num : (23/15 : ℝ) ≤ 46/15) hz.choose
  have hvNorm := response_middleBand_norm hLp hLower hz
  obtain ⟨d, hd⟩ := ht
  have hNear : ∀ᶠ r in 𝓝 (0 : ℝ), |r| * L ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (one_div_pos.mpr hLp)] with r hr
    have h : |r| < 1 / L := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hr
    exact (le_div_iff₀ hLp).mp h.le
  have hDeriv : HasDerivAt O d 0 := by
    have hBig : (fun r : ℝ => O r - O 0 - r • d) =O[𝓝 (0 : ℝ)] (fun r => r^2) := by
      refine Asymptotics.IsBigO.of_bound (C * P * ‖v‖) ?_
      filter_upwards [hNear] with r hr
      rw [Real.norm_of_nonneg (sq_nonneg r)]
      exact (hd r hr).trans_eq (by change C * r^2 * P * ‖v‖ = _; ring)
    have hLittle := hBig.trans_isLittleO (by
      simpa only [pow_one] using
        (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)))
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa only [zero_add] using hLittle
  have hdEq : d = D L v := hDeriv.unique (hD v hvDom)
  have hTaylor : ‖O b - O 0 - b • D L v‖ ≤ C * b^2 * P * ‖v‖ := by
    simpa only [hdEq] using hd b hSmall
  have hQuantum : ‖(b^2)⁻¹ • (O b - O 0 - b • D L v)‖ ≤ C * P * ‖v‖ := by
    have h₂ : 0 < b^2 := sq_pos_of_ne_zero hb
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h₂.le)]
    calc
      _ ≤ (b^2)⁻¹ * (C * b^2 * P * ‖v‖) := mul_le_mul_of_nonneg_left hTaylor (by positivity)
      _ = _ := by
        rw [show (b^2)⁻¹ * (C * b^2 * P * ‖v‖) = ((b^2)⁻¹ * b^2) * (C * P * ‖v‖) by ring,
          inv_mul_cancel₀ h₂.ne', one_mul]
  change ‖(b^2)⁻¹ • (O b - O 0 - b • D L v) - k • v‖ ≤
    (C + ‖k‖) * L^(-(21/100) : ℝ) * ‖z‖
  calc
    _ ≤ C * P * ‖v‖ + ‖k‖ * ‖v‖ :=
      (norm_sub_le _ _).trans (add_le_add hQuantum (by rw [norm_smul]))
    _ ≤ (C + ‖k‖) * P * ‖v‖ := by
      rw [add_mul, add_mul, mul_assoc ‖k‖ P ‖v‖]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (norm_nonneg v) hP) (norm_nonneg k))
    _ ≤ (C + ‖k‖) * P * (L^(-(69/25) : ℝ) * ‖z‖) :=
      mul_le_mul_of_nonneg_left hvNorm (by positivity)
    _ = _ := by
      rw [show (C + ‖k‖) * P * (L^(-(69/25) : ℝ) * ‖z‖) =
        (C + ‖k‖) * (P * L^(-(69/25) : ℝ)) * ‖z‖ by ring]
      dsimp only [P]
      rw [← Real.rpow_add hLp]
      norm_num

end QG.Scalar.Fields
