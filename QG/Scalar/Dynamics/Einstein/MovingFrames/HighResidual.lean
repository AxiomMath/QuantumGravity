import QG.Scalar.Fields.Probes.Moments.ResponseHighSlope
import QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

/-! The endpoint Taylor estimate on the literal laboratory word controls
the high-band residual on the incident comoving graph. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private responseActualMarkLetters responseWordUnitary_append
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The high-band graph scaling cancels the laboratory Taylor price,
and the quadratic remainder identifies the same-scale slope. -/
theorem high_residual_of_taylor (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {M : ℝ} (hM : 0 ≤ M)
    (hTaylor : ∀ L : ℝ, 1 ≤ L → ∀ u y : x.H.E,
      Graph (x.F.energy.power (46/15)) u y →
      let letters := s.flatMap (responseActualMarkLetters w L)
      ∃ d : x.H.E, ∀ r : ℝ,
        ‖responseWordUnitary w r letters u - responseWordUnitary w 0 letters u - r • d‖ ≤
          M * r^2 * L^(46/15 : ℝ) * ‖y‖) :
    ∃ C ≥ (0 : ℝ), ∀ (D : ℝ → x.H.E → x.H.E) {L b : ℝ}, 1 ≤ L → b ≠ 0 →
      SlopeAt w s L (D L) → ∀ {v z : x.H.E}, (∀ᵐ r ∂x.F.energy.law v, L ≤ r) →
      Graph (x.F.energy.power (46/15)) v z →
      ‖Canonical.residual w e s D L b v‖ ≤ C * ‖z‖ := by
  let p := (46/15 : ℝ)
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  refine ⟨M * 2^p + ‖k‖, by positivity, ?_⟩
  intro D L b hL hb hSlope v z hLower hz
  have hLp := zero_lt_one.trans_le hL
  have hp : 0 ≤ p := by norm_num [p]
  have hPos := (freeOrbit x.F c.quantum).positive
  have hvDom := powerDomainAnti hPos (by norm_num : (23/15 : ℝ) ≤ 46/15) hz.choose
  have hvNorm := powerExpansive hPos hp hz
  have hScale : x.F.energy.graphBound p (x.F.scaling L v) (2^p * L^(-p) * ‖z‖) := by
    rw [hF] at hLower hz ⊢
    exact response_highBand_scaling c S hL hp le_rfl hLower hz
  obtain ⟨y, hy, hyn⟩ := hScale
  obtain ⟨d, hd⟩ := hTaylor L hL _ y hy
  let R := (x.F.scaling L).symm
  let T := fun r => responseWordUnitary w r (s.flatMap (responseActualMarkLetters w L))
    (x.F.scaling L v)
  let O := fun r => quantumResponse w s L r v
  have hWord (r : ℝ) : O r = R (T r) := by
    simpa only [responseExperimentLetters, responseWordUnitary, LinearIsometryEquiv.trans_apply,
      responseWordUnitary_append, responseLetterUnitary, LinearIsometryEquiv.coe_refl, id_eq, R, T, O]
      using (responseExperimentLetters_apply w hLp r s v).symm
  have hBound (r : ℝ) : ‖O r - O 0 - r • R d‖ ≤ M * 2^p * r^2 * ‖z‖ := by
    rw [hWord r, hWord 0, ← map_real_smul R R.continuous, ← map_sub, ← map_sub, R.norm_map]
    calc
      _ ≤ M * r^2 * L^p * ‖y‖ := hd r
      _ ≤ M * r^2 * L^p * (2^p * L^(-p) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hyn (by positivity)
      _ = M * 2^p * r^2 * (L^p * L^(-p)) * ‖z‖ := by ring
      _ = _ := by rw [← Real.rpow_add hLp, add_neg_cancel, Real.rpow_zero, mul_one]
  have hDeriv : HasDerivAt O (R d) 0 := by
    have hBig : (fun r : ℝ => O r - O 0 - r • R d) =O[𝓝 (0 : ℝ)] (fun r => r^2) := by
      refine Asymptotics.IsBigO.of_bound (M * 2^p * ‖z‖) (Eventually.of_forall fun r => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg r)]
      exact (hBound r).trans_eq (by ring)
    have hLittle := hBig.trans_isLittleO (by
      simpa only [pow_one] using
        (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)))
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa only [zero_add] using hLittle
  have hSlopeEq : R d = D L v := hDeriv.unique (hSlope v hvDom)
  have hQuantum : ‖(b^2)⁻¹ • (O b - O 0 - b • D L v)‖ ≤ M * 2^p * ‖z‖ := by
    have h₂ := sq_pos_of_ne_zero hb
    rw [← hSlopeEq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h₂.le)]
    calc
      _ ≤ (b^2)⁻¹ * (M * 2^p * b^2 * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hBound b) (inv_nonneg.mpr h₂.le)
      _ = (b^2)⁻¹ * b^2 * (M * 2^p * ‖z‖) := by ring
      _ = _ := by rw [inv_mul_cancel₀ h₂.ne', one_mul]
  change ‖(b^2)⁻¹ • (O b - O 0 - b • D L v) - k • v‖ ≤ (M * 2^p + ‖k‖) * ‖z‖
  calc
    _ ≤ M * 2^p * ‖z‖ + ‖k‖ * ‖v‖ :=
      (norm_sub_le _ _).trans (add_le_add hQuantum (by rw [norm_smul]))
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hvNorm (norm_nonneg k)) _

end QG.Scalar.Fields
