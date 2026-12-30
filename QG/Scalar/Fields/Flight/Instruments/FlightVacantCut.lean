import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCommutant
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandEnclosure
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns

/-! The high frequency vacuum in `sp:III:first-return`. Cutting the joint graph clears
every leg seen by the high part of the shear. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Spectral QG.Scalar.Dynamics.Einstein
open private reached_wait_tail_power from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private projector_contracts from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandEnclosure
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {H : Hilbert}

private theorem flight_exterior_norm (S : Sectors H) {V : Set Space3}
    (U : Unitary H H)
    (hU : ∀ g : Amp, Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
      ∀ v, U (S.displacement g v) = S.displacement g (U v))
    {v : H.E} (hv : v ∈ sharpOffBand S V) :
    ‖U v - v‖ = ‖U S.vac - S.vac‖ * ‖v‖ := by
  have h := sharpReturn_offBand_commutant_expect S (unitaryOp U) hU hv
  change ⟪v,U v⟫_ℂ = ⟪S.vac,U S.vac⟫_ℂ * (‖v‖ : ℂ)^2 at h
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sub_rev, mul_pow, norm_sub_rev (U S.vac), norm_sub_sq (𝕜 := ℂ),
    norm_sub_sq (𝕜 := ℂ), U.norm_map, U.norm_map, S.vac_norm,
    RCLike.re_to_complex, RCLike.re_to_complex, h, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem flight_vacant_cut (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (R : ℝ) (v : H.E) :
    (S.jointEnergy h 1).P (Iic (h * R)) v ∈ sharpOffBand S {p : Space3 | R < ‖p‖} := by
  apply sharpOffBand_mem_of_wave S (measurableSet_lt measurable_const measurable_norm)
  intro n
  filter_upwards [(shellEnergy h 1).spectral_event S _ (measurableSet_Iic (a := h*R)) n v]
    with k hk σ hσ j
  have hm : (shellEnergy h 1).value n k ∈ Iic (h*R) := by
    by_contra he
    exact hσ (by rw [Sectors.jointEnergy,hk,ite_eq_right he]; rfl)
  have h₁ : h * ‖k j‖ + 1 ≤ ∑ i, (h * ‖k i‖ + 1) :=
    Finset.single_le_sum (f := fun i => h * ‖k i‖ + 1) (fun _ _ => by positivity)
      (Finset.mem_univ j)
  have h₂ : (∑ i, (h * ‖k i‖ + 1)) ≤ h*R := hm
  exact not_lt.mpr ((mul_le_mul_iff_right₀ hh).mp (by linarith only [h₁,h₂]))

private theorem flight_tail_estimate {E : Spectrum H} (hE : E.nonnegative)
    {R : ℝ} (hR : 0 < R) {v z : H.E} (hv : Graph (E.power 1) v z) :
    ‖v - E.P (Iic R) v‖ ≤ R⁻¹ * ‖z‖ := by
  have hc : v - E.P (Iic R) v = E.P (Ioi R) v := by
    have h : ind (Iic R) + ind (Ioi R) = (1 : ℝ → ℂ) := by
      funext e
      rcases le_or_gt e R with he|he <;> simp [ind,he,he.not_gt]
    apply sub_eq_iff_eq_add'.mpr
    rw [← boundedInd E measurableSet_Iic, ← boundedInd E measurableSet_Ioi,
      ← boundedAdd _ (indBB measurableSet_Iic) (indBB measurableSet_Ioi), h, boundedOne]
  obtain ⟨w,hw,hN⟩ := reached_wait_tail_power E hE hR.le zero_le_one
    (q := 0) (by rwa [zero_add] : Graph (E.power (0+1)) v z)
  rw [powerZero] at hw
  rw [hc,hw]
  simp only [Real.rpow_neg_one] at hN
  exact hN.trans (mul_le_mul_of_nonneg_right
    (one_div (1+R) ▸ (one_div_le_one_div_of_le hR (le_add_of_nonneg_left zero_le_one)).trans_eq
      (one_div R)) (norm_nonneg z))

/-- A unitary commuting with every low displacement costs its vacuum
defect plus the discarded joint tail. This applies to the physical and
the ordinary high parts separately on the same reached column. -/
theorem flight_vacant_limit (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {v : ℕ → H.E}
    (hv : JointColumn (S.jointEnergy h 1) L v) {M : ℝ} (hb : ∀ n, ‖v n‖ ≤ M)
    (U : ℕ → Unitary H H)
    (hU : ∀ᶠ n in atTop, ∀ g : Amp, Amplitude g →
      (∀ᵐ k ∂volume, k ∈ {p : Space3 | L n ^ (1/32 : ℝ) < ‖p‖} → g k = 0) →
      ∀ u, U n (S.displacement g u) = S.displacement g (U n u))
    (ho : Tendsto (fun n => ‖U n S.vac - S.vac‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖U n (v n) - v n‖) atTop (𝓝 0) := by
  let E := S.jointEnergy h 1
  obtain ⟨C,hC,hJoint⟩ := hv 1 (1/64) (by norm_num)
  have ht : Tendsto (fun n => (h⁻¹*C) * (L n)^(-(1/64) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/64)).comp hL).const_mul (h⁻¹*C)
  have he := (ht.add (ho.mul_const M)).add ht
  rw [zero_mul,zero_add,zero_add] at he
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [hJoint,hU,hL.eventually (eventually_gt_atTop 0)] with n hn hUn hp
  obtain ⟨z,hz,hzn⟩ := hn
  rw [Nat.cast_one] at hz
  let R := L n ^ (1/32 : ℝ)
  let u := E.P (Iic (h*R)) (v n)
  have hR : 0 < R := Real.rpow_pos_of_pos hp _
  have htail : ‖v n - u‖ ≤ h⁻¹*C * (L n)^(-(1/64) : ℝ) := by
    refine (flight_tail_estimate (S.jointScale hh zero_le_one).nonnegative
      (mul_pos hh hR) hz).trans ((mul_le_mul_of_nonneg_left hzn (by positivity)).trans_eq ?_)
    unfold R
    rw [mul_inv,← Real.rpow_neg hp.le,show -(1/64 : ℝ) = -(1/32)+1/64 by norm_num,
      Real.rpow_add hp]
    ring
  have hmid : ‖U n u - u‖ ≤ ‖U n S.vac - S.vac‖ * M := by
    rw [flight_exterior_norm S (U n) hUn (flight_vacant_cut S hh R (v n))]
    exact mul_le_mul_of_nonneg_left
      ((projector_contracts E measurableSet_Iic (v n)).trans (hb n)) (norm_nonneg _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ u _).trans
  refine add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (U n u) _).trans
    (add_le_add ?_ hmid)) (by rwa [norm_sub_rev])
  rwa [← map_sub,LinearIsometryEquiv.norm_map]

end QG.Scalar.Fields
