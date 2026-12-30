import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInverseCount
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighInputCount
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredBoundedTail

/-! Rapid inverse occupation on the literal bounded-count pre-radial word. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral QG.Approximation
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants}

set_option maxHeartbeats 1800000 in
/-- At each requested inverse scale order there is a fixed inverse count
power on the full pre-radial output. The constant is uniform in the
signed date and incident dyad in the bounded-count window. -/
theorem rareReturn_outgoing_reached_inverse_count
    {x : Realized c} {factors : Factors x} (hFactors : FactorBounds factors)
    (A : Shear c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Annular f)
    {B d η : ℝ} (hB : 0 ≤ B) (hd : 0 < d) (hη : 0 < η) (hη₁ : η < 1/2)
    (hJoint : let V := (((((factors.emission.trans factors.occupied).trans
      factors.clockRotation.symm).trans factors.binding).trans factors.placement).trans factors.regular)
      Canonical.DS.jointPowers x.F V.symm) (j : ℕ) :
    ∃ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) → ∀ b : ℝ, L*b^2 ≤ B → ∀ s : ℝ,
      ∀ {w : x.H.E}, x.F.energy.P (Iic (R*L^η)) w = w →
        let V := (((((factors.emission.trans factors.occupied).trans
          factors.clockRotation.symm).trans factors.binding).trans factors.placement).trans factors.regular)
        let u := rareReturnOutgoingFirstKickFrame A S f L b w
        let v := x.F.energy.P (Ioi d) (x.F.free s u)
        ‖closingInverseNumber S c.hbar m (V v)‖ ≤ C/L^j*‖w‖ := by
  let V := (((((factors.emission.trans factors.occupied).trans
    factors.clockRotation.symm).trans factors.binding).trans factors.placement).trans factors.regular)
  let p := 8*j
  have hReverse : Canonical.DS.jointPowers (S.fock c.hbar) V.symm := by
    rw [← hF]
    exact hJoint
  obtain ⟨m, C, hC, hTransfer⟩ := rareReturn_outgoing_inverse_count_of_joint_moment S c.quantum V hReverse p
  obtain ⟨q, K, _, hK, hV⟩ := rareReturn_outgoing_pre_radial_graphControl hFactors m (Nat.cast_nonneg m)
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge q
  obtain ⟨D, hD, hM⟩ := rareReturn_outgoing_capped_frame_moments A S hF hf hB hη₁ n
  let W := (1/d)^p
  let P := C*W*(K*D)
  have hP : 0 ≤ P := by dsimp only [P, W]; positivity
  refine ⟨m, Real.sqrt P, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [rareReturn_outgoing_high_input_inverse_count A S hF hf hη hd,
    eventually_ge_atTop (1 : ℝ)] with L hIn hL
  intro R hR hRup b hb s w hw V' u v
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨z, hz, hzN⟩ := hM hL hR hRup hb hw
  have hE : x.F.energy.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨z', hz', hz'N⟩ := powerMono hE hn hz
  obtain ⟨hFree, hFreeN⟩ := response_free_energyGraph q s hz'
  have hCut := projectionGraph (measurableSet_Ioi (a := d)) (powerMeas q) hFree
  obtain ⟨y, hy, hyN⟩ := closing_apply_graphControl hV hCut
  have hyBound : ‖y‖ ≤ (K*D)*‖w‖ := calc
    _ ≤ K * ‖x.F.energy.P (Ioi d) (x.F.free s z')‖ := hyN
    _ ≤ K * ‖x.F.free s z'‖ := mul_le_mul_of_nonneg_left
      (response_projection_contract _ measurableSet_Ioi _) hK.le
    _ ≤ K * (D*‖w‖) := mul_le_mul_of_nonneg_left (hFreeN.le.trans (hz'N.trans hzN)) hK.le
    _ = _ := by ring
  have hBase : R*L^η/L ≤ L^(-(1/4) : ℝ) := by
    calc
      _ ≤ L^(1/100 : ℝ)*L^η/L := by gcongr
      _ = L^(1/100+η-1 : ℝ) := by
        rw [← Real.rpow_add hL₀]
        conv_lhs => arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_sub hL₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hRate : (R*L^η/L/d)^p ≤ W/L^(2*j) := by
    apply (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hBase hd.le) p).trans_eq
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    rw [show (-(1/4) : ℝ) * (p : ℝ) = -((2*j : ℕ) : ℝ) by dsimp [p]; push_cast; ring,
      Real.rpow_neg hL₀.le, Real.rpow_natCast]
    dsimp only [W]
    rw [div_pow, one_pow, one_div]
    ring
  have hvBound : ‖closingInverseNumber S c.hbar p v‖ ≤ W/L^(2*j)*‖w‖ :=
    (hIn R hR b s hw p).trans (mul_le_mul_of_nonneg_right hRate (norm_nonneg _))
  change Graph (x.F.energy.power m) (V v) y at hy
  rw [hF] at hy
  change ‖closingInverseNumber S c.hbar m (V v)‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ C*‖closingInverseNumber S c.hbar p v‖*‖y‖ := hTransfer hy
    _ ≤ C*(W/L^(2*j)*‖w‖)*((K*D)*‖w‖) := by gcongr
    _ = (Real.sqrt P/L^j*‖w‖)^2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hP, ← pow_mul, Nat.mul_comm j 2]
      dsimp only [P]
      ring

end QG.Scalar.Fields
