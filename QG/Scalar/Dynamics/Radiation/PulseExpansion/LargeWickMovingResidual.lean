import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingLettersBase
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

/-! Real-order outgoing band bounds and fitted residuals from pulse transport. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ} {U : ℕ → Unitary x.H x.H}

/-- One subpower coefficient at each order prices all retained bands
and all incident vectors supported there. -/
theorem PulseTransport.bands (hL : Tendsto L atTop atTop) (hU : PulseTransport x L U) :
    ∀ m > (0 : ℝ), ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
        x.F.energy.graphBound m (U n v) (|G n| * ((2 : ℝ)^j)^m * ‖v‖) := by
  intro m hm
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  let P (n : ℕ) (A : ℝ) := ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
    rareReturnOutgoingBand E v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
    E.graphBound m (U n v) (A * ((2 : ℝ)^j)^m * ‖v‖)
  refine subpower_of_eventual_prices hL P ?_ ?_
  · exact Eventually.of_forall fun n A C _ hAC hA j hj v hv => by
      obtain ⟨z, hz, hzN⟩ := hA j hj v hv
      have hR : 0 ≤ (2 : ℝ)^j := by positivity
      exact ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg hR _)) (norm_nonneg _))⟩
  intro ξ hξ
  let q := max 1 ⌈m⌉₊
  have hq : 1 ≤ q := le_max_left _ _
  have hmq : m ≤ (q : ℝ) := (Nat.le_ceil m).trans (by exact_mod_cast le_max_right 1 ⌈m⌉₊)
  obtain ⟨k, _, hPrice⟩ := hU q hq ξ hξ
  refine ⟨2 * (2 : ℝ)^k, by positivity, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hPrice] with n hn hPrice
  intro j hj v hv
  let R := (2 : ℝ)^j
  let B := (2 : ℝ)^k * ‖v‖
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hB : ‖v‖ ≤ B := le_mul_of_one_le_left (norm_nonneg v) (one_le_pow₀ (by norm_num))
  have hCap : ∀ᵐ e ∂E.law v, e ≤ 2*R-1 := hv.mono fun e he => by linarith [he.2.1]
  obtain ⟨z, hz, hzN⟩ := positivePower_of_upper_support E hE (Nat.cast_nonneg k)
    (show 0 ≤ 2*R-1 by linarith) hCap
  have hInput : E.graphBound k v (B*R^k) := by
    refine ⟨z, hz, hzN.trans_eq ?_⟩
    rw [show 1+(2*R-1) = 2*R by ring, Real.rpow_natCast, mul_pow]
    dsimp only [B]
    ring
  have hTop := hPrice hR hj hB hInput
  have hNorm : ‖U n v‖ ≤ (L n)^ξ * B := by
    rw [LinearIsometryEquiv.norm_map]
    exact hB.trans (le_mul_of_one_le_left ((norm_nonneg v).trans hB) (Real.one_le_rpow hn hξ.le))
  obtain ⟨y, hy, hyN⟩ := softBall_intermediate E hE hR hNorm hTop hm.le hmq
  exact ⟨y, hy, hyN.trans_eq (by change 2*((L n)^ξ * B)*R^m =
      (2 * (2 : ℝ)^k * (L n)^ξ) * R^m * ‖v‖; dsimp only [B]; ring)⟩

/-- Identifying the transported vector on each retained band supplies
the residual in the same fitted frame. -/
theorem PulseTransport.toPulseResidual (hL : Tendsto L atTop atTop) (hU : PulseTransport x L U)
    (w : Field x) (f : Factors x) (S : Sectors x.H) (d : History) (y : ℕ → Amp)
    (hEq : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
        (fittedFrame f S (L n) (b n) (y n)).symm
          (exitRun w d (L n) (b n) (x.F.scaling (L n) v)) = U n v) :
    PulseResidual w f S d L b y := by
  intro m hm
  obtain ⟨G, hG, hBands⟩ := PulseTransport.bands hL hU m hm
  refine ⟨G, hG, ?_⟩
  filter_upwards [hEq, hBands] with n hEq hBands
  intro j hj v hv
  rw [hEq j hj v hv]
  exact hBands j hj v hv

end QG.Scalar.Dynamics.Radiation
