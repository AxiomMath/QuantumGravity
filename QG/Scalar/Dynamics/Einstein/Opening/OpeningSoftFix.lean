import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoft
import QG.Scalar.Dynamics.Einstein.Opening.StagePlacement

/-! Placement of the opening column at the radial stage. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation QG.Geometry QG.Spectral
open private soft_stage from QG.Scalar.Dynamics.Einstein.Opening.OpeningSoft
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The radial placement fixes the displaced and scaled opening column
to order `L⁻¹` throughout the small-centre interval. -/
theorem opening_soft_fix {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {U : Unitary x.H x.H} {win : Canonical.RadialDelay.Windows}
    (hFix : Radiation.PowerPlacementFix x win U) {L b : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (_hb : ∀ k, 0 < b k) {y : ℕ → Amp}
    (hy : ∀ n, SmoothEnergy (y n)) (hAmp : ∀ n, Amplitude (toAmp c (y n)))
    {M : ℕ → ℝ} (hM : ∀ n j, xNorm j (y n) ≤ M j)
    {K : ℝ} (hK : 0 ≤ K) (hPrice : ∀ᶠ n in atTop, xNorm 2 (y n) ≤ K * b n)
    {v : ℕ → x.H.E} (hv : JointColumn x.F.energy L v) (hN : ∀ n, ‖v n‖ = 1) :
    ∃ ρ > (0 : ℝ), ∀ᶠ n in atTop, b n ≤ openingRadius win ρ (L n) →
      let u := S.scaling (L n) (S.displacement (L n • toAmp c (y n)) (v n))
      ‖U u - u‖ ≤ (L n)⁻¹ := by
  obtain ⟨ε, hε, hRapid⟩ := hFix.rapid_stage S hF
  let ρ := Real.sqrt ε / (1 + K)
  have hρ : 0 < ρ := div_pos (Real.sqrt_pos.mpr hε) (by positivity)
  obtain ⟨A, _, hGraph⟩ := hv 4 (1/2) (by norm_num)
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hL).eventually_ge_atTop A
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hL.eventually (hRapid M 2), hPrice, hGraph, hGrow,
    hL.eventually_ge_atTop (3 : ℝ)] with n hRapid hPrice hGraph hGrow hLarge
  intro hCap
  let l := L n
  have hl₁ : 1 ≤ l := by linarith only [show 3 ≤ l from hLarge]
  have hl₀ := zero_lt_one.trans_le hl₁
  let E := x.F.energy
  let d := l^(91/100 : ℝ)
  let w := E.P (Iic d) (v n)
  have hCut : boundedEnergy x d w := by
    change (E.P (Iic d) * E.P (Iic d)) (v n) = w
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hw : ‖w‖ ≤ 1 :=
    (response_projection_contract E measurableSet_Iic _).trans_eq (hN n)
  have hDecomp : v n - w = E.P (Ioi d) (v n) := by
    apply sub_eq_iff_eq_add.mpr
    exact ((add_comm _ _).trans (rareReturn_spectral_compl E d (v n))).symm
  obtain ⟨z, hz, hzN⟩ := hGraph
  have hz' : Graph (E.power 4) (v n) z := by simpa only [Nat.cast_ofNat] using hz
  change A ≤ l^(1/2 : ℝ) at hGrow
  have hzBound : ‖z‖ ≤ l := calc
    _ ≤ A * l^(1/2 : ℝ) := hzN
    _ ≤ l^(1/2 : ℝ) * l^(1/2 : ℝ) := mul_le_mul_of_nonneg_right hGrow (by positivity)
    _ = l := by rw [← Real.rpow_add hl₀, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
  have hd : 0 < d := Real.rpow_pos_of_pos hl₀ _
  have hTail : ‖v n - w‖ ≤ l^(-(2 : ℝ)) := by
    rw [hDecomp]
    calc
      _ ≤ (1+d)^(-(4 : ℝ)) * ‖z‖ := softFlight_high_tail E (by norm_num) hd.le hz'
      _ ≤ d^(-(4 : ℝ)) * l := mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hd (by linarith) (by norm_num)) hzBound (norm_nonneg _) (by positivity)
      _ ≤ l^(-(3 : ℝ)) * l := by
        refine mul_le_mul_of_nonneg_right ?_ hl₀.le
        dsimp only [d]
        rw [← Real.rpow_mul hl₀.le]
        exact Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num)
      _ = l^(-(2 : ℝ)) := by
        nth_rw 2 [← Real.rpow_one l]
        rw [← Real.rpow_add hl₀, show -(3 : ℝ) + 1 = -2 by norm_num]
  let D := (S.displacement (l • toAmp c (y n))).trans (S.scaling l)
  have hStage := soft_stage hε hK (hy n 2) hPrice hCap (show ρ ≤ _ from le_rfl)
  have hMove : ‖U (D w) - D w‖ ≤ l^(-(2 : ℝ)) := by
    have h := hRapid (hy n) (hM n) (hAmp n) hStage hCut
    change ‖U (D w) - D w‖ ≤ l^(-(2 : ℝ)) * ‖w‖ at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hw)
  have hIso (a z : x.H.E) : ‖D a - D z‖ = ‖a - z‖ := by
    rw [← map_sub, D.norm_map]
  change ‖U (D (v n)) - D (v n)‖ ≤ l⁻¹
  calc
    _ ≤ ‖U (D (v n)) - U (D w)‖ + (‖U (D w) - D w‖ + ‖D w - D (v n)‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (U (D w)) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (D w) _))
    _ = ‖v n - w‖ + (‖U (D w) - D w‖ + ‖v n - w‖) := by
      rw [← map_sub, U.norm_map, hIso, hIso, norm_sub_rev w (v n)]
    _ ≤ l^(-(2 : ℝ)) + (l^(-(2 : ℝ)) + l^(-(2 : ℝ))) := add_le_add hTail (add_le_add hMove hTail)
    _ = 3 * l^(-(2 : ℝ)) := by ring
    _ ≤ l * l^(-(2 : ℝ)) := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = l⁻¹ := by
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hl₀, show (1 : ℝ) + -2 = -1 by norm_num, Real.rpow_neg_one]

end QG.Scalar.Dynamics.Einstein
