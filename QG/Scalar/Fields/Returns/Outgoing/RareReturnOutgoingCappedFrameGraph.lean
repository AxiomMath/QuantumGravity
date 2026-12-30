import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingClockSoftWeight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

/-! Exact energy graph domains of the displaced capped first-kick frame. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

open private positivePower_of_upper_support
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private closing_weighted_amplitude
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular

variable {c : Constants} {x : Realized c}

/-- The original displaced first-kick frame maps an ordinary energy cap
into every fixed shifted laboratory energy domain. The exact centre is
allowed to reach zero frequency. -/
theorem rareReturn_outgoing_capped_frame_graph (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Annular f) {L K : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (b : ℝ) (m : ℕ) {w : x.H.E}
    (hw : x.F.energy.P (Iic K) w = w) :
    ∃ y, Graph (x.F.energy.power m) (rareReturnOutgoingFirstKickFrame A S f L b w) y := by
  obtain ⟨δ, M, hδ, hδM, hAnn⟩ := hf.2.2
  have hM := (hδ.trans hδM).le
  obtain ⟨ha, haSupp⟩ := rareReturn_outgoing_first_kick_centre_support A hf.1 hδ hM hL hAnn b
  let a := rareReturnOutgoingFirstKickCentre A f L b
  let ω (k : Space3) := c.hbar*‖k‖
  let M₀ := 2*M/L
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hωm : Measurable ω := measurable_const.mul continuous_norm.measurable
  have hω₀ (k : Space3) : 0 ≤ ω k := by dsimp only [ω]; positivity [c.quantum]
  have hSupp : ∀ᵐ k ∂volume, a k ≠ 0 → ‖k‖ ≤ M₀ :=
    haSupp.mono (fun _ hz hn => le_of_not_gt fun h => hn (hz h))
  have hω : Amplitude (weightAmp ω a) := (closing_weighted_amplitude ha hωm
    (mul_nonneg c.quantum.le hM₀) (hSupp.mono fun k hk hn => by
      rw [abs_of_nonneg (hω₀ k)]
      exact mul_le_mul_of_nonneg_left (hk hn) c.quantum.le)).1
  have hWeighted (j : ℕ) : Amplitude (weightAmp (fun k => ω k * labelWeight j k) a) := by
    refine (closing_weighted_amplitude ha (hωm.mul (LabelBounds.measurable_labelWeight j))
      (show 0 ≤ c.hbar*(1+M₀)^j*(M₀+M₀^(1/4 : ℝ)) by positivity [c.quantum]) ?_).1
    filter_upwards [hSupp] with k hk hn
    change |ω k * labelWeight j k| ≤ _
    let r := ‖k‖
    have hr : 0 ≤ r := norm_nonneg _
    have hrM : r ≤ M₀ := hk hn
    have hLabel : 0 ≤ labelWeight j k := by unfold labelWeight; positivity
    rw [abs_of_nonneg (mul_nonneg (hω₀ k) hLabel)]
    have he : r * (1+r^(-3/4 : ℝ)) = r+r^(1/4 : ℝ) := by
      by_cases h : r = 0
      · simp [h]
      · rw [mul_add, mul_one]
        congr 1
        calc
          _ = r^(1 : ℝ) * r^(-3/4 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add (lt_of_le_of_ne hr (Ne.symm h))]; norm_num
    calc
      ω k * labelWeight j k = c.hbar*(1+r)^j*(r*(1+r^(-3/4 : ℝ))) := by
        dsimp only [ω, labelWeight, r]
        ring
      _ = c.hbar*(1+r)^j*(r+r^(1/4 : ℝ)) := by rw [he]
      _ ≤ _ := by gcongr <;> positivity [c.quantum]
  have hEq (j : ℕ) : weightAmp ω (weightAmp (labelWeight j) a) =
      weightAmp (fun k => ω k * labelWeight j k) a := by
    funext k i
    simp [weightAmp, mul_assoc]
  have hω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) a)) :=
    hEq 1 ▸ hWeighted 1
  let g (j : ℕ) := weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω a)
  have hg (j : ℕ) : Amplitude (g j) := by
    have he (k : Space3) (i : Component) :
        g j k i = (Complex.I • weightAmp (fun k => ω k * labelWeight (j+1) k) a) k i := by
      simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    exact (show g j = _ from funext fun k => funext (he k)) ▸ amplitude_smul _ (hWeighted (j+1))
  let B := ∑ j ∈ Finset.range m, normAmp (g j)
  have hNorm (j : ℕ) : 0 ≤ normAmp (g j) := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hNorm j
  have hBound (j : ℕ) (hj : j < m) : normAmp (g j) ≤ B :=
    Finset.single_le_sum (fun k _ => hNorm k) (Finset.mem_range.mpr hj)
  let V := x.F.scaling L
  let E := (S.fock c.hbar).energy
  have hCap : E.P (Iic (K/L)) (V w) = V w := by
    have h := rareReturn_reached_comoving_cap S hF hL K (V w)
    change V (x.F.energy.P (Iic K) (V.symm (V w))) = x.F.energy.P (Iic (K/L)) (V w) at h
    rw [V.symm_apply_apply, hw, hF] at h
    exact h.symm
  obtain ⟨z, hz, _⟩ := positivePower_of_upper_support E (S.energyScale c.quantum).nonnegative
    (Nat.cast_nonneg m) (div_nonneg hK hL.le) (v := V w) (by
      change ∀ᵐ e ∂E.law (V w), e ∈ Iic (K/L)
      conv in E.law (V w) => rw [← hCap, projLaw E measurableSet_Iic]
      exact ae_restrict_mem measurableSet_Iic)
  obtain ⟨_, _, hDisplace⟩ := moving_displacement_power_polynomial_without_infrared S c.quantum m
  obtain ⟨y, hy, _⟩ := hDisplace ha hω hω₁ B hB (fun j hj => ⟨hg j, hBound j hj⟩) hz
  refine ⟨y, ?_⟩
  change Graph (x.F.energy.power m) (S.displacement a (V w)) y
  rw [hF]
  exact hy

end QG.Scalar.Fields
