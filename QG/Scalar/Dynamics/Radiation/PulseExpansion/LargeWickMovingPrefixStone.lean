import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingStone
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionScale

/-! The clipped commutator of the small residual Stone velocity on the pulse region. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

set_option autoImplicit false

variable {H : Hilbert}

/-- A pulse-supported residual label of weighted norm at most L⁻³
supplies the Stone graph and commutator at unit cost for every clipping height. -/
theorem idealColourFinite_moving_prefix_stone_commutator (S : Sectors H) (c : Constants)
    (q p : ℕ) (hq : 1 ≤ q) :
    ∀ᶠ L : ℝ in atTop, ∀ {δ : Amp}, Amplitude δ → Amplitude (weightAmp (labelWeight 1) δ) →
      normAmp (weightAmp (labelWeight 1) δ) ≤ L^(-3:ℝ) →
      (∀ᵐ k ∂volume, k ∉ pulseRegion L p → δ k = 0) →
      ∀ {d : ℝ}, 0 ≤ d →
      let W := (S.fock c.hbar).energy.bounded (wickVertexDyadic_homogeneousCut (q : ℝ) (d^q))
      ∀ {Z : Spectrum H}, Stone Z (fun s => S.displacement (s • δ)) →
        (idealColourEnergyPower S c).domain ≤ Z.operator.domain ∧
        ∀ v : (idealColourEnergyPower S c).domain, ∀ {z zw : H.E},
          Graph Z.operator v z → Graph Z.operator (W (v : H.E)) zw →
          ‖W z - zw‖ ≤ (L⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖ := by
  obtain ⟨K, hK, hComm⟩ := idealColourFinite_moving_stone_commutator S c q hq
    (1+c.hbar) (by linarith [c.quantum])
  let G (L : ℝ) := K * pulseWidth L ^ (p*q)
  have hG : subpower atTop id G 0 :=
    radialSubpower_mul (radialSubpower_const K) (pulseWidth_pow (p*q))
  filter_upwards [eventually_ge_atTop (1 : ℝ), pulseWidth_eventually p,
    hG 3 (by norm_num)] with L hL hSize hRate
  intro δ hδ hδW hNorm hSupp d hd W Z hZ
  let r := L / pulseWidth L^p
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hWidth : 1 ≤ pulseWidth L := pulseWidth_one hL
  have hWidthPow : 1 ≤ pulseWidth L^p := one_le_pow₀ hWidth
  have hWidth₀ : 0 < pulseWidth L^p := zero_lt_one.trans_le hWidthPow
  have hr : 1 ≤ r := (le_div_iff₀ hWidth₀).mpr (by linarith)
  have hBand : ∀ᵐ k ∂volume, δ k ≠ 0 → c.hbar * ‖k‖ ≤ (1+c.hbar-1)/r := by
    filter_upwards [hSupp] with k hk hk'
    have hm : k ∈ pulseRegion L p := by
      by_contra hn
      exact hk' (hk hn)
    have hRad : ‖k‖ ≤ pulseWidth L^p / L := hm.2
    rw [show 1+c.hbar-1 = c.hbar by ring, div_eq_mul_inv, show r⁻¹ = pulseWidth L^p / L from inv_div _ _]
    exact mul_le_mul_of_nonneg_left hRad c.quantum.le
  obtain ⟨hDom, _, hPrice⟩ := hComm hr hδ hδW hBand hZ
  refine ⟨hDom, ?_⟩
  intro v z zw hz hzw
  obtain ⟨_, hCom⟩ := hPrice (pow_nonneg hd q) v
  let B := (L⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖
  let T := pulseWidth L ^ (p*q)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : 1 ≤ T := one_le_pow₀ hWidth
  have hG₀ : 0 ≤ G L := mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hT)
  have hPow : (r⁻¹)^q = T * (L⁻¹)^q := by
    rw [show r⁻¹ = pulseWidth L^p / L from inv_div _ _, div_eq_mul_inv, mul_pow, ← pow_mul]
  have hWeight : (r⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖ ≤ T*B := by
    dsimp only [B]
    rw [hPow, mul_add, ← mul_assoc]
    exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg _) hT)
  have hSmall : G L * L^(-3:ℝ) ≤ 1 := calc
    _ ≤ L^(3:ℝ) * L^(-3:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL₀.le _)
      simpa only [abs_of_nonneg hG₀, id_eq, zero_add] using hRate
    _ = 1 := by rw [← Real.rpow_add hL₀, show (3:ℝ)+(-3) = 0 by norm_num, Real.rpow_zero]
  change ‖W z - zw‖ ≤ B
  calc
    _ ≤ K * normAmp (weightAmp (labelWeight 1) δ) *
        ((r⁻¹)^q * ‖(v : H.E)‖ + ‖W (v : H.E)‖) := hCom hz hzw
    _ ≤ (K*L^(-3:ℝ)) * (T*B) := mul_le_mul
      (mul_le_mul_of_nonneg_left hNorm (zero_le_one.trans hK)) hWeight (by positivity)
      (mul_nonneg (zero_le_one.trans hK) (Real.rpow_nonneg hL₀.le _))
    _ = (G L * L^(-3:ℝ)) * B := by dsimp only [G, T]; ring
    _ ≤ B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hSmall hB

end QG.Scalar.Dynamics.Radiation
