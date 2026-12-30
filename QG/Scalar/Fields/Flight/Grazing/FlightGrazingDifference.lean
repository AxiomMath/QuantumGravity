import QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight

/-! Coefficient variation of the normalized frozen grazing generator. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open private packet_bound frozen_bound weighted_frozen from QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight
open private amplitude_frozenRate from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol

set_option autoImplicit false

def flightGrazingFrozen (c : Constants) (κ lam q m : ℝ) (f : Amp) : Amp :=
  (Complex.I * ↑(κ*c.hbar)) • toAmp c (ordinaryPacket lam (frozenRate q m f))

theorem flight_grazing_difference (c : Constants) {κ lam M : ℝ}
    (hκ : 0 < κ) (hl : Real.sqrt lam ≤ M) (hi : (Real.sqrt lam)⁻¹ ≤ M)
    {f : Amp} (hf : Amplitude (toAmp c f))
    {q₁ q₀ m₁ m₀ h d v E : ℝ}
    (hd : |q₁-q₀-h*d| ≤ E) (hv : |m₁-m₀-h*v| ≤ E) :
    let G := fun q m => flightGrazingFrozen c κ lam q m f
    (∀ q m, Amplitude (G q m)) ∧
    normAmp (G q₁ m₁ - G q₀ m₀ - h • G d v) ≤
      (κ*c.hbar) * (2*M * (2*E * normAmp (toAmp c f))) := by
  dsimp only
  let y := toAmp c f
  let z := Complex.I * ((κ * c.hbar : ℝ) : ℂ)
  have hM : 0 ≤ 2 * M := mul_nonneg (by norm_num) ((Real.sqrt_nonneg lam).trans hl)
  have hG (q m : ℝ) : flightGrazingFrozen c κ lam q m f =
      z • ordinaryPacket lam (frozenRate q m y) := by
    unfold flightGrazingFrozen z y toAmp
    rw [weighted_frozen lam q m f _ (fun k => by rw [norm_neg])]
  refine ⟨fun q m => ?_, ?_⟩
  · rw [hG q m]
    exact amplitude_smul z (packet_bound hl hi (amplitude_frozenRate q m hf)).1
  let q := q₁ - q₀ - h * d
  let m := m₁ - m₀ - h * v
  have hdiff : flightGrazingFrozen c κ lam q₁ m₁ f -
      flightGrazingFrozen c κ lam q₀ m₀ f - h • flightGrazingFrozen c κ lam d v f =
      z • ordinaryPacket lam (frozenRate q m y) := by
    rw [hG q₁ m₁, hG q₀ m₀, hG d v]
    funext k i
    simp only [q, m, ordinaryPacket, frozenRate, realMate, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul,
      map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal]
    ring
  have hrate := frozen_bound hd hv hf
  obtain ⟨hp, hnp⟩ := packet_bound hl hi hrate.1
  have hk : 0 ≤ κ * c.hbar := mul_nonneg hκ.le c.quantum.le
  have hz : ‖z‖ = κ * c.hbar := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hk]
  rw [hdiff, ← ampLp_norm (amplitude_smul z hp), ampLp_smul z hp, norm_smul, ampLp_norm hp, hz]
  exact mul_le_mul_of_nonneg_left
    (hnp.trans (mul_le_mul_of_nonneg_left hrate.2 hM)) hk

end QG.Scalar.Fields
