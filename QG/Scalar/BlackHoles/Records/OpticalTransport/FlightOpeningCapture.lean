import QG.Scalar.BlackHoles.Records.OpticalTransport.TransportedOpeningProjection

/-! Rapid capture on the physical sending and receiving calendars. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.RelayBank
open Canonical.BH.Driven (Refinement)
open private openingProjection from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningPacketCapture
open private sqrt_le_scaled_rpow from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltCapture

/-- One constant and starting radius control the squared capture residual
of every installed sending and receiving opening during its pulse.
The constant depends only on the fixed mesh, refinement, mass ceiling
and requested order. -/
theorem eventually_drivenFlight_opening_capture (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q y : ℝ),
          ((y = 1 ∧ q ∈ Icc (relayLaunchFirst t u) (portTime t u)) ∨
           (y = 4 ∧ q ∈ Icc (relayReadFirst L u) (L.recv u))) →
          ∀ {c : Constants} {x : Realized c} {H : Harmonics} {δ : ℝ}
            (A : Opening x H L u q y δ),
            let v := radialLp (opticalCutSpectrum_positiveBand L.slit hR (L.m q)
              (packet_positiveBand L hR u q))
            ‖v - openingProjection A v‖^2 ≤ C * R ^ (-M) := by
  let P := max M 0
  have hPM : M ≤ P := le_max_left _ _
  have hP : 0 ≤ P := le_max_right _ _
  have hζ := d.positive.2.2.1.1
  obtain ⟨N, hN⟩ := exists_nat_ge (M / d.ζ)
  have hN' : -(d.ζ * N) ≤ -M := by
    have h := (div_le_iff₀ hζ).mp hN
    linarith only [h]
  let K := ∫ z : ℝ, ‖z‖^N * ‖Bplus (fun p => (translatePacket d.v p : ℂ)) z‖^2
  let κ := d.δ / 40
  let C₀ := K / κ^N
  have hK : 0 ≤ K := integral_nonneg (fun _ => by positivity)
  have hκ : 0 < κ := div_pos d.positive.2.1 (by norm_num)
  have hC₀ : 0 ≤ C₀ := div_nonneg hK (pow_nonneg hκ.le _)
  obtain ⟨C₁, hC₁, hfreq⟩ := eventually_drivenFlight_frequency_tails d U B (2 * P) 0
  refine ⟨4 * (2 * C₀ + 8 * C₁ + 4 * Real.sqrt C₁), by positivity, ?_⟩
  filter_upwards [eventually_drivenFlight_pullback_tails d U B, hfreq,
    eventually_ge_atTop (1 : ℝ)] with R hsp hfr hR₁
  intro F s₀ t hR hgap optics hmass
  dsimp only
  let L := drivenRoute t U hR optics
  intro u q y hdate c x H δ A
  let hf := packet_positiveBand L hR u q
  have hu : ‖radialLp hf‖ = 1 := by
    have h := radialLp_inner hf hf
    rw [(packet_unitWave L hR u q).2, inner_self_eq_norm_sq_to_K] at h
    have h' := congrArg norm h
    rw [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_one] at h'
    nlinarith [norm_nonneg (radialLp hf)]
  have hy : y ∈ Icc (1 : ℝ) 4 := by
    rcases hdate with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hc := transportedOpening_projection_sq_le A hR hy (L.m q) hf hu
  let S := ∫ z in (openingDistanceWindow d R y)ᶜ,
    ‖aperturePullback L.slit (L.m q) (Bplus (packet L u q)) z‖^2
  let E := ∫ p, ‖opticalRejectedSpectrum L.slit (L.m q) (packet L u q) 0 p‖^2
  have hs : S ≤ K / (gap d R * (Lw d R / 40)) ^ N := by
    have h := hsp t hR hgap optics hmass u q N
    rcases hdate with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
    · exact h.1 hq
    · exact h.2.1 hq
  have he : E ≤ C₁ * R ^ (-(2 * P)) := (hfr t hR hgap optics hmass u q).2
  have hscale : gap d R * (Lw d R / 40) = κ * R ^ d.ζ := by
    change (d.δ / R) * (R ^ (1 + d.ζ) / 40) = _
    have heq : R ^ (1 + d.ζ) / R = R ^ d.ζ := by
      calc
        _ = R ^ (1 + d.ζ) / R ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hR]; ring_nf
    calc
      _ = κ * (R ^ (1 + d.ζ) / R) := by dsimp only [κ]; ring
      _ = _ := by rw [heq]
  rw [hscale, mul_pow, ← Real.rpow_natCast (R ^ d.ζ), ← Real.rpow_mul hR.le,
    ← div_div, div_eq_mul_inv C₀, ← Real.rpow_neg hR.le] at hs
  have hs' := hs.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR₁ hN') hC₀)
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith : -(2 * P) ≤ -M)) hC₁)
  have hroot := (sqrt_le_scaled_rpow hC₁ hR he).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR₁ (neg_le_neg hPM)) (Real.sqrt_nonneg _))
  dsimp only at hc
  refine hc.trans ?_
  change 4 * (2 * S + 8 * E + 4 * Real.sqrt E) ≤ _
  calc
    _ ≤ 4 * (2 * (C₀ * R ^ (-M)) + 8 * (C₁ * R ^ (-M)) +
        4 * (Real.sqrt C₁ * R ^ (-M))) := by gcongr
    _ = _ := by ring

end QG.Scalar.Records
