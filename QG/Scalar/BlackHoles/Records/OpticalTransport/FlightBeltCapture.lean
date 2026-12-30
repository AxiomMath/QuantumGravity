import QG.Scalar.BlackHoles.Records.OpticalTransport.TransportedBeltProjection
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFrequencyTails
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPullbackTails

/-! The actual belt projection on the common flight calendar. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven (Refinement)
open private opticalTransportCorrection_support from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportSpectrum

private theorem sqrt_le_scaled_rpow {C x R M : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (h : x ≤ C * R ^ (-(2 * M))) :
    Real.sqrt x ≤ Real.sqrt C * R ^ (-M) := by
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul hC]
  rw [Real.sqrt_eq_rpow (R ^ (-(2 * M))), ← Real.rpow_mul hR.le]
  congr 2
  ring

private theorem pullback_belt_tail_independent (a : Aperture d R) (hR : 0 < R)
    (b c : ℝ) (f : Wave) :
    (∫ z in (apertureSpatialWindow d R)ᶜ, ‖aperturePullback a b (Bplus f) z‖^2) =
    ∫ z in (apertureSpatialWindow d R)ᶜ, ‖aperturePullback a c (Bplus f) z‖^2 := by
  have hR' : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  apply setIntegral_congr_fun measurableSet_Ioc.compl
  intro z hz
  have hout : z ∉ Icc (0.6 * Lw d R) (5.4 * Lw d R) := fun h => hz
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have he (s : ℝ) : aperturePullback a s (Bplus f) z = Bplus f z := by
    have h := image_eq_zero_of_notMem_tsupport
      (fun h => hout (opticalTransportCorrection_support a hR s f h))
    exact sub_eq_zero.mp h
  change ‖aperturePullback a b (Bplus f) z‖ ^ 2 =
    ‖aperturePullback a c (Bplus f) z‖ ^ 2
  rw [he b, he c]

/-- The one installed belt projection captures the full-line transported
packet to rapid accuracy during its entire flight, with one constant
for all ranks, dates, ports, and schedules. -/
theorem eventually_drivenFlight_belt_capture_signed (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q b : ℝ), |b| ≤ B * R → q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let hp := packet_positiveBand L hR u q
          let hcut := opticalTransportSpectrum_cut_positiveBand L.slit hR b hp
            (k := 1) (by decide)
          let v := radialLp hcut
          ‖v - opticsProjection L.light v‖^2 ≤ C * R ^ (-M) := by
  have hζ := d.positive.2.2.1.1
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * M / d.ζ)
  have hN' : -(d.ζ * N) ≤ -(2 * M) := by
    have h := (div_le_iff₀ hζ).mp hN
    linarith only [h]
  let K := ∫ y : ℝ, ‖y‖^N * ‖Bplus (fun x => (translatePacket d.v x : ℂ)) y‖^2
  let δ := d.δ / 3
  let C₀ := K / δ^N
  have hK : 0 ≤ K := integral_nonneg (fun _ => by positivity)
  have hδ : 0 < δ := div_pos d.positive.2.1 (by norm_num)
  have hC₀ : 0 ≤ C₀ := div_nonneg hK (pow_nonneg hδ.le _)
  obtain ⟨C₁, hC₁, hfreq⟩ := eventually_drivenFlight_frequency_tails_signed d U B (2 * M) 0
  refine ⟨8 * (Real.sqrt C₀ + 2 * Real.sqrt C₁), by positivity, ?_⟩
  filter_upwards [eventually_drivenFlight_pullback_tails d U B, hfreq,
    eventually_ge_atTop (1 : ℝ)] with R hsp hfr hR₁
  intro F s₀ t hR hgap optics hmass
  dsimp only
  let L := drivenRoute t U hR optics
  intro u q b hb hq
  let hp := packet_positiveBand L hR u q
  have hu : ‖radialLp hp‖ = 1 := by
    have h := radialLp_inner hp hp
    rw [(packet_unitWave L hR u q).2, inner_self_eq_norm_sq_to_K] at h
    have h' := congrArg norm h
    rw [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_one] at h'
    nlinarith [norm_nonneg (radialLp hp)]
  have hs := (hsp t hR hgap optics hmass u q N).2.2 hq
  have he := (hfr t hR hgap optics hmass u q b hb).2
  have hc := transportedBelt_projection_sq_le L hR b hp hu
  dsimp only at hc
  let A := ∫ z in (apertureSpatialWindow d R)ᶜ,
    ‖aperturePullback L.slit b (Bplus (packet L u q)) z‖^2
  let E := ∫ p, ‖opticalRejectedSpectrum L.slit b (packet L u q) 0 p‖^2
  have hscale : gap d R * (Lw d R / 3) = δ * R ^ d.ζ := by
    change (d.δ / R) * (R ^ (1 + d.ζ) / 3) = _
    have heq : R ^ (1 + d.ζ) / R = R ^ d.ζ := by
      calc
        _ = R ^ (1 + d.ζ) / R ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hR]; ring_nf
    calc
      _ = δ * (R ^ (1 + d.ζ) / R) := by dsimp only [δ]; ring
      _ = _ := by rw [heq]
  have hA : A ≤ K / (gap d R * (Lw d R / 3)) ^ N := by
    dsimp only [A]
    rw [pullback_belt_tail_independent L.slit hR b (L.m q) (packet L u q)]
    exact hs
  rw [hscale, mul_pow, ← Real.rpow_natCast (R ^ d.ζ), ← Real.rpow_mul hR.le,
    ← div_div, div_eq_mul_inv C₀, ← Real.rpow_neg hR.le] at hA
  have hs' := hA.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR₁ hN') hC₀)
  have ha := sqrt_le_scaled_rpow hC₀ hR hs'
  have he' := sqrt_le_scaled_rpow hC₁ hR (show E ≤ C₁ * R ^ (-(2 * M)) from he)
  refine hc.trans ?_
  calc
    _ ≤ 8 * ((Real.sqrt C₀ * R ^ (-M)) + 2 * (Real.sqrt C₁ * R ^ (-M))) := by
      gcongr
    _ = _ := by ring

/-- Belt capture at the actual signed mean on the flight. -/
theorem eventually_drivenFlight_belt_capture (d : Mesh) (U : Refinement) (B M : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q : ℝ), q ∈ Icc (relayLaunchFirst t u) (L.recv u) →
          let hp := packet_positiveBand L hR u q
          let hcut := opticalTransportSpectrum_cut_positiveBand L.slit hR (L.m q) hp
            (k := 1) (by decide)
          let v := radialLp hcut
          ‖v - opticsProjection L.light v‖^2 ≤ C * R ^ (-M) := by
  obtain ⟨C, hC, h⟩ := eventually_drivenFlight_belt_capture_signed d U B M
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with R h
  intro F s₀ t hR hgap optics hmass
  let L := drivenRoute t U hR optics
  dsimp only
  intro u q hq
  have hm := (delayedEnergy_law t U hR).2.2 q
  have hb : |L.m q| ≤ B * R := by
    change |delayedEnergy t U q| ≤ _
    rw [abs_of_nonneg hm.1]
    exact hm.2.trans hmass
  exact h t hR hgap optics hmass u q (L.m q) hb hq

end QG.Scalar.Records
