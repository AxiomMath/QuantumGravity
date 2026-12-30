import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalLeakageKernel
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketProfile

/-! Uniform off-plateau estimates for the canonical driven apertures. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Interval ContDiff

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private packet_band_interval packet_price_bounds from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketProfile

variable {d : Mesh} {R : ℝ}

/-- Scaling makes the whole characteristic independent of the physical
radius and the mesh, for the installed cut. -/
theorem normalizedDrivenAperture_eq {e : Mesh} {S : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hgap : gap d R ≤ bandwidth R) (hgap' : gap e S ≤ bandwidth S) :
    normalizedApertureFlow (drivenAperture d hR hgap) =
      normalizedApertureFlow (drivenAperture e hS hgap') := by
  let L := Lw d R
  let L' := Lw e S
  have hL : L ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hL' : L' ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
  funext z
  change (drivenAperture d hR hgap).G (L * z.1) (L * z.2) / L =
    (drivenAperture e hS hgap').G (L' * z.1) (L' * z.2) / L'
  rw [drivenAperture_flow_scale hR hS hgap hgap']
  have hs (x : ℝ) : L' / L * (L * x) = L' * x := by field_simp [hL]
  rw [hs, hs]
  change (L / L') * ((drivenAperture e hS hgap').G (L' * z.1) (L' * z.2)) / L = _
  field_simp [hL, hL']

private theorem opticalLeakageKernel_congr {e : Mesh} {S : ℝ}
    {a : Aperture d R} {a' : Aperture e S}
    (h : normalizedApertureFlow a = normalizedApertureFlow a') (b p q : ℝ) :
    opticalLeakageKernel a b p q = opticalLeakageKernel a' b p q := by
  have hJ : normalizedApertureJacobian a = normalizedApertureJacobian a' := by
    unfold normalizedApertureJacobian
    rw [h]
  unfold opticalLeakageKernel
  rw [h, hJ]

/-- The packet support and the excluded output have separated
frequencies in the sum of their absolute magnitudes. This includes
negative output frequencies. -/
theorem opticalPacket_frequency_separation {g Ω p q : ℝ} (hg : 0 < g) (hΩ : g ≤ Ω)
    (hp : p ∈ Icc (g / 2) (Ω + g / 2))
    (hq : q ∉ Icc (0.4 * g) (2 * Ω)) :
    0 < |p| + |q| ∧ (|p| + |q|) / 10 ≤ |p - q| := by
  have hp0 : 0 < p := (half_pos hg).trans_le hp.1
  rw [abs_of_pos hp0]
  refine ⟨add_pos_of_pos_of_nonneg hp0 (abs_nonneg _), ?_⟩
  rcases le_or_gt q 0 with hq0 | hq0
  · rw [abs_of_nonpos hq0, abs_of_nonneg (by linarith : 0 ≤ p - q)]
    linarith
  · rw [abs_of_pos hq0]
    rcases lt_or_ge q (0.4 * g) with hlo | hlo
    · have hqp : 0 ≤ p - q := by linarith [hp.1]
      rw [abs_of_nonneg hqp]
      linarith [hp.1]
    · have hhi : 2 * Ω < q := lt_of_not_ge fun h => hq ⟨hlo, h⟩
      have hpq : p - q ≤ 0 := by linarith [hp.2]
      rw [abs_of_nonpos hpq]
      linarith [hp.2]

private theorem optical_reference_aperture (d : Mesh) :
    ∃ (S : ℝ), 0 < S ∧ gap d S ≤ bandwidth S := by
  let u := Real.sqrt d.δ
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  let S := Real.exp u
  have hS : 0 < S := Real.exp_pos _
  refine ⟨S, hS, ?_⟩
  change d.δ / S ≤ (Real.log S)^2 / S
  rw [Real.log_exp, Real.sq_sqrt d.positive.2.1.le]

/-- One coefficient controls every canonical slit and every original
packet for signed physical flow times bounded by a fixed multiple of
the launch radius. The bound retains output-frequency decay. -/
theorem eventually_drivenOpticalLeakageKernel (d : Mesh) (B : ℝ)
    (n : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ (hR : 0 < R) (hgap : gap d R ≤ bandwidth R),
      ∀ b : ℝ, |b| ≤ B * R → ∀ p q : ℝ,
      p ∈ Icc (gap d R / 2) (bandwidth R + gap d R / 2) →
      q ∉ Icc (0.4 * gap d R) (2 * bandwidth R) →
      ‖opticalLeakageKernel (drivenAperture d hR hgap) (b / Lw d R)
        (Lw d R * p) (Lw d R * q)‖ ≤ C / (Lw d R * (p + |q|)) ^ n := by
  obtain ⟨S, hS, hgS⟩ := optical_reference_aperture d
  let a := drivenAperture d hS hgS
  obtain ⟨σ, hσ, C, hC, h⟩ := opticalLeakageKernel_decay a hS (by norm_num : 0 < (1 / 10 : ℝ)) n
  refine ⟨C, hC, ?_⟩
  have hlim := (tendsto_rpow_neg_atTop d.positive.2.2.1.1).const_mul B
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hσ] with R hsmall hR hgap b hb p q hp hq
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hratio : R / Lw d R = R ^ (-d.ζ) := by
    calc
      R / Lw d R = R ^ (1 : ℝ) / R ^ (1 + d.ζ) := by rw [Real.rpow_one, Lw]
      _ = R ^ (-d.ζ) := by rw [← Real.rpow_sub hR]; ring_nf
  have htime : |b / Lw d R| ≤ σ := by
    rw [abs_div, abs_of_pos hL]
    calc
      _ ≤ B * R / Lw d R := div_le_div_of_nonneg_right hb hL.le
      _ = B * R ^ (-d.ζ) := by rw [← hratio, mul_div_assoc]
      _ ≤ σ := hsmall.le
  obtain ⟨hpos, hsep⟩ := opticalPacket_frequency_separation
    (div_pos d.positive.2.1 hR) hgap hp hq
  have hp0 : 0 ≤ p := (div_nonneg (div_pos d.positive.2.1 hR).le (by norm_num)).trans hp.1
  have hLpos : 0 < |Lw d R * p| + |Lw d R * q| := by
    rw [abs_mul, abs_mul, abs_of_pos hL, ← mul_add]
    exact mul_pos hL hpos
  have hLsep : 1 / 10 * (|Lw d R * p| + |Lw d R * q|) ≤ |Lw d R * p - Lw d R * q| := by
    rw [abs_mul, abs_mul, abs_of_pos hL, ← mul_add, ← mul_sub, abs_mul, abs_of_pos hL]
    calc
      _ = Lw d R * ((|p| + |q|) / 10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsep hL.le
  have hbound := h (b / Lw d R) htime (Lw d R * p) (Lw d R * q) hLpos hLsep
  rw [opticalLeakageKernel_congr (normalizedDrivenAperture_eq hR hS hgap hgS)]
  simpa only [a, abs_mul, abs_of_pos hL, abs_of_nonneg hp0, ← mul_add] using hbound

variable {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀}

/-- The proved spectral margins of the actual packet give the support
required by the off-plateau kernel comparison on every date. -/
theorem drivenPacket_frequency_support (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    tsupport (packet L u q) ⊆ Icc (gap d R / 2) (bandwidth R + gap d R / 2) := by
  have h := packet_price_bounds hR u
  refine (packet_band_interval L hR u q).trans (Icc_subset_Icc ?_ ?_)
  · linarith [h.1]
  · linarith [h.2]

end QG.Scalar.Records
