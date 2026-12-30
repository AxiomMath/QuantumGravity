import QG.Scalar.BlackHoles.Records.OpticalTransport.ActiveOpeningTransport
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltPropagation

/-! Uniform estimates for the actual active wave and every occupied compact column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.RelayBank
open Canonical.BH.Driven (Refinement)
open private sqrt_le_scaled_rpow from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightBeltCapture

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
  {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {H : Harmonics}
  {u : t.Port} {q y δ : ℝ}

/-- Radial and occupied-column estimates on the original opening, with
one installed vacuum remainder used at every occupation. -/
structure TransportedOpeningColumns (A : Opening x H L u q y δ) (f : Wave) (ε : ℝ) where
  scale : ℝ
  scale_pos : 0 < scale
  activeUnit : unitWave (openingRadialWave A scale)
  comparisonUnit : unitWave f
  radialError : ‖radialLp activeUnit.1 - radialLp comparisonUnit.1‖ ≤ ε
  remainder : A.frame.rem.E
  vacuum : A.frame.V 0 remainder = A.control.put x.F.o
  norm_remainder : ‖remainder‖ = ‖x.F.o‖
  columnError : ∀ n, ∃ w, nWave x H (t.lineAt u) f n w ∧
    ‖A.frame.V (axisOccupation A.active n) remainder - w‖ ≤
      δ * (Real.sqrt ((1 + (n : ℝ)) ^ 3) * ‖remainder‖) + (n : ℝ) * ε

/-- On either sending or receiving calendar, the active unit radial
wave and all installed active occupations admit the same normalized
transported comparison. The arbitrary-order bound is on the radial
norm, with the indicated occupation factor and compact conjugation cost. -/
theorem eventually_drivenFlight_activeOpening_columns (d : Mesh) (U : Refinement) (B M : ℝ) :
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
            let f := normalizedCutTransport L hR (L.m q) (packet_positiveBand L hR u q)
            Nonempty (TransportedOpeningColumns A f (C * R ^ (-M))) := by
  let P := max M 1
  have hPM : M ≤ P := le_max_left _ _
  have hP : 0 < P := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨C₁, hC₁, hflow⟩ := eventually_drivenFlight_projected d U B M
  obtain ⟨C₃, hC₃, hopen⟩ := eventually_drivenFlight_opening_graph d U B (2 * M) 0
  obtain ⟨C₄, hC₄, hfreq⟩ := eventually_drivenFlight_frequency_tails d U B (2 * P) 0
  have hsmall : ∀ᶠ R : ℝ in atTop, Real.sqrt C₄ * R ^ (-P) < 1 := by
    have h := (tendsto_rpow_neg_atTop hP).const_mul (Real.sqrt C₄)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds zero_lt_one)
  refine ⟨2 * (C₁ + Real.sqrt C₃ + Real.sqrt C₄), by positivity, ?_⟩
  filter_upwards [hflow, hopen, hfreq, hsmall, eventually_ge_atTop (1 : ℝ)]
    with R hflow hopen hfreq hsmall hR₁
  intro F s₀ t hR hgap optics hmass
  dsimp only
  let L := drivenRoute t U hR optics
  intro u q y hdate c x H δ A
  let hf := packet_positiveBand L hR u q
  let b := L.m q
  have hm (r : ℝ) : 0 ≤ L.m r := (delayedEnergy_law t U hR).2.2 r |>.1
  have hq : q ∈ Icc (relayLaunchFirst t u) (L.recv u) := by
    rcases hdate with ⟨_, hq⟩ | ⟨_, hq⟩
    · exact ⟨hq.1, hq.2.trans (relayReceive_margin L hR hm u).le⟩
    · exact ⟨(relayLaunch_margin t hR u).2.le.trans
        ((relayRead_margin L hR hm u).1.trans hq.1), hq.2⟩
  have h₁ := hflow t hR hgap optics hmass u q hq
  have h₃ := sqrt_le_scaled_rpow hC₃ hR (hopen t hR hgap optics hmass u q y hdate A).2
  have h₄ := sqrt_le_scaled_rpow hC₄ hR (hfreq t hR hgap optics hmass u q).2
  have h₄' := h₄.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR₁ (neg_le_neg hPM)) (Real.sqrt_nonneg _))
  obtain ⟨hw, hnear⟩ := normalizedCutTransport_compare L hR b
    (packet_unitWave L hR u q) (h₄.trans_lt hsmall)
  obtain ⟨a, ha, hu, v₀, hv₀, hvnorm, hcol⟩ := compactOpening_activeCompare A
  let g := opticalTransportSpectrumLp L.slit hR b hf
  have hrad := openingActive_transport_error A hR a ha hu
  have htransport : ‖radialLp hu.1 - g‖ ≤
      2 * (C₁ * R ^ (-M) + Real.sqrt C₃ * R ^ (-M)) :=
    hrad.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) (by norm_num))
  have hcut : ‖radialLp hw.1 - g‖ ≤ 2 * (Real.sqrt C₄ * R ^ (-M)) :=
    hnear.trans (mul_le_mul_of_nonneg_left h₄' (by norm_num))
  have hradial : ‖radialLp hu.1 - radialLp hw.1‖ ≤
      2 * (C₁ + Real.sqrt C₃ + Real.sqrt C₄) * R ^ (-M) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ g _).trans ?_
    rw [norm_sub_rev g (radialLp hw.1)]
    linarith only [htransport, hcut]
  refine ⟨⟨a, ha, hu, hw, hradial, v₀, hv₀, hvnorm, fun n => ?_⟩⟩
  obtain ⟨w, hw', hb⟩ := hcol hw n
  exact ⟨w, hw', hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hradial (Nat.cast_nonneg n)) _)⟩

end QG.Scalar.Records
