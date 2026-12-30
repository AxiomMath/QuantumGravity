import QG.Scalar.Measurements.Survey.Rim.PilotChosenBands
import QG.Scalar.Measurements.Survey.Rim.PilotChosenDesign
import QG.Scalar.Measurements.Survey.Apparatus.PilotRegisteredArmInputs

/-! Canonical two-endpoint windows from the geometric banks and literal
registered flight. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources PilotSettings
open ScalarModel.Stations (levels ray)
open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- Install the number cut on the supplied banks and use the same register
on both powered intervals. The returned site keeps the original tensors,
oscillator frames and coefficient trajectories. -/
theorem exists_pilotChosenGrazingWindow (hL : 0 < L) (hC : 0 < C) {d D separation M : ℝ}
    {K : Fin 6 → ℝ} (B : PilotChosenBands N C d D separation K M)
    (design : Design) (i : Fin 6) (hi : 2 ≤ i.val) (disk : Fin 5) (prediction : P.box)
    (y p : ℝ → Space3) (start stop ε : ℝ) (h₀ : ℝ → ℝ)
    (E : Bool → BumpFrame w) (date : Bool → ℝ)
    (hGap : 1/C ≤ date true - date false)
    (hDate : ∀ side, date side ∈ Icc start stop)
    (hDates : ∀ side, bumpDates (design.endBump N i) (date side) ⊆ Icc start stop)
    (hDisjoint : Disjoint (bumpDates (design.endBump N i) (date false))
      (bumpDates (design.endBump N i) (date true)))
    (hWidth : design.width i < C)
    (hRay : ray (P.D prediction.val).g 0 stop y p)
    (hDepth : b - ‖y 0‖ = design.depth/N)
    (hDepthBounds : 1/C ≤ design.depth ∧ design.depth ≤ C)
    (hNorm : ‖p 0‖ = K i) (hInward : ⟪y 0,p 0⟫_ℝ < 0)
    (hSine : 1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K i))^2 = design.grazingSine^2/N)
    (hSineBounds : 1/C ≤ design.grazingSine^2 ∧ design.grazingSine^2 ≤ C)
    (hDisk : ∃ η > (0:ℝ), ∀ t ∈ Icc start stop,
      K i/C ≤ ‖p t‖ ∧ ‖p t‖ ≤ C*K i ∧
      Metric.ball (StationPlacement.direction (y t)) η ⊆ (P.disks disk).region)
    (hSize : ∀ side, 0 < (E side).n ∧ ((E side).n : ℝ) ≤ C*(N:ℝ)^(3/4:ℝ))
    (hFrame : ∀ side j, (E side).frame.q j = dilate L ((E side).q (K i) j) ∧
      (E side).frame.p j = dilate L ((E side).p (K i) j))
    (hTails : ∀ side j,
      let G := P.D prediction.val
      let d₀ := date side
      tensorSite ((E side).tensor j) ⊆ Metric.ball (y d₀) (C/N) ∧
      frequencyTail ε (pairedCarriers (p d₀) (C*K i/N)) ((E side).q (K i) j) ∧
      frequencyTail ε (pairedCarriers (p d₀) (C*K i/N)) ((E side).p (K i) j) ∧
      angularTail H ε (B.bands i) ((E side).q (K i) j) ∧
      angularTail H ε (B.bands i) ((E side).p (K i) j) ∧
      StationPlacement.fits G G.domain (Ioc 0 G.rim) (P.disks disk) (C*b/N)
        (bumpDates (design.endBump N i) d₀) (fun _ => tensorSite ((E side).tensor j)))
    (coefficients : (side : Bool) → ℝ → Fin (E side).n → Bool → ℝ)
    (hMatch : ∀ side t, t ∈ bumpDates (design.endBump N i) (date side) →
      (E side).coefficients t = coefficients side t)
    (hRegular : ∀ side t, t ∈ bumpDates (design.endBump N i) (date side) →
      ContDiffAt ℝ 1 (coefficients side) t)
    (hOffset : ∀ side t, t ∈ bumpDates (design.endBump N i) (date side) →
      2 * ‖grazingQuadratureVector ((E side).coefficients t)‖ * Real.sqrt C ≤ design.offset i) :
    let F := fun side => pilotEndpointNumberCut (E side) (C * levels N i (K i))
    ∃ a : Arm w L,
      a.start = start ∧ a.stop = stop ∧
      Window P disk N C (K i) ε h₀ design i a prediction (y 0,p 0)
        (.grazing y p (design.endBump N i) date F) (B.bands i) ∧
      a.P = ⌊(N : ℝ)^(7/4:ℝ)⌋₊ ∧
      (∀ j, ContDiff ℝ 1 (a.H j)) ∧
      a.sample = pilotRegisterSample ∧
      (∀ j : Fin a.P, a.weights j = pilotRegisterSample ((j.val : ℝ) / a.P) /
        Real.sqrt (∑ k : Fin a.P, pilotRegisterSample ((k.val : ℝ) / a.P)^2)) := by
  dsimp only
  have hGapPos : 0 < 1/C := by positivity
  have hOrder : date false < date true := sub_pos.mp (hGapPos.trans_le hGap)
  have hStart : start ≤ date false := (hDate false).1
  have hStop : date true ≤ stop := (hDate true).2
  have hForward : start < stop := hStart.trans_lt (hOrder.trans_le hStop)
  obtain ⟨a, haStart, haStop, haP, hCount, hPair, haOffset, hPowered, hSmooth, hSample, hWeights⟩ :=
    exists_pilotRegisteredGrazingArm hL B.sampleThreshold design i hi hC.le
      (B.carrierPositive i) (B.carrierUpper i) hForward E date hOrder hDates hDisjoint
      coefficients hMatch hRegular hOffset
  have hN : 0 < N := (by decide : 0 < 2).trans_le ((le_max_left _ _).trans B.sampleThreshold)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ : 1/C ≤ a.stop - a.start := by linarith
  have hDepth' : 1/(C*N) ≤ b - ‖y 0‖ ∧ b - ‖y 0‖ ≤ C/N := by
    rw [hDepth, ← div_div]
    exact ⟨div_le_div_of_nonneg_right hDepthBounds.1 hn.le,
      div_le_div_of_nonneg_right hDepthBounds.2 hn.le⟩
  have hSine' : 1/(C*N) ≤ 1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K i))^2 ∧
      1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K i))^2 ≤ C/N := by
    rw [hSine, ← div_div]
    exact ⟨div_le_div_of_nonneg_right hSineBounds.1 hn.le,
      div_le_div_of_nonneg_right hSineBounds.2 hn.le⟩
  let F := fun side => pilotEndpointNumberCut (E side) (C * levels N i (K i))
  have hEndpoint (side : Bool) : EndpointWindow P disk N C (K i) ε a prediction y p
      (design.endBump N i) (date side) (F side) (B.bands i) := by
    refine ⟨by simpa only [haStart, haStop] using hDate side,
      by simpa only [haStart, haStop] using hDates side, (hSize side).1, (hSize side).2,
      hFrame side, ?_, ?_, hTails side⟩
    · intro t ht
      obtain ⟨hc, hspan, haxis, hlinear⟩ := hPowered side t ht
      exact ⟨hc, hspan, haxis, by rw [hc] at hlinear; exact hlinear⟩
    · intro n v
      have hColumn := (pilotGrazing_numberCut_inputs E N i C (K i)).2 side n v
      simpa only [haP, Nat.cast_sum, F] using hColumn
  refine ⟨a, haStart, haStop, ?_, hCount, hSmooth, hSample, hWeights⟩
  exact ⟨haP, (B.frequencyBounds i).1, (B.frequencyBounds i).2,
    (B.bandBounds i).1, (B.bandBounds i).2, hEndpoint, hi, hτ, hPair, hGap,
    pilotChosenEndBump_support design hN i hWidth, hDisjoint, haStop.symm ▸ hRay, rfl, rfl,
    hDepth'.1, hDepth'.2, hNorm, hInward, hSine', by simpa only [haStart, haStop] using hDisk,
    rfl, hDepth, hSine, haOffset⟩

end QG.Scalar.Measurements.Stations
