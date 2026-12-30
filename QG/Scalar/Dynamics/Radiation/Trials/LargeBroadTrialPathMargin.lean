import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialArc
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadRotatedStrict
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialMargin
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialRay
import QG.Scalar.Fields.Newton.Evolution.HighLiveTransfer

/-! The fitted trial margin holds at every date of the signed arc. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Witness QG.Approximation Canonical Einstein
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Geometry (xNorm_eq_of_ae)

open private high_live_uniform_date from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve
open private high_arc_representative from QG.Scalar.Fields.Newton.Evolution.HighLiveTransfer
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hG : BroadTrialEstimate S trial)

include windows hRate hW hG

theorem broad_trial_path_margin {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t : ℝ} {u : Amp} {δ : ℝ}
    (hs : SmallSignal L b) (hδ : 0 < δ) (hu : Annular u) (hne : ¬ u =ᵐ[volume] 0)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B y g t)
    (hFirst : ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      xNorm m (toEnergy c (freeFlight (t-s) (toAmp c (y n s))) -
        b n • freeFlight t (toEnergy c u)) ≤
        C * (broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2)) :
    ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t,
      ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤ L n*xNorm 0 (y n q)^2 +
        L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i) := by
  classical
  apply high_live_uniform_date
  intro r
  let s (n : ℕ) := if r n ∈ uIcc (0 : ℝ) t then r n else 0
  have hsDate (n : ℕ) : s n ∈ uIcc (0 : ℝ) t := by
    by_cases hr : r n ∈ uIcc (0 : ℝ) t
    · simpa only [s, ite_eq_left hr] using hr
    · simpa only [s, ite_eq_right hr] using (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 t)
  let z (n : ℕ) := toAmp c (y n (s n))
  let d (n : ℕ) := L n * xNorm 0 (toEnergy c (x n))^2
  have hz : BroadEntry c L b z := arc.entry s
  have hRound (n : ℕ) : toEnergy c (z n) =ᵐ[volume] y n (s n) := toEnergy_toAmp c _
  have hNear : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      xNorm 0 (toEnergy c (freeFlight (t-s n) (z n)) - b n • freeFlight t (toEnergy c u)) ≤
        C * (broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2) := by
    obtain ⟨C, hC, hCn⟩ := hFirst 0
    exact ⟨C, hC, hCn.mono fun n hn => hn (s n) (hsDate n)⟩
  have hDef := broad_rotated_strict hs hδ S.blocks.a_pos hz hu hne hNear
  have hSize : ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, xNorm m (toEnergy c (z n)) ≤ C * |b n| := by
    intro m
    obtain ⟨K, hK, hKn⟩ := hz.input.size (m + 1)
    refine ⟨Real.sqrt c.hbar * K, mul_nonneg (Real.sqrt_nonneg _) hK, hKn.mono ?_⟩
    intro n hn
    have hLabel := newton_energy_label c m (hz.input.valid n) (hz.input.weighted n (m + 1))
    rw [mul_assoc]
    exact hLabel.2.trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
  have hBand : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ d n ∧
      HighLive (c.mass*S.blocks.a) (d n) (B n) ∧
      L n * xNorm 0 (toEnergy c (z n))^2 ∈ Icc (31/32*d n) (33/32*d n) := by
    filter_upwards [hFloor, hLive, arc.path] with n hFn hLn hPn
    refine ⟨hFn.2, hLn, ?_⟩
    rw [xNorm_eq_of_ae 0 (hRound n)]
    exact (hPn (s n)).2.2
  have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  have hRay := broad_trial_all S trial windows hRate hW hs hz
  have hMargin := broad_trial_margin S trial hG hs.1 hb hz.input.valid hz.input.weighted
    hSize hDef hBand hRay
  filter_upwards [hMargin] with n hn hIn
  have hFlux : flux (toEnergy c (z n)) = flux (y n (s n)) := by
    unfold flux
    exact integral_congr_ae ((hRound n).mono fun k hk => by simp only [hk, ScalarModel.sq])
  dsimp only at hn
  rw [hFlux, xNorm_eq_of_ae 0 (hRound n), high_arc_representative c (y n (s n))] at hn
  simpa only [s, ite_eq_left hIn] using hn

end QG.Scalar.Dynamics.Radiation
