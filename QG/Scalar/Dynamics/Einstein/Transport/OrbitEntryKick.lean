import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedKick
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! Broad entry data under representative changes and addition of impulses. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (legEnergy)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private toAmp_add from QG.Scalar.Fields.Operators.Restart
open private kick_toAmp from QG.Scalar.Dynamics.Einstein.MarkedWords.CutKick

set_option autoImplicit false

/-- Changing the amplitude representative preserves the entry bounds at the
same scale and strength. -/
theorem orbit_entry_congr {c : Constants} {L b : ℕ → ℝ} {x y : ℕ → Amp}
    (hx : BroadEntry c L b x) (he : ∀ n, x n =ᵐ[volume] y n) : BroadEntry c L b y := by
  have hWeight (n m : ℕ) :
      weightAmp (labelWeight m) (x n) =ᵐ[volume] weightAmp (labelWeight m) (y n) :=
    (he n).mono fun k hk => congrArg (fun a : Component → ℂ => (labelWeight m k : ℂ) • a) hk
  obtain ⟨K, hK, hBounds⟩ := hx.intervals
  refine ⟨⟨fun n => (amplitude_congr (he n)).mp (hx.input.valid n),
    fun n m => (amplitude_congr (hWeight n m)).mp (hx.input.weighted n m), ?_⟩, ⟨K, hK, ?_⟩⟩
  · intro m
    obtain ⟨D, hD, hSize⟩ := hx.input.size m
    exact ⟨D, hD, hSize.mono fun n hn => (normAmp_congr (hWeight n m)).symm.trans_le hn⟩
  · filter_upwards [hBounds] with n hn lo hi h₀ h₁ h₂ h₃
    let S := legEnergy c ⁻¹' Icc lo hi
    have hInterval : S.indicator (toEnergy c (x n)) =ᵐ[volume]
        S.indicator (toEnergy c (y n)) := by
      classical
      filter_upwards [he n] with k hk
      simp only [Set.indicator_apply, toEnergy, weightedAmp, hk]
    exact (normAmp_congr hInterval).symm.trans_le (hn lo hi h₀ h₁ h₂ h₃)

/-- Adding a label's energy data gives the sum of the two entry amplitudes. -/
theorem orbit_entry_kick {c : Constants} {L b : ℕ → ℝ} {y : ℕ → Amp} {z : ℕ → Label}
    (hy : BroadEntry c L b (fun n => toAmp c (y n)))
    (hz : BroadEntry c L b (fun n => amplitude c.hbar (z n))) :
    BroadEntry c L b (fun n => toAmp c (y n + energyData c (z n))) := by
  simpa only [toAmp_add, kick_toAmp] using hy.add hz

/-- Converting to energy coordinates and back preserves the broad entry data. -/
theorem orbit_entry_energy {c : Constants} {L b : ℕ → ℝ} {p : ℕ → Amp}
    (hp : BroadEntry c L b p) : BroadEntry c L b (fun n => toAmp c (toEnergy c (p n))) :=
  orbit_entry_congr hp (fun n => (toAmp_toEnergy c (p n)).symm)

end QG.Scalar.Dynamics.Einstein
