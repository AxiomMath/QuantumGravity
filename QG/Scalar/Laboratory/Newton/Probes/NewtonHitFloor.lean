import QG.Canonical.CarrierLabels
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitCentres

/-! Scale-independent squared energy-norm floors at the two fitted endpoints. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open QG.Scalar.Geometry (lower_X xNorm_zero)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private amplitude_congr xWeight_congr xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option autoImplicit false

private theorem newton_hit_centre_energy_floor {c : Constants} (A : Shear c)
    {target : Amp} (ht : X 2 target) (hp : 0 < normAmp target) :
    ∃ b > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ {L : ℝ} (hL : 0 < L) {f : Amp}, Amplitude f → X 2 (toEnergy c f) →
        xNorm 2 (toEnergy c f - target) ≤ η →
        let u := toEnergy c (responseLargeKickCenterLabel A hL f)
        Amplitude u → b ≤ normAmp u ^ 2 := by
  obtain ⟨G, _, hAnnular, hCentres⟩ := newton_hit_centres A
  obtain ⟨g, hg, _, δ, hδ, η, hη, hMargin⟩ := hCentres target ht hp
  let D := normAmp g + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  refine ⟨(δ / D) ^ 2, sq_pos_of_pos (div_pos hδ hD), η, hη, ?_⟩
  intro L hL f hf hfX hClose u hu
  have hPair : δ ≤ normAmp u * normAmp g :=
    (hMargin hL hf hfX hu hClose).trans
      ((Complex.abs_re_le_norm _).trans (pair_bound hu (hAnnular g hg).1))
  have hNorm : δ / D ≤ normAmp u :=
    (div_le_iff₀ hD).mpr (hPair.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)))
  exact pow_le_pow_left₀ (div_nonneg hδ.le hD.le) hNorm 2

/-- A nonzero launch datum supplies a positive floor at its fitted entry,
uniformly over every positive scale. -/
theorem newton_hit_entry_floor {c : Constants} (A : Shear c) {z : Label}
    (hz : 0 < normAmp (energyData c z)) :
    ∃ b > (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L),
      let x := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
      Amplitude (toEnergy c x) → b ≤ normAmp (toEnergy c x) ^ 2 := by
  have hX := Canonical.CarrierLabels.smoothLabels c z 2
  obtain ⟨b, hb, η, hη, hFloor⟩ := newton_hit_centre_energy_floor A hX hz
  refine ⟨b, hb, ?_⟩
  intro L hL
  refine hFloor hL (amplitude_valid c.quantum z) hX ?_
  change xNorm 2 (energyData c z - energyData c z) ≤ η
  simpa only [sub_self, xNorm_zero] using hη.le

/-- A nonzero smooth terminal datum supplies a uniform floor at every
fitted exit from a fixed order-six neighbourhood. -/
theorem newton_hit_exit_floor {c : Constants} (A : Shear c) {target : Amp}
    (ht : SmoothEnergy target) (hp : 0 < normAmp target) :
    ∃ b > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ {L : ℝ} (hL : 0 < L) {Y : Amp}, X 6 Y → Amplitude (toAmp c Y) →
        xNorm 6 (Y - target) ≤ η →
        let y := responseLargeKickCenterLabel A hL (toAmp c Y)
        Amplitude (toEnergy c y) → b ≤ normAmp (toEnergy c y) ^ 2 := by
  obtain ⟨b, hb, η, hη, hFloor⟩ := newton_hit_centre_energy_floor A (ht 2) hp
  refine ⟨b, hb, η, hη, ?_⟩
  intro L hL Y hY hAmp hClose
  have hEq := toEnergy_toAmp c Y
  have hX : X 2 (toEnergy c (toAmp c Y)) :=
    (amplitude_congr (xWeight_congr hEq)).mpr (lower_X (by decide : 2 ≤ 6) hY).1
  have hDiff : toEnergy c (toAmp c Y) - target =ᵐ[volume] Y - target :=
    hEq.mono fun k hk => by simp only [Pi.sub_apply, hk]
  have hNear : xNorm 2 (toEnergy c (toAmp c Y) - target) ≤ η :=
    (xNorm_congr hDiff).trans_le
      ((lower_X (by decide : 2 ≤ 6) (x_sub hY (ht 6))).2.trans hClose)
  exact hFloor hL hAmp hX hNear

end QG.Scalar.Laboratory
