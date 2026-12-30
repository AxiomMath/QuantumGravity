import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadSignedTranslate
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialEnergy
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! Translation invariance of the trial energy on the live mass collar. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (xNorm_translate)
open private pairAmp_translate_self from QG.Scalar.Geometry.Dirichlet.PositionOrbit

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- Every row on the live list eventually has sufficient width for the
full signed translation identity, uniformly on the mass collar. -/
theorem broad_trial_translate {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hs : SmallSignal L b)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n)) :
    ∀ᶠ n in atTop, ∀ y : Amp, SmoothEnergy y → Amplitude (toAmp c y) →
      (∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c y))) →
      L n*xNorm 0 y^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
        (33/32*(L n*xNorm 0 (toEnergy c (x n))^2)) →
      ∀ v, broadTrialEnergy S trial (L n) (DS.translate v y) = broadTrialEnergy S trial (L n) y := by
  obtain ⟨R, hWidth⟩ := eventually_atTop.mp
    ((trial.width.comp S.design.windows.unbounded).eventually_ge_atTop 1)
  let K := (31/16 : ℝ) * (c.mass * S.blocks.a)
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) S.blocks.a_pos.le)
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99/100)).comp hs.1).eventually_ge_atTop (K * R)
  filter_upwards [hs.1.eventually_gt_atTop 0, hFloor, hLive, hGrow] with n hL hFloor hLive hGrow
  let d := L n * xNorm 0 (toEnergy c (x n))^2
  have hd : 0 < d := (Real.rpow_pos_of_pos hL _).trans_le hFloor.2
  have hWidthLive (i : ℕ) (hi : i ∈ B n) : 1 ≤ ℓ (S.design.windows.stage (scale i)) := by
    have hScale : K * R < K * scale i := calc
      _ ≤ L n^(99/100 : ℝ) := hGrow
      _ ≤ d := hFloor.2
      _ < _ := ((hLive i).mp hi).2
    exact hWidth _ (lt_of_mul_lt_mul_left hScale hK).le
  intro y _ hf hw hBand v
  have hvBand : L n * xNorm 0 (DS.translate v y)^2 ∈ Icc (31/32*d) (33/32*d) := by
    simpa only [xNorm_translate] using hBand
  have hNorm : normAmp (DS.translate v y) = normAmp y := by
    simp only [normAmp, pairAmp_translate_self]
  have hToAmp : toAmp c (DS.translate v y) = DS.translate v (toAmp c y) := by
    funext k p
    simp only [toAmp, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, mul_left_comm]
  have hEnergy : X 2 (toEnergy c (toAmp c y)) := (newton_energy_label c 2 hf (hw 3)).1
  rw [broad_trial_energy_live S trial hL.le hd hLive hvBand,
    broad_trial_energy_live S trial hL.le hd hLive hBand, hNorm, hToAmp]
  apply congrArg (fun q : ℝ => normAmp y^2 + q)
  exact Finset.sum_congr rfl fun i hi =>
    broad_signed_translate S.design trial.stages v hL i (hWidthLive i hi) hEnergy hf

end QG.Scalar.Dynamics.Radiation
