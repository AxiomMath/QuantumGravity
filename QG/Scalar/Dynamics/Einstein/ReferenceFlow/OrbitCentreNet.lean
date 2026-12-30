import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseAnnularApprox
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! Fixed annular approximants to a convergent family of energy centres. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add)
open QG.Scalar.Laboratory (newton_energy_label)
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- One annular amplitude of uniformly bounded norm approximates the entire tail in order two. -/
theorem orbit_centre_net {c : Constants} {L : ℕ → ℝ} {y : ℕ → Amp} {u : Amp}
    (hy : ∀ n, SmoothEnergy (y n)) (hb : BroadEntry c L (fun _ => 1) (fun n => toAmp c (y n)))
    (hu : SmoothEnergy u) (h : Tendsto (fun n => xNorm 2 (y n - u)) atTop (𝓝 0)) :
    ∃ B ≥ (0:ℝ), ∀ ε > (0:ℝ), ∃ f, Annular f ∧ normAmp f ≤ B ∧
      ∀ᶠ n in atTop, xNorm 2 (y n - toEnergy c f) ≤ ε := by
  obtain ⟨D,hD,hSize⟩ := hb.input.size 3
  refine ⟨D+1,add_nonneg hD zero_le_one,?_⟩
  intro ε hε
  have hTail := h.eventually_lt_const (show 0 < ε/3 by positivity)
  obtain ⟨j,hj,hjSize⟩ := (hTail.and hSize).exists
  let g := toAmp c (y j)
  have hg : Amplitude g := hb.input.valid j
  have hgW : Amplitude (weightAmp (labelWeight 3) g) := hb.input.weighted j 3
  have hgNorm : normAmp g ≤ D :=
    (bare_norm_le_weighted hg 3 hgW).trans (by simpa only [abs_one, mul_one] using hjSize)
  obtain ⟨f,hAnnular,hNear⟩ := response_annular_approx 3 hg hgW
  have hs : 0 < Real.sqrt c.hbar := Real.sqrt_pos.mpr c.quantum
  let η := min 1 ((ε/3)/Real.sqrt c.hbar)
  have hη : 0 < η := lt_min zero_lt_one (div_pos (by positivity) hs)
  obtain ⟨p,hp⟩ := (hNear.eventually_lt_const hη).exists
  have hf := (hAnnular p).1
  have hDiff : Amplitude (f p - g) := amplitude_sub hf hg
  have hDiffW : Amplitude (weightAmp (labelWeight 3) (f p - g)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (response_annular_label_weight (hAnnular p) 3) hgW
  have hNorm : normAmp (f p - g) ≤ 1 :=
    (bare_norm_le_weighted hDiff 3 hDiffW).trans (hp.le.trans (min_le_left ..))
  have hEnergy := newton_energy_label c 2 hDiff hDiffW
  have hEnergyBound : xNorm 2 (toEnergy c (f p - g)) ≤ ε/3 :=
    hEnergy.2.trans ((mul_le_mul_of_nonneg_left (hp.le.trans (min_le_right ..)) hs.le).trans_eq
      (mul_div_cancel₀ _ hs.ne'))
  have hFNorm : normAmp (f p) ≤ D+1 := by
    calc
      _ = normAmp (g + (f p - g)) := by congr 1; abel
      _ ≤ normAmp g + normAmp (f p - g) := normAmp_add_bound hg hDiff
      _ ≤ _ := add_le_add hgNorm hNorm
  refine ⟨f p,hAnnular p,hFNorm,?_⟩
  filter_upwards [hTail] with n hn
  have hSub : toEnergy c (f p - g) = toEnergy c (f p) - toEnergy c g := by
    funext k
    exact smul_sub _ _ _
  have hCompare : y n - toEnergy c (f p) =ᵐ[volume] (y n - y j) - toEnergy c (f p - g) := by
    rw [hSub]
    filter_upwards [toEnergy_toAmp c (y j)] with k hk
    change toEnergy c g k = y j k at hk
    simp only [Pi.sub_apply, hk]
    abel
  have hTriangle : xNorm 2 (y n - y j) ≤ xNorm 2 (y n - u) + xNorm 2 (y j - u) := by
    rw [← sub_sub_sub_cancel_right (y n) (y j) u]
    exact xNorm_sub_le_add (x_sub (hy n 2) (hu 2)) (x_sub (hy j 2) (hu 2))
  calc
    _ = xNorm 2 ((y n - y j) - toEnergy c (f p - g)) := xNorm_eq_of_ae 2 hCompare
    _ ≤ xNorm 2 (y n - y j) + xNorm 2 (toEnergy c (f p - g)) :=
      xNorm_sub_le_add (x_sub (hy n 2) (hy j 2)) hEnergy.1
    _ ≤ (xNorm 2 (y n - u) + xNorm 2 (y j - u)) + ε/3 := add_le_add hTriangle hEnergyBound
    _ ≤ ε := by linarith only [hn,hj]

end QG.Scalar.Dynamics.Einstein
