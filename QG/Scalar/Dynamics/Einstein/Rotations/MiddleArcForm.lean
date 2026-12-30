import QG.Scalar.Dynamics.Einstein.Rotations.MiddleArc
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleHamiltonian
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleImaginary

/-! The free-energy form bound along the canonical middle trajectory. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Windows}
variable {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {I : ℕ → Finset ℕ}
    {L b : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- The free-energy imaginary form bound holds on the whole signed arc at
a common eventual threshold for each fixed order. -/
theorem MiddleArc.form (h : MiddleArc C w I L b x f) (hw : Scheduled W j₀ w)
    (hL : Tendsto L atTop atTop) (hr : ∀ n, b n ≤ openingRadius W 1 (L n))
    (p : ℕ) : ∀ᶠ n in atTop, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (toEnergy c (f n s)))) (A : EndJ),
        MiddleKernel C w (I n) hl hf A → BroadImaginary Jc Ec p A 1 := by
  obtain ⟨D,hD,hIn⟩ := h.entry.size (p+2)
  have hConstant : 0 ≤ 1+D := by positivity
  filter_upwards [hIn, h.drift (p+2) 1 one_pos,
    hL.eventually (middle_imaginary C hw p hConstant)] with n hn hd hForm
  intro s hs hl hf A hA
  have hW := h.weighted n s (p+2)
  have hx := h.entry.weighted n (p+2)
  have hΔ := hd s hs
  rw [weightAmp_sub] at hΔ
  have hSum := normAmp_add_bound (amplitude_sub hW hx) hx
  rw [sub_add_cancel] at hSum
  have hSize : normAmp (weightAmp (labelWeight (p+2)) (f n s)) ≤
      (1+D)*openingRadius W 1 (L n) := calc
    _ ≤ 1*b n + D*b n := hSum.trans (add_le_add hΔ hn)
    _ = (1+D)*b n := (add_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hr n) hConstant
  have hEq : weightAmp (labelWeight (p+2)) (toAmp c (toEnergy c (f n s))) =ᵐ[volume]
      weightAmp (labelWeight (p+2)) (f n s) :=
    (toAmp_toEnergy c (f n s)).mono fun k hk => by simp only [weightAmp, hk]
  have hy : SmoothEnergy (toEnergy c (f n s)) :=
    fun m => (newton_energy_label c m (h.valid n s) (h.weighted n s (m+1))).1
  exact hForm (I n) hl hf (broad_cubic_soft c hl hy hf) ((amplitude_congr hEq).mpr hW)
    ((normAmp_congr hEq).trans_le hSize) A hA

end QG.Scalar.Dynamics.Einstein
