import QG.Scalar.Fields.Transfers.MovingAdditiveWeights
import QG.Scalar.Fields.Newton.Readings.NewtonJetLine
import QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadRestriction

/-! The first variation of a smooth function of the pulled physical readings. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Dynamics.Radiation
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A common label bound for the coordinate Stone lines yields the
first-direction price at any order. -/
theorem high_read_centre_weighted (c : Constants) {d : ℕ}
    (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (u : Fin d → Amp)
    (B : Fin d → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1)))
    (hLine : ∀ j, BroadLine c (u j) (B j)) (p : ℕ) {D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hJet : ‖iteratedFDeriv ℝ 1 g x‖ ≤ M)
    (hLabel : ∀ j, normAmp (weightAmp (labelWeight p) (u j)) ≤ D) :
    Amplitude (weightAmp (labelWeight p) (newtonReadDirection g x u)) ∧
      normAmp (weightAmp (labelWeight p) (newtonReadDirection g x u)) ≤ (d : ℝ) * M * D :=
  newton_read_direction_weighted g x u p hD hM hJet (fun j => (hLine j).weighted p) hLabel

/-- The actual composed reading has the first-direction derivative and
Stone graph on the joint core, with the order-321 label price. -/
theorem high_read_centre (c : Constants) {d : ℕ}
    (g : (Fin d → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g)
    {L r κ : ℝ} (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ)
    (w : Fin d → Space3 → ℝ) (hw : ∀ j, Measurable (w j))
    (hW : ∀ j k, |w j k| ≤ κ * (c.hbar * ‖k‖))
    {f : Amp} (hf : Amplitude f) (hfW : Amplitude (weightAmp (labelWeight 1) f))
    (B : Fin d → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1)))
    {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) :
    let x (j : Fin d) := newtonReading f L r (w j)
    let u (j : Fin d) := Complex.I • weightAmp (newtonPulledWeight L r (w j)) f
    (∀ j, BroadLine c (u j) (B j)) →
    ‖iteratedFDeriv ℝ 1 g x‖ ≤ M →
    (∀ j, normAmp (weightAmp (labelWeight 321) (u j)) ≤ D) →
    NewtonJetLine completedSectors f (fun a => g (fun j => newtonReading a L r (w j)))
      (newtonReadDirection g x u) (newtonReadLayer g x B 1) ((d : ℝ) * M * D) := by
  intro x u hLine hJet hLabel
  have hu (j : Fin d) : Amplitude (u j) := (hLine j).amplitude
  choose X hX hGraph using fun j => (hLine j).action
  refine ⟨newton_read_direction_amplitude g x u hu, ?_,
    (high_read_centre_weighted c g x u B hLine 321 hD hM hJet hLabel).2,
    newton_read_line completedSectors g x u B X hX hGraph hu, ?_⟩
  · intro p
    let n (j : Fin d) := normAmp (weightAmp (labelWeight p) (u j))
    have hn (j : Fin d) : 0 ≤ n j := Real.sqrt_nonneg _
    exact (high_read_centre_weighted c g x u B hLine p
      (Finset.sum_nonneg (fun j _ => hn j)) hM hJet
      (fun j => Finset.single_le_sum (f := n) (fun i _ => hn i) (Finset.mem_univ j))).1
  · intro h hh hhW
    have hPulled {a : Amp} (ha : Amplitude a)
        (haW : Amplitude (weightAmp (labelWeight 1) a)) (j : Fin d) :
        Amplitude (weightAmp (newtonPulledWeight L r (w j)) a) := by
      obtain ⟨hm, hd, _⟩ := newton_pulled_weight (c := c) hL hr (hw j) (hW j)
      exact (moving_amplitude_energy_domination hm (by positivity) hd ha
        (selectedReceiver_freeLabel ha haW)).1
    exact newton_read_direction_derivative g hg hf hh L r w
      (hPulled hf hfW) (hPulled hh (hhW 1))

end QG.Scalar.Fields
