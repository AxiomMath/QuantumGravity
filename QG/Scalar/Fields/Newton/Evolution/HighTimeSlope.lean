import QG.Scalar.Fields.Newton.Spin.HighRawOrder
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedGenerator
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

/-! Identify the physical time label using the first variation on Schwartz tests. -/

noncomputable section

open Filter Set
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Laboratory (newtonSignedLabel newton_signed_label_free newton_signed_label_pair newton_label_separation)
open QG.Scalar.Geometry (toEnergy_X_two)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "CoreJ" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert


/-- Only the energy gradient of the interaction is supplied. It fixes
the time insertion on every input in the first free domain. -/
theorem high_time_slope {y g D : Amp} {a : Amp → ℝ} {U : EndJ} {K : ℝ}
    (hy : SmoothEnergy y) (h : NewtonJetLine completedSectors (toAmp c y) a D U K)
    (hg : X 2 g) (hd : ∀ z : Label, let u := amplitude c.hbar z
      HasDerivAt (fun r : ℝ => a (toAmp c y + r • u)) (2 * (pairAmp g (toEnergy c u)).re) 0) :
    Amplitude (toEnergy c (y+g)) ∧
      Complex.I • toEnergy c (y+g) =ᵐ[volume]
        Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (toAmp c y) + D := by
  have hE : toEnergy c (y+g) = toEnergy c y + toEnergy c g := by
    funext k
    exact smul_add _ (y k) (g k)
  have hg' := (toEnergy_X_two c hg).1
  rw [hE,smul_add]
  refine ⟨amplitude_add (toEnergy_X_two c (hy 2)).1 hg',?_⟩
  have hD : newtonSignedLabel c g =ᵐ[volume] D := by
    apply newton_label_separation c.quantum (amplitude_smul _ hg') h.valid
    intro z
    have he := (hd z).unique (h.deriv _ (amplitude_valid c.quantum z)
      (fun i => weighted_amplitude_valid i c.quantum z))
    rw [← newton_signed_label_pair] at he
    exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) he
  have hFree : newtonSignedLabel c y =ᵐ[volume]
      QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel c.hbar (toAmp c y) := by
    rw [← newton_signed_label_free]
    filter_upwards [toEnergy_toAmp c y] with k hk
    change Complex.I • (Real.sqrt (c.hbar * ‖k‖) • y k) =
      Complex.I • (Real.sqrt (c.hbar * ‖k‖) • toEnergy c (toAmp c y) k)
    rw [hk]
  exact hFree.add hD

/-- Choose the actual first coefficient at the incident centre with
subpower label prices in the logarithm at every fixed order. -/
theorem HighExpansion.priced_line {L : ℕ → ℝ} {y : ℕ → Amp}
    {T : ℕ → Op completedHilbert} {a : ℕ → Amp → ℝ} {U Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c {0} L (fun n _ => y n) T a U Q) :
    ∃ (D : ℕ → Amp) (K : ℕ → ℝ),
      (∀ᶠ n in atTop, NewtonJetLine completedSectors (toAmp c (y n)) (a n) (D n) (U n 0) (K n)) ∧
      ∀ i, subpower atTop (Real.log ∘ L) (fun n => normAmp (weightAmp (labelWeight i) (D n))) 0 := by
  obtain ⟨C,hC,hLine⟩ := h.line
  let P (n : ℕ) (g : Amp) := NewtonJetLine completedSectors (toAmp c (y n)) (a n) g (U n 0) (C n 321) ∧
    ∀ i, normAmp (weightAmp (labelWeight i) g) ≤ C n i
  have hExists : ∀ᶠ n in atTop, ∃ g, P n g := hLine.mono fun _ hn => hn 0 (mem_singleton _)
  choose! D hd using fun n (hn : ∃ g, P n g) => hn
  have hd := hExists.mono hd
  refine ⟨D,fun n => C n 321,hd.mono fun _ hn => hn.1,fun i => ?_⟩
  intro ξ hξ
  filter_upwards [hd,hC i ξ hξ] with n hn hc
  rw [abs_of_nonneg (show 0 ≤ normAmp (weightAmp (labelWeight i) (D n)) from Real.sqrt_nonneg _)]
  exact (hn.2 i).trans ((le_abs_self _).trans hc)

/-- Choose the actual first coefficient at the incident centre with
polynomial free prices at every fixed order. -/
theorem HighExpansion.time_line {L : ℕ → ℝ} {y : ℕ → Amp}
    {T : ℕ → Op completedHilbert} {a : ℕ → Amp → ℝ} {U Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c {0} L (fun n _ => y n) T a U Q) (hL : Tendsto L atTop atTop) :
    ∃ (D : ℕ → Amp) (K : ℕ → ℝ),
      (∀ᶠ n in atTop, NewtonJetLine completedSectors (toAmp c (y n)) (a n) (D n) (U n 0) (K n)) ∧
      ∀ i, ∀ᶠ n in atTop, normAmp (weightAmp (labelWeight i) (D n)) ≤ L n := by
  obtain ⟨D,K,hD,hB⟩ := h.priced_line
  refine ⟨D,K,hD,fun i => ?_⟩
  simpa only [Real.rpow_one] using high_log_price hL (hB i) one_pos

end QG.Scalar.Fields
