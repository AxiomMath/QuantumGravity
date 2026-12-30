import QG.Scalar.Integration.Propagation.RegisteredAdditivePower
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! The additive and ordinary Stone columns for a single Newton readout. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private additive_stone_budget from QG.Scalar.Integration.Propagation.RegisteredAdditivePower
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

/-- The two exact readout columns preserve the common energy core and
each costs one input energy order. The linear Stone column has a
uniform bound proportional to the domination constant and the label norm. -/
theorem newton_read_columns {H : Hilbert} (S : Sectors H) (c : Constants) (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {κ : ℝ}, 0 < κ →
      ∀ {w : Space3 → ℝ} (hw : Measurable w), (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      let E := (S.fock c.hbar).energy
      ∃ (A : Module.End ℂ (movingEnergyCore E)) (X : Spectrum H)
          (B : Module.End ℂ (movingEnergyCore E)),
        Stone X (fun s => S.displacement (s • (Complex.I • weightAmp w f))) ∧
        (∀ v, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S))
          v.1 (A v).1) ∧
        (∀ v, Graph X.operator v.1 (B v).1) ∧
        ∀ m < n, movingCoreBound A m (m + 1) κ ∧
          movingCoreBound B m (m + 1) (C * κ * normAmp (weightAmp (labelWeight (n + 1)) f)) := by
  obtain ⟨C, _, hStone⟩ := additive_stone_budget (c := c) S (κ := 1) zero_le_one n
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro κ hκ w hw hW f hf hfW E
  obtain ⟨A, hA, hACost⟩ := movingCore_additive S c.quantum hw hκ.le hW
  let w₀ (k : Space3) := w k / κ
  have hw₀ : Measurable w₀ := hw.div_const κ
  have hW₀ (k : Space3) : |w₀ k| ≤ 1 * (c.hbar * ‖k‖) := by
    change |w k / κ| ≤ _
    rw [abs_div, abs_of_pos hκ, one_mul]
    exact (div_le_iff₀ hκ).2 ((hW k).trans_eq (mul_comm _ _))
  obtain ⟨X₀, B₀, hX₀, hB₀, hB₀Cost⟩ := hStone hw₀ hW₀ hf hfW
  let u₀ : Amp := Complex.I • weightAmp w₀ f
  let u : Amp := Complex.I • weightAmp w f
  have hu : Amplitude u := amplitude_smul Complex.I
    (moving_amplitude_energy_domination hw hκ.le hW hf (selectedReceiver_freeLabel hf (hfW 1))).1
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hu
  have hWeight : κ • weightAmp w₀ f = weightAmp w f := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
    rw [show κ * w₀ k = w k by
      change κ * (w k / κ) = w k
      rw [mul_comm, div_mul_cancel₀ _ hκ.ne']]
  have hLabel : κ • u₀ = u := by
    change κ • (Complex.I • weightAmp w₀ f) = Complex.I • weightAmp w f
    rw [smul_comm κ Complex.I, hWeight]
  have hScaled : Stone X (fun t => S.displacement (t • (κ • u₀))) := by
    rw [hLabel]
    exact hX
  let B : Module.End ℂ (movingEnergyCore E) := (κ : ℂ) • B₀
  refine ⟨A, X, B, hX, hA, ?_, ?_⟩
  · intro v
    change Graph X.operator v.1 ((κ : ℂ) • (B₀ v).1)
    exact ordinary_graph_real_smul S κ hX₀ hScaled (hB₀ v)
  · intro m hm
    have hCost := movingCoreBound_smul (κ : ℂ) (hB₀Cost m hm)
    rw [Complex.norm_real, Real.norm_of_nonneg hκ.le] at hCost
    refine ⟨hACost m, movingCoreBound_mono ?_ hCost⟩
    rw [← mul_assoc, mul_comm κ C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) hκ.le) (Real.sqrt_nonneg _)

end QG.Scalar.Fields
