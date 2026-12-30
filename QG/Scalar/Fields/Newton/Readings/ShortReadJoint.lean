import QG.Scalar.Fields.Newton.Readings.NewtonReadJoint
import QG.Scalar.Fields.Newton.Activation.ShortJet

/-! Centered additive coordinates at the joint orders needed for a reading jet. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The pulled coordinate has the exact centered reading as its wave
symbol, with joint prices below the label order. -/
theorem short_read_joint (c : Constants) (m : ℕ) {K : ℝ} (hK : 0 < K) (R : ℝ) :
    ∃ P ≥ (1 : ℝ), ∀ {L r κ : ℝ}, 0 < L → 0 < r → 0 ≤ κ → L / r * κ ≤ K →
      ∀ {w : Space3 → ℝ}, Measurable w → (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      normAmp (weightAmp (labelWeight (shortOrder m)) f) ≤ R →
      let S := completedSectors
      let J := S.jointEnergy c.hbar 1
      let V := (S.displacement (L • f)).trans (S.scaling L)
      ∃ A B : Module.End ℂ (movingEnergyCore J),
        (∀ p < shortOrder m - 1, movingCoreBound A p (p+4) P ∧ movingCoreBound B p (p+4) P) ∧
        let T := ((L⁻¹ : ℝ) : ℂ) • B + ((L⁻¹ : ℝ) : ℂ)^2 • A
        ∀ v n, ∀ᵐ k ∂volume, S.wave n (V (T v).val) k =
          (((∑ j, w (k j)) / r - newtonReading f L r w : ℝ) : ℂ) • S.wave n (V v.val) k := by
  let N := shortOrder m - 1
  have hN : 0 < N := by dsimp [N, shortOrder]; omega
  have hOrder : N + 1 = shortOrder m := by dsimp [N, shortOrder]
  obtain ⟨C, hC, columns⟩ := newton_read_columns completedSectors c N
  let D := max K (C * K * R)
  let lift (p : ℕ) := (newton_cubic_lift p 1).choose
  let O := ∑ p ∈ Finset.range N, lift p
  have hD : 0 ≤ D := hK.le.trans (le_max_left _ _)
  have hLift (p : ℕ) : 0 ≤ lift p := (newton_cubic_lift p 1).choose_spec.1
  let P := max 1 (O * D)
  refine ⟨P, le_max_left _ _, ?_⟩
  intro L r κ hL hr hκ hScale w hw hW f hf hfW hSize S J V
  let w' := newtonPulledWeight L r w
  obtain ⟨hw', hW₀, _⟩ := newton_pulled_weight (c := c) hL hr hw hW
  have hW' (k : Space3) : |w' k| ≤ K * (c.hbar * ‖k‖) :=
    (hW₀ k).trans (mul_le_mul_of_nonneg_right hScale (mul_nonneg c.quantum.le (norm_nonneg _)))
  obtain ⟨A, X, B, hX, hA, hB, price⟩ := columns hK hw' hW' hf hfW
  obtain ⟨A', B', ha, hb, _, bound⟩ := newton_read_insert c hK hw' hW' hf hfW A X B hX hA hB
  let U := newtonJointToFree S c
  have free (p : ℕ) (hp : p < N) :
      movingCoreBound A p (p+1) D ∧ movingCoreBound B p (p+1) D := by
    obtain ⟨hAdd, hStone⟩ := price p hp
    rw [hOrder] at hStone
    exact ⟨movingCoreBound_mono (le_max_left _ _) hAdd, movingCoreBound_mono
      ((mul_le_mul_of_nonneg_left hSize (mul_nonneg (zero_le_one.trans hC) hK.le)).trans
        (le_max_right _ _)) hStone⟩
  refine ⟨A', B', ?_, ?_⟩
  · intro p hp
    have hBase := free 0 hN
    have hAt := free p hp
    have hCap : lift p ≤ O :=
      Finset.single_le_sum (f := lift) (fun j _ => hLift j) (Finset.mem_range.mpr hp)
    have hP : lift p * D ≤ P := (mul_le_mul_of_nonneg_right hCap hD).trans (le_max_right _ _)
    obtain ⟨left, right⟩ := bound p D hD
    exact ⟨movingCoreBound_mono hP (left hBase.1 hAt.1),
      movingCoreBound_mono hP (right hBase.2 hAt.2)⟩
  · intro T v n
    have action := newton_read_coordinate S hL hr hκ hw hW hf hfW A B X hX hA hB (U v) n
    dsimp only [LinearMap.add_apply, LinearMap.smul_apply] at action
    rw [← ha v, ← hb v] at action
    exact action

end QG.Scalar.Fields
