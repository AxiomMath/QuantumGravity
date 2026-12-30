import QG.Scalar.Fields.Newton.Readings.NewtonReadInsert
import QG.Scalar.Fields.Newton.Readings.NewtonReadCoordinate

/-! A measured additive coordinate on the joint core of the signed middle.
All orders needed for the quadratic form use the same pulled weight. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget
open private additive_linear_budget from QG.Scalar.Integration.Propagation.RegisteredAdditivePower

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The uniform price is fixed before the dyad, the weight, the input
and the displacement. The additive term has real weighted diagonal.
The wave identity retains both powers of the inverse scale. -/
theorem newton_read_joint (c : Constants) {K : ℝ} (hK : 0 < K) (R : ℝ) :
    ∃ P ≥ (1 : ℝ), ∀ {L r κ : ℝ}, 0 < L → 0 < r → 0 ≤ κ → L / r * κ ≤ K →
      ∀ {w : Space3 → ℝ}, Measurable w → (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {f : Amp}, Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      normAmp (weightAmp (labelWeight 322) f) ≤ R →
      let S := completedSectors
      let J := S.jointEnergy c.hbar 1
      let V := (S.displacement (L • f)).trans (S.scaling L)
      let u := Complex.I • weightAmp (newtonPulledWeight L r w) f
      Amplitude (weightAmp (newtonPulledWeight L r w) f) ∧
      (∀ k, Amplitude (weightAmp (labelWeight k) u)) ∧
      normAmp (weightAmp (labelWeight 321) u) ≤ P ∧
      ∃ (X : Spectrum completedHilbert) (A B : Module.End ℂ (movingEnergyCore J)),
        Stone X (fun t => S.displacement (t • u)) ∧
        (∀ v, Graph X.operator v.val (B v).val) ∧
        (∀ v, (⟪movingCorePower J 640 v, (A v).val⟫_ℂ).im = 0) ∧
        (∀ m < 321, movingCoreBound A m (m+4) P ∧ movingCoreBound B m (m+4) P) ∧
        let T := ((L⁻¹ : ℝ) : ℂ) • B + ((L⁻¹ : ℝ) : ℂ)^2 • A
        ∀ v n, ∀ᵐ k ∂volume, S.wave n (V (T v).val) k =
          (((∑ j, w (k j)) / r - newtonReading f L r w : ℝ) : ℂ) • S.wave n (V v.val) k := by
  obtain ⟨C, hC, columns⟩ := newton_read_columns completedSectors c 321
  let D := max K (C * K * R)
  let lift (m : ℕ) := (newton_cubic_lift m 1).choose
  let O := ∑ m ∈ Finset.range 321, lift m
  have hD : 0 ≤ D := hK.le.trans (le_max_left _ _)
  have hLift (m : ℕ) : 0 ≤ lift m := (newton_cubic_lift m 1).choose_spec.1
  let P := max 1 (max (K * c.hbar * R) (O * D))
  refine ⟨P, le_max_left _ _, ?_⟩
  intro L r κ hL hr hκ hScale w hw hW f hf hfW hSize S J V u
  let w' := newtonPulledWeight L r w
  obtain ⟨hw', hW₀, _⟩ := newton_pulled_weight (c := c) hL hr hw hW
  have hW' (k : Space3) : |w' k| ≤ K * (c.hbar * ‖k‖) :=
    (hW₀ k).trans (mul_le_mul_of_nonneg_right hScale (mul_nonneg c.quantum.le (norm_nonneg _)))
  have hf' := (moving_amplitude_energy_domination hw' hK.le hW' hf
    (selectedReceiver_freeLabel hf (hfW 1))).1
  have hWeight (k : ℕ) : Amplitude (weightAmp (labelWeight k) u) :=
    (additive_linear_budget hw' hK.le hW' hf le_rfl (hfW (k+1))).1
  have hLabel := (additive_linear_budget hw' hK.le hW' hf
    (by decide : 321 + 1 ≤ 322) (hfW 322)).2
  refine ⟨hf', hWeight, hLabel.trans ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hSize (mul_nonneg hK.le c.quantum.le)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨A, X, B, hX, hA, hB, price⟩ := columns hK hw' hW' hf hfW
  obtain ⟨A', B', ha, hb, hReal, bound⟩ := newton_read_insert c hK hw' hW' hf hfW A X B hX hA hB
  let U := newtonJointToFree S c
  refine ⟨X, A', B', hX, ?_, hReal 320, ?_, ?_⟩
  · intro v
    have h := hB (U v)
    rw [← hb v] at h
    exact h
  · have free (m : ℕ) (hm : m < 321) :
        movingCoreBound A m (m+1) D ∧ movingCoreBound B m (m+1) D := by
      obtain ⟨a, b⟩ := price m hm
      have hC' := zero_le_one.trans hC
      exact ⟨movingCoreBound_mono (le_max_left _ _) a, movingCoreBound_mono
        ((mul_le_mul_of_nonneg_left hSize (mul_nonneg hC' hK.le)).trans (le_max_right _ _)) b⟩
    intro m hm
    have hBase := free 0 (by decide)
    have hM := free m hm
    have hCap : lift m ≤ O :=
      Finset.single_le_sum (f := lift) (fun j _ => hLift j) (Finset.mem_range.mpr hm)
    have hP : lift m * D ≤ P := (mul_le_mul_of_nonneg_right hCap hD).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨left, right⟩ := bound m D hD
    exact ⟨movingCoreBound_mono hP (left hBase.1 hM.1),
      movingCoreBound_mono hP (right hBase.2 hM.2)⟩
  · intro T v n
    have action := newton_read_coordinate S hL hr hκ hw hW hf hfW A B X hX hA hB (U v) n
    dsimp only [LinearMap.add_apply, LinearMap.smul_apply] at action
    rw [← ha v, ← hb v] at action
    exact action

end QG.Scalar.Fields
