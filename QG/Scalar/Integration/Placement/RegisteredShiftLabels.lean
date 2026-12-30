import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftLow
import QG.Scalar.Measurements.Laboratory.ElementaryPlan
import QG.Scalar.Measurements.Laboratory.SourceGuards

/-! All forty laboratory labels lie above the hard-leg threshold in
the low test used for the large-shift placement. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH Boson
open Canonical.BodyPlacement (Supported)
open Fields (ResponseRetainedRow SpinShellObservable wave_zero)
open Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Radiation (ShiftLowTest impulseHardLegs)
open QG.Scalar.Measurements.Laboratory (ElementaryPlan JointPrice multiplier_window projection_supported)
open private labelBand_radius_le from QG.Scalar.Laboratory.Controls.LabFrameOccupation
open private impulseHardLegs_mem from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard

set_option autoImplicit false

/-- The full laboratory label test supplies forty distinct legs strictly
above total energy divided by the threshold parameter. -/
theorem multiplier_shiftLowTest {c : Constants} {K : ℝ} (hK : 100 ≤ K)
    (w : ℝ → ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    {j n : ℕ} (hj : 2 ≤ j) {k : Shell n} {σ : Spins n}
    (h : Lab.multiplier c j k σ) : ShiftLowTest c K w patch n k σ := by
  obtain ⟨_, hUpper, _, _⟩ := multiplier_window hj h
  obtain ⟨b, hBands, _⟩ := h
  have hWidth := labelBand_radius_le hj
  have hCarrier := QG.Scalar.Laboratory.one_le_carrier j
  have hCarrier₀ : 0 ≤ carrier j := zero_le_one.trans hCarrier
  have hThreshold : Body.energy c k / K < 99 * carrier j := by
    apply (div_lt_iff₀ (by linarith only [hK] : 0 < K)).2
    calc
      _ < 99 * carrier j * 100 := by
        unfold baseMass at hUpper
        linarith only [hUpper, hWidth, hCarrier]
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (mul_nonneg (by norm_num) hCarrier₀)
  have hLeg (i : Fin 40) : 99 * carrier j ≤ frequency c (k (b i)) := by
    have hSlot : 100 * carrier j ≤ Lab.bandSlot j i :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hCarrier₀
    have hBand := (abs_lt.mp (hBands i)).1
    change -((j : ℝ) ^ (-3 : ℤ)) < frequency c (k (b i)) - Lab.bandSlot j i at hBand
    linarith only [hBand, hSlot, hWidth, hCarrier]
  have hSub : Finset.univ.map b ⊆ impulseHardLegs c (Body.energy c k / K) k := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact (impulseHardLegs_mem c (Body.energy c k / K) k (b a)).2
      (hThreshold.trans_le (hLeg a))
  have hCount : 40 ≤ (impulseHardLegs c (Body.energy c k / K) k).card := by
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hSub
  exact .inr (.inr (.inr (.inr (.inl ((by decide : 8 ≤ 40).trans hCount)))))

/-- The cut from an elementary plan has low-test support on every sector
with its Lebesgue law, at every dyad and on every input. -/
theorem elementaryPlan_cut_shiftLowTest {c : Constants} {P Q : ℕ → JointPrice}
    (Y : ElementaryPlan c P Q) {K : ℝ} (hK : 100 ≤ K)
    (w : ℝ → ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (j : ℕ) (v : completedHilbert.E) :
    Supported (base c) (Y.cut j v) (ShiftLowTest c K w patch) := by
  by_cases hj : Y.start ≤ j
  · intro n
    exact (projection_supported (Y.tests hj).1 v n).mono fun k hk σ hσ =>
      multiplier_shiftLowTest hK w patch (Y.ready j hj).1.1 (hk σ hσ)
  · rw [show Y.cut j = 0 from dite_eq_right hj, zero_apply]
    intro n
    filter_upwards [wave_zero completedSectors n] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim

end QG.Scalar.Integration.RegisteredPrincipalVacancies
