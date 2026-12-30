import QG.Scalar.Laboratory.Newton.Probes.NewtonHitUniform
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitCapture
import QG.Scalar.Integration.LocalTests.RegisteredHitAccuracy
import QG.Scalar.Integration.LocalTests.RegisteredNearbyOuter

/-! A single nearby distance threshold for a bounded family with uniformly
high selected output on a fixed total occupation cut. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Bump)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The physical nearby test approaches the identity in operator norm on
the output of the entire family, with the same distance for every member. -/
theorem newton_hit_distance {ι : Type} (c : Constants) (g : Bump) {V : Set Space3} {j n : ℕ}
    (hV : V ⊆ nearBand c j) (hn : n ≤ ⌊(r j)^5⌋₊) {X : ι → Op completedHilbert}
    (hX : NewtonHitUniform V 15 X) {B : ℝ} (hB : 0 < B) (bound : ∀ i, ‖X i‖ ≤ B)
    (count : ∀ i, newtonHitQ n * X i = X i) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ D : ℝ in atTop, ∀ i, ‖(1 - nearbyLift c (nearBand_measurable c j) g D) * X i‖ ≤ δ := by
  obtain ⟨F,hF⟩ := (hX (δ/4) (by positivity)).exists
  let R := F.high 15
  let E := fun i => newtonHitPosition (F.e i)
  let P := hitProjection c (nearBand_measurable c j) n E
  have hSupp (i : Fin F.d) : ∀ᵐ k ∂volume, k ∉ nearBand c j → F.e i k = 0 :=
    (F.supp i).mono fun _ hOff hk => hOff (fun hv => hk (hV hv))
  have hCapture : P * R * newtonHitQ n = R * newtonHitQ n :=
    newton_hit_capture c (nearBand_measurable c j) F.e F.valid F.orth hSupp n
  have hFixed (i : ι) : P * (R * X i) = R * X i := calc
    _ = (P * R * newtonHitQ n) * X i := by rw [mul_assoc (P * R), count i, mul_assoc P]
    _ = _ := by rw [hCapture, mul_assoc, count i]
  have hRX (i : ι) : ‖R * X i‖ ≤ B :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (F.selected 15).project.norm_le).trans (bound i))
  let ε := (δ/2) / B
  have hε : 0 < ε := div_pos (half_pos hδ) hB
  filter_upwards [nearbyLift_captures c g (finite_range E).isCompact F.d (r j) hε] with D hD i
  let T := nearbyLift c (nearBand_measurable c j) g D
  let A := 1 - T
  have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun v => by
    simpa only [one_mul, nearTest, T] using (nearTest_position c g (fun _ => D) 0).contract j (Nat.zero_le _) v
  have hA : ‖A‖ ≤ 2 := calc
    _ ≤ ‖(1 : Op completedHilbert)‖ + ‖T‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (show ‖(1 : Op completedHilbert)‖ ≤ 1 from ContinuousLinearMap.norm_id_le) hT
    _ = 2 := by norm_num
  have hAP : ‖A * P‖ ≤ ε :=
    (hD (nearBand_measurable c j) F.d le_rfl E (newtonHitPosition_orthonormal F.e F.valid F.orth)
      (fun k => mem_range_self k) n hn).trans (min_le_right _ _)
  have hHigh : ‖A * (R * X i)‖ ≤ δ/2 := calc
    _ = ‖(A * P) * (R * X i)‖ := by rw [mul_assoc A, hFixed i]
    _ ≤ ‖A * P‖ * ‖R * X i‖ := norm_mul_le _ _
    _ ≤ ε * B := mul_le_mul hAP (hRX i) (norm_nonneg _) hε.le
    _ = δ/2 := div_mul_cancel₀ _ hB.ne'
  have hLow : ‖A * ((1-R) * X i)‖ ≤ δ/2 := calc
    _ ≤ ‖A‖ * ‖(1-R) * X i‖ := norm_mul_le _ _
    _ ≤ 2 * (δ/4) := mul_le_mul hA (hF i) (norm_nonneg _) (by norm_num)
    _ = δ/2 := by ring
  change ‖A * X i‖ ≤ δ
  calc
    _ = ‖A * ((1-R) * X i) + A * (R * X i)‖ := by
      rw [← mul_add, ← add_mul, sub_add_cancel, one_mul]
    _ ≤ ‖A * ((1-R) * X i)‖ + ‖A * (R * X i)‖ := norm_add_le _ _
    _ ≤ δ/2 + δ/2 := add_le_add hLow hHigh
    _ = δ := add_halves _

end QG.Scalar.Laboratory
