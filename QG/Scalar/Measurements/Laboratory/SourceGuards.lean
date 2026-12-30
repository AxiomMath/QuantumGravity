import QG.Scalar.Measurements.Laboratory.LabelWindow
import QG.Scalar.Measurements.Laboratory.LabelGuards
import QG.Scalar.Integration.Emission.RegisteredHardLegProjection
import QG.ScalarModel.LabCompression

/-! The two-sided leg test on the whole source of the laboratory.
The fixed rows with vanishing largest fraction, and every head whose
fraction is at least one twentieth, both miss this source. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab ScalarModel.BH Canonical
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open QG.Scalar.Integration.RegisteredEmission (legEvent legProjection legProjection_wave legProjection_apart)
open private labelSectors from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ} {D : Labels x j} {P : Op x.H}

theorem projection_supported (h : projection D P) (v : x.H.E) :
    BodyPlacement.Supported x (P v) (fun _ k a => multiplier c j k a) := by
  have hFix : D.U (P v) = P v := DFunLike.congr_fun h.2.2.1 v
  intro n
  filter_upwards [D.selects n (P v)] with k hk a ha
  rw [hFix] at hk
  exact of_not_not fun ht => ha ((hk a).trans (ite_eq_right ht))

theorem multiplier_fractions {n : ℕ} {k : Shell n} {a : Spins n}
    (hj : 2 ≤ j) (h : multiplier c j k a) :
    (∃ i, 1/40 * Body.energy c k ≤ frequency c (k i)) ∧
    ∀ i, frequency c (k i) < 1/25 * Body.energy c k := by
  obtain ⟨hl, hu, htop, i, hi⟩ := multiplier_window hj h
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hw : (j : ℝ)^(-3:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hj' (by norm_num)
  have hc := QG.Scalar.Laboratory.one_le_carrier j
  unfold baseMass at hl hu
  exact ⟨⟨i, by linarith only [hc, hw, hu, hi]⟩, fun l => by linarith only [hc, hw, hl, htop l]⟩

theorem projection_hard (hj : 2 ≤ j) (h : projection D P) (v : x.H.E) :
    HardFraction x (1/40) (P v) := by
  intro n
  filter_upwards [projection_supported h v n] with k hk a ha
  exact (multiplier_fractions hj (hk a ha)).1

theorem projection_leg_zero (hj : 2 ≤ j) (h : projection D P) (v : x.H.E) :
    legProjection x (1/20) (P v) = 0 := by
  apply (labelSectors x).zero_of_wave
  intro n
  filter_upwards [projection_supported h v n, legProjection_wave x (1/20) n (P v)] with k hk he
  change x.F.wave n (legProjection x (1/20) (P v)) k = 0
  rw [he]
  split_ifs with hLeg
  · funext a
    change x.F.wave n (P v) k a = 0
    by_contra ha
    obtain ⟨i,hi⟩ := hLeg
    have hLeg₀ : 0 ≤ frequency c (k i) := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    linarith only [hLeg₀, hi, (multiplier_fractions hj (hk a ha)).2 i]
  · rfl

theorem projection_apart_of_hard (hj : 2 ≤ j) (h : projection D P)
    {u : x.H.E} (hu : HardFraction x (1/20) u) (v : x.H.E) : ⟪u, P v⟫_ℂ = 0 :=
  legProjection_apart (projection_leg_zero hj h v) hu

/-- The lower fraction test holds uniformly over all projected columns.
The reserve start can be set before choosing any of the lab projections. -/
theorem eventually_projection_fixed_zero {b : Radius} (p : Body.Calibration b) (x : Realized c) :
    ∀ᶠ N in atTop, ∀ {C τ : ℝ} (A : QG.Scalar.Binding.OccupiedReserve x p N C τ),
      ∀ j ≥ 2, ∀ {D : Labels x j} {P : Op x.H}, projection D P →
        ∀ v, A.fixed.fixed (P v) = 0 := by
  obtain ⟨N, hN⟩ := QG.Scalar.Binding.OccupiedHard.eventually_reserve_fixed_zero (x := x) p
    (by norm_num : (0:ℝ) < 1/40)
  filter_upwards [eventually_ge_atTop N] with n hn C τ A j hj _ _ h v
  exact hN n hn A (projection_hard hj h v)

end QG.Scalar.Measurements.Laboratory
