import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourShells

/-! The two half-intervals give a finite common list of admissible dyads,
with uniform multiplier and radius costs. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow wide wide_borel)

namespace QG.Scalar.Dynamics.Radiation

open private colour_large_windows from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourShells
open private colour_bounded_congr_on_cut from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourPartition
open private narrowSquare_borel narrow_norm_le_one wide_norm_le_one
  from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private boundedSmul from QG.Spectral.Continuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem broad_interval_partition (c : Constants) (s : Schedule) (first : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∃ I : Finset ℕ, I.card ≤ 14 ∧
      (∀ j ∈ I, first ≤ j ∧ d/16 ≤ c.mass*r j ∧ c.mass*r j ≤ 16*d) ∧
      let E : Spectrum completedHilbert := (base c).F.energy
      let P := E.P (Icc (d/4) (4*d))
      let N := fun j => E.bounded (fun e => narrow c s j e * narrow c s j e)
      let W := fun j => E.bounded (wide c j)
      (∀ j ∉ I, ∀ v, N j (P v) = 0 ∧ W j (P v) = 0) ∧
      (∀ j, ‖N j‖ ≤ 1 ∧ ‖W j‖ ≤ 1) ∧
      (∀ j n v, finiteCount (base c) n v → finiteCount (base c) n (N j v) ∧
        finiteCount (base c) n (W j v)) := by
  filter_upwards [colour_large_windows c s first] with d hWindows
  obtain ⟨I,hCard,hI,hOff⟩ := hWindows
  refine ⟨I,hCard,hI,?_⟩
  intro E P N W
  let f (j : ℕ) (e : ℝ) := narrow c s j e * narrow c s j e
  have hf (j : ℕ) : IsBoundedBorel (f j) := narrowSquare_borel c s j
  have hZero {g : ℝ → ℂ} (hg : IsBoundedBorel g) (hz : EqOn g 0 (Icc (d/4) (4*d)))
      (v : completedHilbert.E) : E.bounded g (P v) = 0 := by
    refine (colour_bounded_congr_on_cut E measurableSet_Icc hg (bbConst 0) hz v).trans ?_
    change E.bounded (0 : ℝ → ℂ) (P v) = 0
    simpa only [zero_smul] using boundedSmul E 0 bbOne (P v)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj v
    refine ⟨hZero (hf j) ?_ v, hZero (wide_borel c j) (fun e he => (hOff j hj e he).2) v⟩
    intro e he
    change narrow c s j e * narrow c s j e = 0
    rw [(hOff j hj e he).1, zero_mul]
  · intro j
    refine ⟨boundedNorm E (hf j) zero_le_one ?_,
      boundedNorm E (wide_borel c j) zero_le_one (wide_norm_le_one c j)⟩
    intro e
    change ‖narrow c s j e * narrow c s j e‖ ≤ 1
    rw [norm_mul]
    have hN := narrow_norm_le_one c s j e
    exact (mul_le_mul_of_nonneg_right hN (norm_nonneg _)).trans (by simpa only [one_mul] using hN)
  · intro j n v hv
    exact ⟨outer_energy_multiplier_finiteCount (x := base c) (hf j) hv,
      outer_energy_multiplier_finiteCount (x := base c) (wide_borel c j) hv⟩

theorem broad_interval_price (c : Constants) :
    ∀ᶠ d : ℝ in atTop, ∀ j, c.mass*r j ≤ 16*d → 14*(r j)^29 ≤ d^30 := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop (14*(16/c.mass)^29)]
    with d hd hLarge j hj
  have hr : r j ≤ (16/c.mass)*d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm (r j)]
    exact hj
  calc
    _ ≤ 14*((16/c.mass)*d)^29 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold r; positivity) hr _) (by norm_num)
    _ = (14*(16/c.mass)^29)*d^29 := by rw [mul_pow, mul_assoc]
    _ ≤ d*d^29 := mul_le_mul_of_nonneg_right hLarge (pow_nonneg hd _)
    _ = _ := (pow_succ' d 29).symm

end QG.Scalar.Dynamics.Radiation
