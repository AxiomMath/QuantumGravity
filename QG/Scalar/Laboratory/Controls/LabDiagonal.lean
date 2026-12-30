import QG.Canonical.NativeLab
import Mathlib.Analysis.SpecificLimits.Normed

/-! A common slow diagonal for the laboratory controller. Fixed-stage
requirements can include all presets, both faces, and both count limits. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab

private def admissibleStage (lower : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.findGreatest (fun k => lower k ≤ j) j

private theorem admissibleStage_le (lower : ℕ → ℕ) (j : ℕ) :
    admissibleStage lower j ≤ j :=
  Nat.findGreatest_le _

private theorem admissibleStage_tendsto (lower : ℕ → ℕ) :
    Tendsto (admissibleStage lower) atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop (max k (lower k))] with j hj
  exact Nat.le_findGreatest ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj)

private theorem admissibleStage_ready (lower : ℕ → ℕ) :
    ∀ᶠ j in atTop, lower (admissibleStage lower j) ≤ j := by
  filter_upwards [eventually_ge_atTop (lower 0)] with j hj
  exact Nat.findGreatest_spec (P := fun k => lower k ≤ j) (Nat.zero_le j) hj

private theorem controller_subpower (n : ℕ → ℕ) (hn : ∀ j, n j ≤ 4 * (j + 1)) :
    subpower atTop physicalS (fun j => (n j : ℝ)) 0 := by
  intro ε hε
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have ht₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  have ht₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have ht : Tendsto (fun j : ℕ => 4 * (((j : ℝ) + 1) / r ^ j)) atTop (𝓝 0) := by
    have h := (ht₁.add ht₀).const_mul 4
    simpa only [pow_zero, pow_one, ← add_div, add_zero, mul_zero] using h
  filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with j hj
  have hj' : 4 * ((j : ℝ) + 1) ≤ r ^ j := by
    have hpos : 0 < r ^ j := pow_pos (zero_lt_one.trans hr) _
    rw [← mul_div_assoc, div_lt_iff₀ hpos, one_mul] at hj
    exact hj.le
  rw [zero_add, abs_of_nonneg (Nat.cast_nonneg _), physicalS,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm (j : ℝ) ε, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hc : (n j : ℝ) ≤ 4 * ((j : ℝ) + 1) := by exact_mod_cast hn j
  exact hc.trans hj'

/-- Fix one stage before selecting the laboratory parameters. Every
fixed-stage eventual requirement is satisfied on the selected tail.
The number of cells is a multiple of four and subpower in the physical
dilation, the graph order diverges, and tolerances tend to zero from above. -/
theorem exists_labDiagonal (ready : ℕ → ℕ → Prop)
    (hready : ∀ k, ∀ᶠ j in atTop, ready j k) :
    ∃ k : ℕ → ℕ,
      Tendsto (fun j => 4 * (k j + 1)) atTop atTop ∧
      (∀ j, 4 ∣ 4 * (k j + 1)) ∧
      Tendsto (fun j => k j + 1) atTop atTop ∧
      subpower atTop physicalS (fun j => ((4 * (k j + 1) : ℕ) : ℝ)) 0 ∧
      Tendsto (fun j => ((k j + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] 0) ∧
      ∀ᶠ j in atTop, ready j (k j) := by
  classical
  choose lower hlower using fun k => eventually_atTop.mp (hready k)
  let k := admissibleStage lower
  have hk : Tendsto k atTop atTop := admissibleStage_tendsto lower
  have hq : Tendsto (fun j => k j + 1) atTop atTop :=
    tendsto_atTop.mpr fun a => ((tendsto_atTop.mp hk) a).mono fun _ h => by omega
  have hn : Tendsto (fun j => 4 * (k j + 1)) atTop atTop :=
    tendsto_atTop.mpr fun a => ((tendsto_atTop.mp hq) a).mono fun j h =>
      h.trans (by omega)
  refine ⟨k, hn, fun j => ⟨k j + 1, rfl⟩, hq,
    controller_subpower _ (fun j => by
      have hkj : k j ≤ j := admissibleStage_le lower j
      omega),
    ?_, (admissibleStage_ready lower).mono fun j hj => hlower (k j) j hj⟩
  apply tendsto_nhdsWithin_iff.mpr
  have hr : Tendsto (fun j => ((k j + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hq
  refine ⟨(tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hr, .of_forall ?_⟩
  intro j
  change 0 < ((k j + 1 : ℕ) : ℝ)⁻¹
  positivity

end QG.Scalar.Laboratory
