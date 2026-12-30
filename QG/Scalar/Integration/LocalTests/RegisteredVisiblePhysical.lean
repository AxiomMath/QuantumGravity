import QG.Scalar.Integration.LocalTests.RegisteredVisibleComparison
import QG.Scalar.Integration.LocalTests.RegisteredVisibleFixed
import QG.Scalar.Integration.LocalTests.RegisteredVisibleGuard
import QG.Scalar.Integration.LocalTests.RegisteredVisibleLevels
import QG.Scalar.Integration.LocalTests.RegisteredVisibleWindows

/-! The actual mixed spectral comparisons. At each later visibility
test every earlier visible leg still contributes to the energy.
At the subtraction test the visible sum of squares has a possible
atom at zero and has no other atom. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

private theorem visible_energy_comparison (c : Constants) (i : ℕ) (out : Bool)
    {C : ShellObservable ℝ}
    (hadd : ShellAddition {p | frequency c p < (r i ^ 4)⁻¹}
      (rareReturn_outerVisibleObservable c 0) C C)
    {S : Set ℝ} (hs : MeasurableSet S) (hl : IsLowerSet S) :
    let P := visibleFamilies c (outerHiddenBand_measurable c i)
    FieldAction out P P ((C.spectral completedSectors).P S) := by
  intro P
  refine visible_lower_action c (outerHiddenBand_measurable c i) hadd ?_ ?_ out hs hl
  · intro n k
    rw [visible_zero_value]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  · intro n b hb
    simp only [visible_zero_value]
    cases n with
    | zero => simp [Body.energy, hb.ne]
    | succ n => exact bodyEnergy_level_null c (n+1) (Nat.succ_pos n) b

private theorem total_addition (c : Constants) (V : Set Space3) :
    let A := rareReturn_outerVisibleObservable c 0
    ShellAddition V A A A := by
  intro A a b n e k _ _
  simp only [A, visible_zero_value]
  exact bodyEnergy_split e k c

/-- The upper and strict upper physical energy comparisons on the same
phased tensors. This includes the terminal energy restriction of D'. -/
theorem visible_physical_energy (c : Constants) (i : ℕ) (out : Bool) :
    let P := visibleFamilies c (outerHiddenBand_measurable c i)
    (∀ z, FieldAction out P P ((base c).F.energy.P (Iic z))) ∧
      ∀ z, FieldAction out P P ((base c).F.energy.P (Iio z)) := by
  intro P
  exact visible_energy_lower_fieldActions
    (fun _ => visible_energy_comparison c i out (total_addition c _) measurableSet_Iic
      (fun _ _ h h' => le_trans h h'))
    (fun _ => visible_energy_comparison c i out (total_addition c _) measurableSet_Iio
      (fun _ _ h h' => lt_of_le_of_lt h h'))

/-- Selection of the largest eligible dyad preserves visible phases on
the carrier selected at i. Later comparisons have moving thresholds. -/
theorem visible_physical_carrier (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ)
    (hi : visible ≤ i) (out : Bool) :
    let P := visibleFamilies c (outerHiddenBand_measurable c i)
    FieldAction out P P (outerVisibleCarrierProjection completedSectors c visible i stage) := by
  intro P
  refine visible_carrier_fieldAction c visible i stage hi out
    (visible_energy_comparison c i out (total_addition c _) measurableSet_Iic
      (fun _ _ h h' => le_trans h h')) ?_
  intro l hil _
  refine visible_energy_comparison c i out ?_ measurableSet_Iio
    (fun _ _ h h' => lt_of_le_of_lt h h')
  intro a b n e k hLeft _
  rw [visible_zero_value]
  exact outerVisibleEnergy_split e k c hil hLeft

/-- Use the complement of the closed lower comparison, so equality
at the price is excluded even on the atom. -/
theorem visible_square_above (c : Constants) (i : ℕ) (B price : ℝ) (out : Bool) :
    let P := visibleFamilies c (outerHiddenBand_measurable c i)
    FieldAction out P P (((smallSquareObservable c B).spectral completedSectors).P (Ioi price)) := by
  intro P
  let A := smallSquareObservable c B
  let E := A.spectral completedSectors
  have hEq : E.P (Ioi price) = 1 - E.P (Iic price) := by
    apply ContinuousLinearMap.ext
    intro v
    have h := outer_projection_compl E (measurableSet_Iic (a := price)) v
    rw [compl_Iic] at h
    change E.P (Ioi price) v = v - E.P (Iic price) v
    exact eq_sub_of_add_eq ((add_comm _ _).trans h)
  change FieldAction out P P (E.P (Ioi price))
  rw [hEq]
  refine (FieldAction.one out P).sub (visible_lower_action c (outerHiddenBand_measurable c i)
    (A := A) (B := A) (C := A) ?_ ?_ ?_ out measurableSet_Iic (fun _ _ h h' => le_trans h h'))
  · intro a b n e k _ _
    exact outerSmallSquare_split e k c B
  · intro n k
    change 0 ≤ outerSmallSquare c B k
    apply Finset.sum_nonneg
    intro l _
    split
    · exact sq_nonneg _
    · exact le_rfl
  · intro n b hb
    apply measure_mono_null _ (outerSmallSquare_positive_level_null c n B b)
    exact fun k hk => ⟨hb.trans_eq (Eq.symm hk), hk⟩

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
