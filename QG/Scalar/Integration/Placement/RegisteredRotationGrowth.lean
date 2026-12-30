import QG.Scalar.Integration.Placement.RegisteredHeadGrowth
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockFactor

/-! Sharp spectral propagation of the full two-column rotation
and its inverse, including the 16r defect-corrected image. -/

noncomputable section
open ContinuousLinearMap MeasureTheory Set

namespace QG.Scalar.Integration.CutGrowth

open ScalarModel ScalarModel.BH
open QG.Scalar.Microscopic (ClockBlocks)
open QG.Scalar.Microscopic.PhysicalClockFactor (Inputs Q blocks image image_apply unitary)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevel_energy)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {H : Hilbert} {a b : ℝ}

private theorem r_one_le (j : ℕ) : 1 ≤ r j := by
  unfold r
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

private theorem clock_direction (E : Spectrum H) (B : ClockBlocks H ℕ)
    (ha : 0 < a) (hb : 0 ≤ b)
    (band : ∀ i v, E.P (Icc (a * r i) (b * r i)) ((B.block i).activeProjection v) =
      (B.block i).activeProjection v)
    (U : Unitary H H)
    (outside : ∀ v, (∀ i, (B.block i).activeProjection v = 0) → U v = v)
    (inside : ∀ i v, (B.block i).activeProjection (U ((B.block i).activeProjection v)) =
      U ((B.block i).activeProjection v)) : CutGrowth E (unitaryOp U) 1 := by
  let P i := (B.block i).activeProjection
  let T := unitaryOp U - 1
  have hT : CutGrowth E T 1 := by
    have hC : 1 ≤ 1 + b / a := le_add_of_nonneg_right (by positivity)
    refine of_sum (fun i => T * P i) (B.correctionSum U outside) hC ?_
    intro i t _ v hv
    let I := Icc (a * r i) (b * r i)
    have hp : E.P I * P i = P i := ContinuousLinearMap.ext (band i)
    have hin : T * P i * E.P I = T * P i := by
      have h : P i * E.P I = P i := by
        have hP : IsSelfAdjoint (P i) := (B.block i).activeProjection_project.isSelfAdjoint
        simpa only [star_mul, hP.star_eq, (E.symm I measurableSet_Icc).star_eq] using congrArg star hp
      rw [mul_assoc, h]
    have hout : E.P I * (T * P i) = T * P i := by
      apply ContinuousLinearMap.ext
      intro w
      change E.P I (U (P i w) - P i w) = U (P i w) - P i w
      have h₁ : E.P I (U (P i w)) = U (P i w) := by
        have hz := band i (U (P i w))
        rw [show P i (U (P i w)) = U (P i w) from inside i w] at hz
        exact hz
      rw [map_sub, h₁, show E.P I (P i w) = P i w from band i w]
    have hr := zero_le_one.trans (r_one_le i)
    exact sublevel_block (zero_le_one.trans hC) zero_le_one (mul_nonneg ha.le hr)
      (linear_ratio ha hb hr) hin hout v hv
  simpa only [T, sub_add_cancel] using hT.add (one E)

theorem rotation {c : Constants} {x : Realized c}
    {S : PhysicalSources x} {M : FactorInputs S} {f : Factors x}
    (A : Inputs M f) (ha : 0 < a) (hab : a ≤ b)
    (source : ∀ j v, x.F.energy.P (Icc (a * r j) (b * r j)) (Q A j v) = Q A j v) :
    CutGrowth x.F.energy (unitaryOp (unitary A)) 1 ∧
      CutGrowth x.F.energy (unitaryOp (unitary A).symm) 1 := by
  let l := min a (16 * c.mass)
  let u := max b (17 * c.mass)
  have hm := mass_pos (c := c)
  have hl : 0 < l := lt_min ha (by positivity)
  have hu : 0 ≤ u := (ha.le.trans hab).trans (le_max_left _ _)
  let B := blocks A
  have band (j : ℕ) (v : x.H.E) :
      x.F.energy.P (Icc (l * r j) (u * r j)) ((B.block j).activeProjection v) =
        (B.block j).activeProjection v := by
    have hr := zero_le_one.trans (r_one_le j)
    have hq := widen measurableSet_Icc measurableSet_Icc (Icc_subset_Icc
      (mul_le_mul_of_nonneg_right (min_le_left a (16 * c.mass)) hr)
      (mul_le_mul_of_nonneg_right (le_max_left b (17 * c.mass)) hr)) (source j v)
    have hi (w : x.H.E) : x.F.energy.P (Icc (l * r j) (u * r j)) (image A j w) = image A j w := by
      rw [image_apply]
      have h := physicalLevel_energy S true 0 j (M.head ((A.defect j).second w))
      rw [A.targetHead] at h
      apply widen measurableSet_Icc measurableSet_Icc _ h
      apply Icc_subset_Icc
      · calc
          _ ≤ (16 * c.mass) * r j := mul_le_mul_of_nonneg_right (min_le_right _ _) hr
          _ = c.mass * (16 * r j) := by ring
      · calc
          c.mass * (16 * r j + 1) ≤ c.mass * (17 * r j) :=
            mul_le_mul_of_nonneg_left (by linarith [r_one_le j]) hm.le
          _ = (17 * c.mass) * r j := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hr
    change x.F.energy.P (Icc (l * r j) (u * r j))
      (Q A j v + image A j ((image A j).adjoint v)) = _
    rw [map_add, show x.F.energy.P (Icc (l * r j) (u * r j)) (Q A j v) = Q A j v from hq, hi]
    rfl
  constructor
  · apply clock_direction x.F.energy B hl hu band B.unitary
      (fun v h => B.unitary_rest v (fun i => ((B.block i).active_zero_iff v).mp (h i)))
    intro i v
    rw [show B.unitary ((B.block i).activeProjection v) =
      (B.block i).unitary ((B.block i).activeProjection v) from B.unitary_block i ⟨v, rfl⟩,
      (B.block i).unitary_apply]
    exact (B.block i).active_operator v ((B.block i).image.adjoint v)
  · apply clock_direction x.F.energy B hl hu band B.unitary.symm
      (fun v h => B.inverse_rest v (fun i => ((B.block i).active_zero_iff v).mp (h i)))
    intro i v
    rw [show B.unitary.symm ((B.block i).activeProjection v) =
      (B.block i).unitary.symm ((B.block i).activeProjection v) from B.inverse_block i ⟨v, rfl⟩,
      (B.block i).unitary_symm_apply]
    exact (B.block i).reverse.active_operator v ((B.block i).image.adjoint v)

end QG.Scalar.Integration.CutGrowth
