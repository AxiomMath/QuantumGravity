import QG.Scalar.Measurements.Laboratory.ElementaryPlan
import QG.Scalar.Measurements.Laboratory.FiniteSwap
import QG.Scalar.Measurements.Laboratory.WindowPair
import QG.Scalar.Measurements.Laboratory.SwapEnergy
import QG.Scalar.Integration.Placement.RegisteredCutGrowth

/-! Volume I · Apparatus. A simultaneous exchange with the five- and six-sector images is
polynomially bounded in both directions. Energy intervals of different indices may overlap.
Only the source projections and their images must be orthogonal. -/

noncomputable section
open Set Filter MeasureTheory

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan
open ScalarModel ScalarModel.Lab ScalarModel.BH Boson Canonical
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)

/-- The patch prescription in Volume I, with identity on the orthogonal remainder of the
simultaneous swap. -/
structure Swap (U : Unitary completedHilbert completedHilbert) : Prop where
  involutive : ∀ v, U (U v) = v
  image : ∀ j v, BodyPlacement.Supported (base c) (U (Y.cut j v))
    (fun n k _ => (n = 5 ∨ n = 6) ∧ baseMass j - 2 ≤ Body.energy c k ∧
      Body.energy c k ≤ baseMass j + 2)
  fixes : ∀ v, (∀ j, Y.cut j v = 0) → (∀ j, Y.cut j (U v) = 0) → U v = v

variable {Y} {U : Unitary completedHilbert completedHilbert} (h : Y.Swap U)

private theorem projection_right {x : Realized c} {j : ℕ} {D : Labels x j} {R : Op x.H}
    (hP : projection D R) : R * D.U = R := by
  simpa only [star_mul, (selector_projection D).2.star_eq, hP.1.star_eq]
    using congrArg star hP.2.2.1

include h in
private theorem Swap.away (j k : ℕ) (v : completedHilbert.E) :
    Y.cut j (U (Y.cut k v)) = 0 := by
  by_cases hj : Y.start ≤ j
  · let D := ordinaryLabels (base c) j
    have hP : projection D (Y.cut j) := (Y.tests hj).1
    have hRight := projection_right hP
    have hz : D.U (U (Y.cut k v)) = 0 := by
      apply selector_zero_of_count_lt_forty
      intro n
      filter_upwards [h.image k v n] with p hp a ha
      have := (hp a ha).1
      omega
    exact (DFunLike.congr_fun hRight _).symm.trans
      ((congrArg (Y.cut j) hz).trans (map_zero _))
  · rw [show Y.cut j = 0 from dite_eq_right hj, zero_apply]

theorem project (Y : ElementaryPlan c P Q) (j : ℕ) :
    IsSelfAdjoint (Y.cut j) ∧ Y.cut j * Y.cut j = Y.cut j := by
  by_cases hj : Y.start ≤ j
  · exact ⟨(Y.tests hj).1.1, (Y.tests hj).1.2.1⟩
  · rw [show Y.cut j = 0 from dite_eq_right hj, zero_mul]
    exact ⟨IsSelfAdjoint.zero _, rfl⟩

abbrev baseEnergy (c : Constants) : Spectrum completedHilbert := (base c).F.energy

local notation "S" => baseEnergy c

include h in
private theorem Swap.window (j : ℕ) (v : completedHilbert.E) :
    let I := Icc (c.mass * baseMass j / 2) (2*c.mass*baseMass j)
    (S).P I (Y.cut j v) = Y.cut j v ∧ (S).P I (U (Y.cut j v)) = U (Y.cut j v) := by
  refine ⟨?_, target_energyWindow c j _ (h.image j v)⟩
  by_cases hj : Y.start ≤ j
  · exact projection_energyWindow c j (Y.ready j hj).1.1 _ _ (Y.tests hj).1 v
  · rw [show Y.cut j = 0 from dite_eq_right hj, zero_apply, map_zero]

include h in
theorem Swap.energy :
    QG.Scalar.Integration.CutGrowth S (unitaryOp U) 1 ∧ QG.Scalar.Integration.CutGrowth S (unitaryOp U.symm) 1 := by
  have hs : U.symm = U := LinearIsometryEquiv.ext fun v => U.symm_apply_eq.mpr (h.involutive v).symm
  rw [hs, and_self]
  obtain ⟨C, hC, hPrice⟩ := energy_window_price c
  refine ⟨C,hC,fun b hb v hv => ?_⟩
  obtain ⟨hle, F, hLow, hHigh⟩ := hPrice b hb
  have hz (j : ℕ) (hj : j ∉ F) : Y.cut j v = 0 ∧ Y.cut j (U v) = 0 :=
    window_pair_zero S (Y.cut j) U (Y.project j).1 h.involutive (h.window j) (hHigh j hj) hv
  have he := finite_swap Y.cut U h.involutive (fun j => (Y.project j).2) Y.disjoint h.away h.fixes v F hz
  let R := (S).P (Iic (C * b ^ (1 : ℝ) - 1))
  have hv' : R v = v := by
    have hInter : Iic (C * b ^ (1 : ℝ) - 1) ∩ Iic (b - 1) = Iic (b - 1) :=
      inter_eq_right.mpr (Iic_subset_Iic.mpr hle)
    have hFix := DFunLike.congr_fun ((S).inter (Iic (C * b ^ (1 : ℝ) - 1))
      (Iic (b - 1)) measurableSet_Iic measurableSet_Iic).symm v
    rw [mul_apply_eq_comp, hv, hInter, hv] at hFix
    exact hFix
  change R (U v) = U v
  rw [he, map_add, hv', map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₁ := window_pair_le S (Y.cut j) U (h.window j) (hLow j hj) v
  have h₂ := window_pair_le S (Y.cut j) U (h.window j) (hLow j hj) (U v)
  dsimp only [R]
  rw [map_sub, map_add, map_add, h₁.1, h₁.2, h₂.1, h₂.2]

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
