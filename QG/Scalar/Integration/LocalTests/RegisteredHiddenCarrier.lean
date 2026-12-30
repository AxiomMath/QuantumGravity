import QG.Scalar.Integration.LocalTests.RegisteredHiddenWord
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

/-! On a string containing a hidden operator every later hidden letter
has the same visible dyad, or the string vanishes. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private visibleProjection_star from QG.Scalar.Integration.LocalTests.RegisteredColourVisible

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {c : Constants} {visible i : ℕ} {stage : ℕ → ℕ}
variable {K : Bool → ℕ → ℕ → Op completedHilbert} {B : ℝ} {u : ℝ → completedHilbert.E}

local notation "D" => outerVisibleCarrierProjection completedSectors

/-- The free branch may enter any first carrier. On the other branch
the carrier is fixed through every later number and energy test. -/
theorem HiddenWord.free_or_visible (hu : HiddenWord c visible stage K B i u) (hB : 0 < B) :
    ((∃ v : completedHilbert.E, u = fun t => (base c).F.free t v) ∧
      ∀ k, HiddenWord c visible stage K B k u) ∨
    ∀ t, D c visible i stage (u t) = u t := by
  induction hu with
  | free v hv => exact Or.inl ⟨⟨v, rfl⟩, fun _ => .free v hv⟩
  | @cut u _ A hA ih =>
    rcases ih with ⟨⟨v, hv⟩, h⟩ | h
    · left
      refine ⟨⟨(base c).F.energy.P A v, ?_⟩, fun k => (h k).cut hA⟩
      rw [hv]
      exact funext fun t => delayFreeCommutation_of_energyProjection (base c)
        (hA.measurable hB) t v
    · right
      intro t
      exact (DFunLike.congr_fun (visible_energy_cut c visible i stage
        (hA.measurable hB)).eq (u t)).trans (congrArg ((base c).F.energy.P A) (h t))
  | @count u _ n ih =>
    rcases ih with ⟨⟨v, hv⟩, h⟩ | h
    · left
      refine ⟨⟨(base c).F.number.P (Iic (n : ℝ)) v, ?_⟩, fun k => (h k).count n⟩
      rw [hv]
      exact funext fun t => delay_number_free_commute (x := base c) _ measurableSet_Iic t v
    · right
      intro t
      exact (DFunLike.congr_fun (visible_number_cut c visible i stage n).eq (u t)).trans
        (congrArg ((base c).F.number.P (Iic (n : ℝ))) (h t))
  | @act u _ b n _ =>
    right
    intro t
    let N := (base c).F.number.P (Iic (n : ℝ))
    let P := D c visible i stage
    let w := K b n i (P (N (u t)))
    change P (N (P w)) = N (P w)
    have hP : P * P = P := (visibleProjection_star c visible i stage).isIdempotentElem
    exact (DFunLike.congr_fun (visible_number_cut c visible i stage n).eq (P w)).trans
      (congrArg N (DFunLike.congr_fun hP w))

theorem hidden_letter (hB : 0 < B) (hi : visible ≤ i) (b : Bool) (n : ℕ)
    (hu : u ∈ hiddenFamilies c visible stage K B) :
    (fun t => hiddenLetter c visible stage (K b) i n (u t)) ∈ hiddenFamilies c visible stage K B := by
  refine hidden_map ?_ hu
  intro k _ v hv
  by_cases he : i = k
  · subst k
    exact (hv.act b n).mem hi
  rcases hv.free_or_visible hB with ⟨_, h⟩ | h
  · exact ((h i).act b n).mem hi
  have hz : (fun t => hiddenLetter c visible stage (K b) i n (v t)) = 0 := by
    funext t
    let N : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    let P := D c visible i stage
    let Q := D c visible k stage
    have hQ : Q (N (v t)) = N (v t) :=
      (DFunLike.congr_fun (visible_number_cut c visible k stage n).eq (v t)).trans
        (congrArg N (h t))
    have hP : P (N (v t)) = 0 :=
      (congrArg P hQ.symm).trans
        (DFunLike.congr_fun (outerVisibleCarrierProjection_orthogonal completedSectors
          c visible stage he) (N (v t)))
    change N (P (K b n i (P (N (v t))))) = 0
    rw [hP, map_zero, map_zero, map_zero]
  rw [hz]
  exact Submodule.zero_mem _

/-- Both number projections belong to each hidden letter. The two
energy projections around their sum are the ones in the matrix. -/
theorem hidden_compression (hB : 0 < B) {A : Set ℝ} (hA : Piece B A)
    (b : Bool) (d : ℝ) (n : ℕ) (hu : u ∈ hiddenFamilies c visible stage K B) :
    let N : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    let P : Op completedHilbert := (base c).F.energy.P A
    let V := visibleSum c visible stage (K b) (commonIndices c visible d) n
    (fun t => N (P (V (P (N (u t)))))) ∈ hiddenFamilies c visible stage K B := by
  intro N P V
  let S := commonIndices c visible d
  have hNP : Commute P N := energy_number_commute (base c) (hA.measurable hB) measurableSet_Iic
  have hSum : (fun t => N (P (V (P (N (u t)))))) =
      fun t => P ((∑ i ∈ S, hiddenLetter c visible stage (K b) i n) (P (u t))) := by
    have hRewrite : (∑ i ∈ S, hiddenLetter c visible stage (K b) i n) = N * V * N := by
      apply ContinuousLinearMap.ext
      intro v
      rw [sum_apply]
      change _ = N (V (N v))
      unfold V visibleSum
      rw [sum_apply, map_sum]
      rfl
    funext t
    rw [hRewrite, mul_apply_eq_comp, mul_apply_eq_comp,
      show N (P (V (P (N (u t))))) = P (N (V (P (N (u t))))) from
        DFunLike.congr_fun hNP.symm.eq _, show P (N (u t)) = N (P (u t)) from
        DFunLike.congr_fun hNP.eq _]
  rw [hSum]
  apply hidden_cut hA
  have hAct := (hiddenFamilies c visible stage K B).sum_mem
    (t := S) (f := fun i t => hiddenLetter c visible stage (K b) i n (P (u t)))
    (fun i hi => hidden_letter hB (Finset.mem_Ico.mp hi).1 b n (hidden_cut hA hu))
  convert hAct using 1
  funext t
  simp only [sum_apply, Finset.sum_apply]

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
