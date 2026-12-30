import QG.Scalar.Integration.LocalTests.RegisteredHiddenCarrier
import QG.Scalar.Integration.LocalTests.RegisteredHiddenBounds
import QG.Scalar.Integration.Splitting.RegisteredCommonGroup

/-! The actual count matrices in each interval have one comparison
matrix. Its cutoffs can come from either closing procedure. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open private projected_energy from QG.Scalar.Integration.LocalTests.RegisteredColourMatrix

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
variable {K : Bool → ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
variable {A : Set ℝ} {C B d e : ℝ} {b out : Bool}

private theorem visible_same (visible : ℕ) (stage : ℕ → ℕ)
    (L : ℕ → ℕ → Op completedHilbert) (n : ℕ)
    (hA : MeasurableSet A) (hd : A ⊆ Iic d) (he : A ⊆ Iic e)
    (v : completedHilbert.E) :
    let w : completedHilbert.E := (base c).F.energy.P A v
    visibleSum c visible stage L (commonIndices c visible d) n w =
      visibleSum c visible stage L (commonIndices c visible e) n w := by
  intro w
  have h₁ := common_hasSum visible stage L n MeasurableSet.univ (projected_energy c hA hd v)
  have h₂ := common_hasSum visible stage L n MeasurableSet.univ (projected_energy c hA he v)
  have h := h₁.unique h₂
  rw [(base c).F.energy.unit, one_apply_eq_self] at h
  rw [visibleSum, visibleSum, sum_apply, sum_apply]
  exact h

private theorem bare_matrix (c : Constants) (s : Schedule) (visible first : ℕ)
    (stage : ℕ → ℕ) (L : ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (A : Set ℝ) (e : ℝ) (n : ℕ) :
    let P : Op completedHilbert := (base c).F.energy.P A
    matrix c s visible first stage L near 0 A e n =
      P * visibleSum c visible stage L (commonIndices c visible e) n * P := by
  intro P
  simp only [P, matrix, interior, difference, Pi.zero_apply, mul_zero, zero_mul,
    polarized, add_zero, smul_zero, Finset.sum_const_zero]

/-- The hidden compression preserves the family space. The difference
from the physical matrix tends to zero by the rightmost test, including
the input and output count projections used by the analytic closure. -/
theorem matrix_common (hB : 0 < B) (hA : Piece B A) (hd : A ⊆ Iic d) (he : A ⊆ Iic e)
    (hTest : ∀ j ≥ first, ∀ u ∈ hiddenFamilies c visible stage K B,
      Tendsto (fun t => polarized c s j (interior c visible stage near T j) (u t))
        (times out) (𝓝 0)) (b : Bool) (n : ℕ) :
    let N : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    CommonAction out (hiddenFamilies c visible stage K B)
      (N * matrix c s visible first stage (K b) near T A d n * N)
      (N * matrix c s visible first stage (K b) near 0 A e n * N) := by
  intro N
  let P : Op completedHilbert := (base c).F.energy.P A
  let V (a : ℝ) := visibleSum c visible stage (K b) (commonIndices c visible a) n
  let R (j : ℕ) := polarized c s j (interior c visible stage near T j)
  let S := subtractedIndices c first d
  rw [bare_matrix]
  constructor
  · intro u hu
    exact fieldClose_base out (hidden_compression hB hA b e n hu)
  intro u hu
  let w := fun t => P (N (u t))
  have hw : w ∈ hiddenFamilies c visible stage K B := hidden_cut hA (hidden_count n hu)
  have hS := tendsto_finsetSum S (fun j hj => hTest j (Finset.mem_Ico.mp hj).1 w hw)
  rw [Finset.sum_const_zero] at hS
  have h := ((N * P).continuous.tendsto 0).comp hS
  rw [map_zero] at h
  refine h.congr fun t => ?_
  change N (P (∑ j ∈ S, R j (w t))) =
    N (P (V d (w t) + (∑ j ∈ S, R j) (w t))) - N (P (V e (w t)))
  have heq : V d (w t) = V e (w t) :=
    visible_same visible stage (K b) n (hA.measurable hB) hd he (N (u t))
  rw [heq, sum_apply, map_add, map_add, add_sub_cancel_left]

/-- The same comparison holds for the full inverse groups for arbitrary
times, including the opposite time on the adjacent intersections. -/
theorem Interval.common_inverse (hB : 0 < B) (hA : Piece B A)
    (g : Interval c s visible first stage (K b) near T C A)
    (g' : Interval c s visible first stage (K b) near 0 C A)
    (hTest : ∀ j ≥ first, ∀ u ∈ hiddenFamilies c visible stage K B,
      Tendsto (fun t => polarized c s j (interior c visible stage near T j) (u t))
        (times out) (𝓝 0)) (t : ℝ) :
    CommonAction out (hiddenFamilies c visible stage K B) (unitaryOp (g.flow t).symm)
      (unitaryOp (g'.flow t).symm) := by
  obtain ⟨d, hd, D, hD, hDF, hG⟩ := g.cutoffs
  obtain ⟨e, he, E, hE, hEF, hG'⟩ := g'.cutoffs
  rw [g.inverse, g'.inverse, hG, hG']
  refine count_common_action (x := base c) D E hD hE out _
    (fun _ hu => (hidden_bounds hB _ hu).2.1)
    (fun _ hu => (hidden_bounds hB _ hu).2.2) ?_ (-t)
  intro n
  rw [hDF, hEF]
  exact matrix_common hB hA hd he hTest b n

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
