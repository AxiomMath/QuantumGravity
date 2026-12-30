import QG.Scalar.Integration.LocalTests.RegisteredColourInterior
import QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
import QG.Scalar.Integration.LocalTests.RegisteredColourVisible
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount

/-! The actual interval matrix on finite counts. Disjoint visible
carriers cost C and the two exterior placements together cost 4C,
uniformly in the upper edge of the interval. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open RegisteredSubtraction (middle)
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Compress once on the input and once on the output. The visible
operator alone depends on the count cutoff. -/
def matrix (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (near T : ℕ → Op completedHilbert)
    (A : Set ℝ) (d : ℝ) (n : ℕ) : Op completedHilbert :=
  let P : Op completedHilbert := (base c).F.energy.P A
  let V := visibleSum c visible stage K (commonIndices c visible d) n
  let S := ∑ j ∈ subtractedIndices c first d, polarized c s j (interior c visible stage near T j)
  P * (V + S) * P

variable {c : Constants} (s : Schedule) {visible first : ℕ} {stage : ℕ → ℕ}
variable {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
variable {C d : ℝ} {A : Set ℝ}

private theorem projected_energy (c : Constants) (hA : MeasurableSet A) (hd : A ⊆ Iic d)
    (v : completedHilbert.E) : boundedEnergy (base c) d ((base c).F.energy.P A v) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  change (E.P (Iic d) * E.P A) v = E.P A v
  rw [← E.inter _ _ measurableSet_Iic hA, inter_eq_right.mpr hd]

theorem matrix_energy (hA : MeasurableSet A) (hd : A ⊆ Iic d) (n : ℕ)
    (v : completedHilbert.E) :
    boundedEnergy (base c) d (matrix c s visible first stage K near T A d n v) :=
  projected_energy c hA hd _

theorem matrix_step (hA : MeasurableSet A) (hC : 0 ≤ C)
    (hK : Hidden c visible K C) (hNear : Position c first near)
    (hT : Difference c visible first stage T C) (d : ℝ) (n : ℕ)
    {v : completedHilbert.E} (hv : finiteCount (base c) n v) :
    let y := matrix c s visible first stage K near T A d n v
    finiteCount (base c) (n + 1) y ∧ ‖y‖ ≤ 5 * C * ((n : ℝ) + 1) * ‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P A
  let w := P v
  let V := visibleSum c visible stage K (commonIndices c visible d) n
  let S := ∑ j ∈ subtractedIndices c first d, polarized c s j (interior c visible stage near T j)
  have hw : finiteCount (base c) n w := outer_energy_project_finiteCount hA hv
  have hB : 0 ≤ C * ((n : ℝ) + 1) := by positivity
  obtain ⟨hV, hvPrice⟩ := visibleSum_count_bound c visible stage K (commonIndices c visible d)
    n hB (fun j hj => hK.step j (Finset.mem_Ico.mp hj).1 n) hw
  obtain ⟨hS, hsPrice⟩ := polarized_sum_count_norm c s (subtractedIndices c first d)
    n hB (interior c visible stage near T)
    (fun _ hj => interior_step hC hNear hT (Finset.mem_Ico.mp hj).1 n) w hw
  have hP (u : completedHilbert.E) : ‖P u‖ ≤ ‖u‖ := (fromSpectral E).contract hA u
  change finiteCount (base c) (n + 1) (P (V w + S w)) ∧
    ‖P (V w + S w)‖ ≤ 5 * C * ((n : ℝ) + 1) * ‖v‖
  refine ⟨outer_energy_project_finiteCount (x := base c) hA (v := V w + S w) ?_, ?_⟩
  · let N : Op completedHilbert := (base c).F.number.P (Iic ((n + 1 : ℕ) : ℝ))
    change N (V w + S w) = _
    exact (map_add N _ _).trans (congrArg₂ (· + ·) hV hS)
  · calc
      ‖P (V w + S w)‖ ≤ ‖V w‖ + ‖S w‖ := (hP _).trans (norm_add_le _ _)
      _ ≤ C * ((n : ℝ) + 1) * ‖w‖ + 4 * (C * ((n : ℝ) + 1)) * ‖w‖ :=
        add_le_add hvPrice hsPrice
      _ = 5 * C * ((n : ℝ) + 1) * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hP v) (by positivity)

theorem matrix_symmetric (hA : MeasurableSet A) (hK : Hidden c visible K C)
    (hNear : Position c first near) (hT : Difference c visible first stage T C)
    (d : ℝ) (n m : ℕ) {u v : completedHilbert.E} (hu : finiteCount (base c) n u)
    (hv : finiteCount (base c) m v) :
    ⟪matrix c s visible first stage K near T A d n u, v⟫_ℂ =
      ⟪u, matrix c s visible first stage K near T A d m v⟫_ℂ := by
  let P : Op completedHilbert := (base c).F.energy.P A
  let V := visibleSum c visible stage K (commonIndices c visible d)
  let S := ∑ j ∈ subtractedIndices c first d, polarized c s j (interior c visible stage near T j)
  have hP : IsSelfAdjoint P := (base c).F.energy.symm _ hA
  have sym (a b : completedHilbert.E) : ⟪P a, b⟫_ℂ = ⟪a, P b⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP a b
  change ⟪P (V n (P u) + S (P u)), v⟫_ℂ = ⟪u, P (V m (P v) + S (P v))⟫_ℂ
  rw [sym, ← sym u, inner_add_left, inner_add_right]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact visibleSum_symmetric c visible stage K (commonIndices c visible d) n m
      (fun j hj => hK.symmetric j (Finset.mem_Ico.mp hj).1 n m)
      (outer_energy_project_finiteCount hA hu) (outer_energy_project_finiteCount hA hv)
  · simp only [S, sum_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hSelf := polarized_selfAdjoint c s j (interior_self hNear hT (Finset.mem_Ico.mp hj).1)
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSelf _ _

/-- Testing against every finite column removes the choice of count bound. -/
theorem matrix_consistent (hA : MeasurableSet A) (hK : Hidden c visible K C)
    (hNear : Position c first near) (hT : Difference c visible first stage T C)
    (d : ℝ) {n m : ℕ} (hn : n ≤ m) {u : completedHilbert.E} (hu : finiteCount (base c) n u) :
    matrix c s visible first stage K near T A d m u =
      matrix c s visible first stage K near T A d n u := by
  apply (dense_collisionCore (base c)).denseRange_val.eq_of_inner_right ℂ
  intro v
  obtain ⟨k, _, _, hk⟩ := v.property
  exact (matrix_symmetric s hA hK hNear hT d k m hk (finiteCount_mono hn hu)).symm.trans
    (matrix_symmetric s hA hK hNear hT d k n hk hu)

set_option backward.isDefEq.respectTransparency false in
/-- Read back the original pair of series at any measurable bounded
energy window, without an extra count projection on the output. -/
theorem matrix_readback (hA : MeasurableSet A) (hd : A ⊆ Iic d)
    {G : Spectrum completedHilbert}
    (hG : ∀ n (v : completedHilbert.E), v ∈ collisionCore (base c) →
      finiteCount (base c) n v → Graph G.operator v (matrix c s visible first stage K near T A d n v)) :
    GraphReadback c s G A visible first stage K near (middle c visible stage) T := by
  intro k n v he hn
  let E : Spectrum completedHilbert := (base c).F.energy
  let w := E.P A v
  let M := middle c visible stage
  have hw : boundedEnergy (base c) d w := projected_energy c hA hd v
  have hw' : (base c).F.energy.P univ w = w := by rw [(base c).F.energy.unit, one_apply_eq_self]
  have hCommon := (common_hasSum visible stage K n MeasurableSet.univ hw).tsum_eq
  have hSub := (subtracted_hasSum s visible first stage near M T MeasurableSet.univ hw).tsum_eq
  rw [hw'] at hCommon hSub
  change Graph G.operator v (E.P A
    ((∑' j, if visible ≤ j then commonTerm c visible stage K n j w else 0) +
     ∑' j, if first ≤ j then subtractedTerm c s visible stage near M T j w else 0))
  rw [hCommon, hSub]
  have h := hG n v ⟨n, k, he, hn⟩ hn
  simp only [matrix, visibleSum, mul_apply_eq_comp, add_apply, sum_apply] at h
  exact h

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
