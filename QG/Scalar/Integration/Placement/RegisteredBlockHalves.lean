import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
import QG.Spectral.Continuous

/-! The signed halves of the original clock cut and their exchange under block reversal. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.Null ScalarModel.BH Witness Boson Recognition
open private right_pull_mul from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRead
open private transportProjection transportProjection_project from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable (Z : RegisteredClockBlocks) (V : Unitary completedHilbert completedHilbert)

/-- The signed translating coordinate on the whole joined block. -/
def halfCut (positive : Bool) (j : ℕ) : Op (Z.H j) :=
  (Z.join j).right.pull
    (Z.line.X.P (if positive then Ioi (3 * Δ Z.s j) else Iio (-(3 * Δ Z.s j))))

theorem halfCut_project (positive : Bool) (j : ℕ) : IsStarProjection (Z.halfCut positive j) := by
  let S := if positive then Ioi (3 * Δ Z.s j) else Iio (-(3 * Δ Z.s j))
  have hS : MeasurableSet S := by
    cases positive
    · exact measurableSet_Iio
    · exact measurableSet_Ioi
  change IsStarProjection ((Z.join j).right.pull (Z.line.X.P S))
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · change (Z.join j).right.pull (Z.line.X.P S) * (Z.join j).right.pull (Z.line.X.P S) =
      (Z.join j).right.pull (Z.line.X.P S)
    rw [right_pull_mul, ← Z.line.X.inter S S hS hS, inter_self]
  · rw [← pullAdjoint, (Z.line.X.symm S hS).adjoint_eq]

def half (positive : Bool) (j : ℕ) : Op completedHilbert :=
  if Z.s.floor ≤ j then transportProjection (Z.entry V j) (Z.halfCut positive j) else 0

theorem half_project (positive : Bool) (j : ℕ) : Body.project (Z.half V positive j) := by
  unfold half
  split
  · have h := transportProjection_project (Z.entry V j) (Z.halfCut_project positive j)
    exact ⟨h.isSelfAdjoint, h.isIdempotentElem.eq⟩
  · exact ⟨by simp [IsSelfAdjoint], by simp⟩

private theorem half_disjoint (j : ℕ) : Disjoint (Ioi (3 * Δ Z.s j)) (Iio (-(3 * Δ Z.s j))) := by
  have hh := (Z.s.slow Z.s.h (by simp)).2.2 j
  have ha : 0 ≤ 3 * Δ Z.s j := by
    unfold Δ clockSpeed gain r
    positivity
  apply disjoint_left.mpr
  intro t ht hs
  rw [mem_Ioi] at ht
  rw [mem_Iio] at hs
  linarith

private theorem cut_sum (j : ℕ) : Z.cut j = Z.halfCut true j + Z.halfCut false j := by
  let A := Z.line.X
  let a := 3 * Δ Z.s j
  have hEvent : {t : ℝ | a < |t|} = Ioi a ∪ Iio (-a) := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith)
  have hI : ind (Ioi a ∪ Iio (-a)) = ind (Ioi a) + ind (Iio (-a)) :=
    Set.indicator_union_of_disjoint (Z.half_disjoint j) _
  have h : A.P (Ioi a ∪ Iio (-a)) = A.P (Ioi a) + A.P (Iio (-a)) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [← boundedInd A (measurableSet_Ioi.union measurableSet_Iio), hI,
      boundedAdd A (indBB measurableSet_Ioi) (indBB measurableSet_Iio),
      boundedInd A measurableSet_Ioi, boundedInd A measurableSet_Iio]
    rfl
  change (Z.join j).right.pull (A.P {t : ℝ | a < |t|}) =
    (Z.join j).right.pull (A.P (Ioi a)) + (Z.join j).right.pull (A.P (Iio (-a)))
  rw [hEvent, h, map_add]

theorem half_sum (j : ℕ) : Z.Q V j = Z.half V true j + Z.half V false j := by
  by_cases hj : Z.s.floor ≤ j
  · apply ContinuousLinearMap.ext
    intro v
    simp only [Q, half, ite_eq_left hj, Z.cut_sum j, transportProjection,
      ContinuousLinearMap.comp_apply, add_apply, map_add]
  · simp [Q, half, hj]

private theorem halfCut_apart (j : ℕ) : Z.halfCut true j * Z.halfCut false j = 0 := by
  let a := 3 * Δ Z.s j
  have hz : Z.line.X.P ∅ = 0 :=
    ContinuousLinearMap.ext fun v => (lawZero Z.line.X MeasurableSet.empty v).mp measure_empty
  change (Z.join j).right.pull (Z.line.X.P (Ioi a)) *
    (Z.join j).right.pull (Z.line.X.P (Iio (-a))) = 0
  rw [right_pull_mul, ← Z.line.X.inter _ _ measurableSet_Ioi measurableSet_Iio,
    disjoint_iff_inter_eq_empty.mp (Z.half_disjoint j), hz, map_zero]

theorem half_apart (j : ℕ) : Z.half V true j * Z.half V false j = 0 := by
  by_cases hj : Z.s.floor ≤ j
  · apply ContinuousLinearMap.ext
    intro v
    simp only [half, ite_eq_left hj, transportProjection, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, adjointIso]
    rw [← mul_apply_eq_comp, Z.halfCut_apart j, zero_apply, map_zero]
    rfl
  · simp [half, hj]

private theorem entry_adjoint (j : ℕ) (v : completedHilbert.E) :
    (Z.entry V j).toContinuousLinearMap.adjoint v = (Z.put j).toContinuousLinearMap.adjoint (V v) := by
  change (unitaryOp V.symm ∘L (Z.put j).toContinuousLinearMap).adjoint v = _
  rw [ContinuousLinearMap.adjoint_comp,
    show (unitaryOp V.symm).adjoint = unitaryOp V from V.symm.adjoint_eq_symm]
  rfl

/-- Read the elementary mate back through the original placement. -/
def blockMate (c : Constants) (j : ℕ) (u : (Z.H j).E) : (Z.H j).E :=
  (Z.put j).toContinuousLinearMap.adjoint ((elementaryInputs c).witness.θ.boundary.symmetry.mate (Z.put j u))

/-- The placement intertwines the raw reversal, which exchanges the signed line cuts. -/
structure Reverses (c : Constants) (j : ℕ) : Prop where
  place : ∀ u, Z.put j (Z.blockMate c j u) = (elementaryInputs c).witness.θ.boundary.symmetry.mate (Z.put j u)
  positive : ∀ u, Z.blockMate c j (Z.halfCut true j u) = Z.halfCut false j (Z.blockMate c j u)

variable {c : Constants} {j : ℕ}

private theorem blockMate_adjoint (h : Z.Reverses c j) (v : completedHilbert.E) :
    Z.blockMate c j ((Z.put j).toContinuousLinearMap.adjoint v) =
      (Z.put j).toContinuousLinearMap.adjoint ((elementaryInputs c).witness.θ.boundary.symmetry.mate v) := by
  let W := (Z.put j).toContinuousLinearMap
  let M := (elementaryInputs c).witness.θ.boundary.symmetry
  have flip (a b : completedHilbert.E) : ⟪a, M.mate b⟫_ℂ = conj ⟪M.mate a, b⟫_ℂ := by
    have hFlip := M.anti (M.mate a) b
    rw [M.involutive a] at hFlip
    exact hFlip
  apply ext_inner_left ℂ
  intro u
  calc
    ⟪u, Z.blockMate c j (W.adjoint v)⟫_ℂ =
        ⟪Z.put j u, M.mate (Z.put j (W.adjoint v))⟫_ℂ := by
          rw [← h.place, (Z.put j).inner_map_map]
    _ = conj ⟪M.mate (Z.put j u), Z.put j (W.adjoint v)⟫_ℂ := flip _ _
    _ = conj ⟪Z.blockMate c j u, W.adjoint v⟫_ℂ := by
      rw [← h.place]
      exact congrArg conj ((Z.put j).inner_map_map (Z.blockMate c j u) (W.adjoint v))
    _ = conj ⟪Z.put j (Z.blockMate c j u), v⟫_ℂ := by
      rw [W.adjoint_inner_right]
      rfl
    _ = ⟪Z.put j u, M.mate v⟫_ℂ := by rw [h.place]; exact (flip _ _).symm
    _ = ⟪u, W.adjoint (M.mate v)⟫_ℂ := (W.adjoint_inner_right _ _).symm

/-- The elementary mate exchanges the transported halves on the whole carrier. -/
theorem half_mate (V : FactorMap (elementaryBoundary c)) (j : ℕ)
    (h : Z.s.floor ≤ j → Z.Reverses c j) (v : completedHilbert.E) :
    (elementaryInputs c).witness.θ.boundary.symmetry.mate (Z.half V.map true j v) =
      Z.half V.map false j ((elementaryInputs c).witness.θ.boundary.symmetry.mate v) := by
  let U : Unitary completedHilbert completedHilbert := V.map
  let M := (elementaryInputs c).witness.θ.boundary.symmetry
  change M.mate (Z.half U true j v) = Z.half U false j (M.mate v)
  by_cases hj : Z.s.floor ≤ j
  · have place (u : (Z.H j).E) :
        Z.entry U j (Z.blockMate c j u) = M.mate (Z.entry U j u) := by
      change V.map.symm (Z.put j (Z.blockMate c j u)) = M.mate (V.map.symm (Z.put j u))
      rw [(h hj).place]
      exact V.inverse.symmetry.2.2.1 _
    have read (w : completedHilbert.E) :
        Z.blockMate c j ((Z.entry U j).toContinuousLinearMap.adjoint w) =
          (Z.entry U j).toContinuousLinearMap.adjoint (M.mate w) := by
      rw [Z.entry_adjoint U j w, Z.entry_adjoint U j (M.mate w)]
      exact (Z.blockMate_adjoint (h hj) (U w)).trans
        (congrArg ((Z.put j).toContinuousLinearMap.adjoint) (V.symmetry.2.2.1 w).symm)
    simp only [half, ite_eq_left hj, transportProjection, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap]
    rw [← place, (h hj).positive, read]
    rfl
  · simp only [half, ite_eq_right hj]
    change M.mate 0 = 0
    exact map_zero (QG.Scalar.Binding.RowMate.mateOp M)

end QG.Scalar.Integration.RegisteredClockBlocks
