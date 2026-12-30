import QG.Geometry.Constraints.SpatialSimilarity
import QG.Geometry.Constraints.SobPullback
import QG.Geometry.Constraints.LabelRotation
import QG.Geometry.Constraints.WeightedTT
import QG.Geometry.Constraints.NormComparison

/-! Affine spatial similarities on the completed data and potential spaces. -/

noncomputable section

open Matrix

namespace QG.Geometry
open ScalarModel

theorem TensorTT.scale {q : Axis → Axis → Function3} (h : TensorTT q) (t : ℝ) :
    TensorTT (fun i j x => t * q i j x) := by
  refine ⟨fun i j => by rw [h.symm i j], ?_, ?_⟩
  · intro x
    simp only [← Finset.mul_sum, h.trace, mul_zero]
  · intro j x
    simp only [partialD_scale, ← Finset.mul_sum, h.div, mul_zero]

namespace SpatialSimilarity
variable (T : SpatialSimilarity)

private def rotateTensor (n d : ℕ) : (Axis → Axis → Sob n d) →L[ℝ] (Axis → Axis → Sob n d) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    ∑ a : Axis, ∑ b : Axis, (T.R i a * T.R j b) •
      (sobPullback n d T.linear T.offset ∘L ContinuousLinearMap.proj b ∘L ContinuousLinearMap.proj a)

private def rotateVector (n d : ℕ) : SobVector n d →L[ℝ] SobVector n d :=
  ContinuousLinearMap.pi fun i => ∑ a : Axis, T.R i a •
    (sobPullback n d T.linear T.offset ∘L ContinuousLinearMap.proj a)

private def rotateSlice (n d : ℕ) : SobSlice n d →L[ℝ] SobSlice n d :=
  (T.rotateTensor n d).prodMap (sobPullback n d T.linear T.offset)

/-- The completed data action pulls back configurations and additionally scales momenta. -/
def rotateData (s : ℕ) : FreeData s →L[ℝ] FreeData s :=
  (T.rotateSlice (s + 3) 0).prodMap (T.length⁻¹ • T.rotateSlice (s + 2) 1)

/-- The completed potential action pulls back the scalar and rotates the vector components. -/
def rotatePotential (s : ℕ) : Unknown s →L[ℝ] Unknown s :=
  (sobPullback (s + 3) 0 T.linear T.offset).prodMap (T.rotateVector (s + 3) 0)

private theorem sobValue_rotateTensor (s d : ℕ) (Q : Axis → Axis → Sob (s + 1) d)
    (i j : Axis) (x : Space3) :
    sobValue s d (T.rotateTensor (s + 1) d Q i j) x =
      T.mat (Matrix.of fun a b => sobValue s d (Q a b) (T.point x)) i j := by
  change sobEval s d x (T.rotateTensor (s + 1) d Q i j) = _
  simp only [rotateTensor, ContinuousLinearMap.pi_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    map_sum, map_smul, smul_eq_mul]
  change (∑ a : Axis, ∑ b : Axis, (T.R i a * T.R j b) *
    sobValue s d (sobPullback (s + 1) d T.linear T.offset (Q a b)) x) = _
  simp only [sobValue_pullback, point, T.matrix_entries, Matrix.of_apply]

private theorem sobValue_rotateVector (s d : ℕ) (V : SobVector (s + 1) d)
    (i : Axis) (x : Space3) :
    sobValue s d (T.rotateVector (s + 1) d V i) x =
      T.vec (fun a => sobValue s d (V a) (T.point x)) i := by
  change sobEval s d x (T.rotateVector (s + 1) d V i) = _
  simp only [rotateVector, ContinuousLinearMap.pi_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    map_sum, map_smul, smul_eq_mul]
  change (∑ a : Axis, T.R i a * sobValue s d
    (sobPullback (s + 1) d T.linear T.offset (V a)) x) = _
  simp only [sobValue_pullback, vec, Matrix.mulVec, dotProduct, point]

theorem read_rotateData {s : ℕ} (Z : FreeData s) :
    readData (T.rotateData s Z) = T.data (readData Z) := by
  change Fields.mk _ _ _ _ = Fields.mk _ _ _ _
  congr 1
  · funext i j x
    exact T.sobValue_rotateTensor (s + 2) 0 Z.1.1 i j x
  · funext x
    exact sobValue_pullback (s + 2) 0 T.linear T.offset Z.1.2 x
  · funext i j x
    change sobEval (s + 1) 1 x (T.length⁻¹ • T.rotateTensor (s + 2) 1 Z.2.1 i j) = _
    rw [map_smul, smul_eq_mul]
    exact congrArg (T.length⁻¹ * ·) (T.sobValue_rotateTensor (s + 1) 1 Z.2.1 i j x)
  · funext x
    change sobEval (s + 1) 1 x (T.length⁻¹ • sobPullback (s + 2) 1 T.linear T.offset Z.2.2) = _
    rw [map_smul, smul_eq_mul]
    exact congrArg (T.length⁻¹ * ·) (sobValue_pullback (s + 1) 1 T.linear T.offset Z.2.2 x)

theorem read_rotatePotential {s : ℕ} (w : Unknown s) :
    readPotential (T.rotatePotential s w) = T.potentials (readPotential w) := by
  change Potentials.mk _ _ = Potentials.mk _ _
  congr 1
  · funext x
    exact sobValue_pullback (s + 2) 0 T.linear T.offset w.1 x
  · funext i x
    exact T.sobValue_rotateVector (s + 2) 0 w.2 i x

theorem readData_injective (s : ℕ) : Function.Injective (@readData s) := by
  intro A B h
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext i j
    exact sobValue_ext (s := s + 2) _ _ fun x => congrArg (fun z : Fields => z.q i j x) h
  · exact sobValue_ext (s := s + 2) _ _ fun x => congrArg (fun z : Fields => z.phi x) h
  · funext i j
    exact sobValue_ext (s := s + 1) _ _ fun x => congrArg (fun z : Fields => z.p i j x) h
  · exact sobValue_ext (s := s + 1) _ _ fun x => congrArg (fun z : Fields => z.pi x) h

theorem rotateData_label (s : ℕ) (z : Label) :
    T.rotateData s (includeLabel s z) = includeLabel s (T.act z) := by
  apply readData_injective s
  rw [T.read_rotateData, readData_include, readData_include, T.fields_act]

private theorem tensorTT_metric {q : Axis → Axis → Function3} (hq : TensorTT q)
    (hs : ∀ i j, ContDiff ℝ 1 (q i j)) :
    TensorTT (fun i j x => T.metric (fun y => Matrix.of fun a b => q a b y) x i j) := by
  let A : Metric3 := fun y => Matrix.of fun i j => q i j y
  have hA (y : Space3) : (A y)ᵀ = A y := by
    ext i j
    exact congrFun (hq.symm j i) y
  have hSym (i j : Axis) : (fun x => T.metric A x i j) = fun x => T.metric A x j i := by
    funext x
    have h := (T.mat_transpose (A (T.point x))).trans (congrArg T.mat (hA (T.point x)))
    exact congrArg (fun B : Mat3 => B j i) h
  refine ⟨hSym, ?_, ?_⟩
  · intro x
    change (T.mat (A (T.point x))).trace = 0
    rw [T.mat_trace]
    exact hq.trace (T.point x)
  · intro j x
    have hDiv (b : Axis) : (∑ k, entryD A k b k (T.point x)) = 0 := by
      change (∑ k, partialD (q b k) k (T.point x)) = 0
      simpa only [hq.symm b] using hq.div b (T.point x)
    calc
      _ = ∑ k, entryD (T.metric A) k j k x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact congrArg (fun f : Function3 => partialD f k x) (hSym k j)
      _ = _ := by
        rw [T.div_metric (show MatSmooth 1 A from hs)]
        simp only [vec, Matrix.mulVec, dotProduct, hDiv, mul_zero, Finset.sum_const_zero]

theorem rotateData_tt {s : ℕ} {Z : FreeData s} (h : (readData Z).IsTT) :
    (readData (T.rotateData s Z)).IsTT := by
  rw [T.read_rotateData]
  have hq (i j : Axis) : ContDiff ℝ 1 ((readData Z).q i j) :=
    (sobValue_smooth (s + 2) 0 (Z.1.1 i j)).of_le
      (by exact_mod_cast (show 1 ≤ s + 2 by omega))
  have hp (i j : Axis) : ContDiff ℝ 1 ((readData Z).p i j) :=
    (sobValue_smooth (s + 1) 1 (Z.2.1 i j)).of_le (by simp)
  exact ⟨T.tensorTT_metric h.1 hq, (T.tensorTT_metric h.2 hp).scale _⟩

end SpatialSimilarity
end QG.Geometry
