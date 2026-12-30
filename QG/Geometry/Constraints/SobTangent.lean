import QG.Geometry.Constraints.AnalyticBranch
import QG.Geometry.Constraints.WeightedTT

/-! Directional differentiation in the ambient weighted space. Spatial
differentiation is a bounded map with loss of one derivative. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s d : ℕ} {q : Bool} {f : E → Function3} {a : Function3} {v : E}

theorem hasDeriv_line {A : E → F} {L : E →L[ℝ] F}
    (h : HasFDerivAt A L 0) (v : E) :
    HasDerivAt (fun t : ℝ => A (t • v)) (L v) 0 := by
  have ht : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  exact h.comp_hasDerivAt_of_eq 0 ht (zero_smul ℝ v).symm

theorem tangent_sob {U : E → Sob (s+1) d} {L : E →L[ℝ] Sob (s+1) d}
    (hu : HasFDerivAt U L 0) (v : E) :
    Tangent v (fun y => ⇑(sobValue s d (U y))) (sobValue s d (L v)) :=
  fun x => (sobEval s d x).hasFDerivAt.comp_hasDerivAt 0 (hasDeriv_line hu v)

theorem tangent_sob_zero {U : E → Sob (s+1) d}
    (hu : HasFDerivAt U (0 : E →L[ℝ] Sob (s+1) d) 0) (v : E) :
    Tangent v (fun y => ⇑(sobValue s d (U y))) 0 := by
  have h := tangent_sob hu v
  rw [zero_apply, map_zero] at h
  exact h

theorem SobGerm.tangent_zero (h : SobGerm s d true f) (v : E) : Tangent v f 0 := by
  obtain ⟨F, _, _, hf, hd⟩ := h
  exact (tangent_sob_zero (hd rfl).1 v).congr (hf.mono fun _ h => h.symm)

theorem SobGerm.spatial_tangent (h : SobGerm (s+1) d q f) (ha : Tangent v f a) (i : Axis) :
    Tangent v (Geometry.diff i f) (partialD a i) := by
  obtain ⟨F, _, hF, he, _⟩ := h
  let D := sobDeriv (s+1) d i
  have hd := hF.differentiableAt.hasFDerivAt
  rw [ha.unique ((tangent_sob hd v).congr (he.mono fun _ h => h.symm)), sobValue_deriv]
  apply (tangent_sob (D.hasFDerivAt.comp 0 hd) v).congr
  filter_upwards [he] with y hy
  rw [Geometry.diff, hy, sobValue_deriv]
  rfl

theorem tangent_of_remainder {g : E → Function3}
    (h : SobGerm s d true (fun y x => f y x - g y x)) (hg : Tangent v g a) :
    Tangent v f a := by
  have he := (h.tangent_zero v).add hg
  simpa only [Pi.zero_apply, zero_add, sub_add_cancel] using he

set_option synthInstance.maxSize 1024

theorem readData_tt_smul {Z : FreeData s} (hz : (readData Z).IsTT) (t : ℝ) :
    (readData (t • Z)).IsTT := by
  have hs (z : Axis → Axis → Function3) (h : TensorTT z) :
      TensorTT (fun i j x => t * z i j x) := by
    refine ⟨fun i j => by rw [h.symm i j], fun x => ?_, fun j x => ?_⟩
    · rw [← Finset.mul_sum, h.trace, mul_zero]
    · simp only [partialD_scale, ← Finset.mul_sum, h.div, mul_zero]
  have hq : (readData (t • Z)).q = fun i j x => t * (readData Z).q i j x := by
    funext i j x
    simp [readData]
  have hp : (readData (t • Z)).p = fun i j x => t * (readData Z).p i j x := by
    funext i j x
    simp [readData]
  rw [Fields.IsTT, hq, hp]
  exact ⟨hs _ hz.1, hs _ hz.2⟩

namespace SolutionGerm
variable {c : Constants} (S : SolutionGerm c s) (Z : FreeData s)

theorem tangent_u :
    Tangent Z (fun y => (readPotential (S.solve y)).u) 0 := by
  have h := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp 0 S.flat
  rw [ContinuousLinearMap.comp_zero] at h
  exact tangent_sob_zero h Z

theorem tangent_Y (i : Axis) :
    Tangent Z (fun y => (readPotential (S.solve y)).Y i) 0 := by
  let P : Unknown s →L[ℝ] Sob (s+3) 0 :=
    ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ _ _
  have h := P.hasFDerivAt.comp 0 S.flat
  rw [ContinuousLinearMap.comp_zero] at h
  exact tangent_sob_zero h Z

theorem tangent_P (i j : Axis) :
    Tangent Z (fun y x => (readData y).momentum c (readPotential (S.solve y)) x i j)
      (fun x => (readData Z).p i j x / c.kappa) := by
  have hp : Tangent Z (fun y => (readData y).p i j) ((readData Z).p i j) := by
    intro x
    simpa [readData] using (hasDerivAt_id' (0 : ℝ)).mul_const ((readData Z).p i j x)
  have hY (k l : Axis) := (S.bounds.Y k).spatial_tangent (S.tangent_Y Z k) l
  have h := ((((hp.div_const c.kappa).add (hY j i)).add (hY i j))).sub
    ((Tangent.sum Finset.univ fun k _ => hY k k).scale (2/3 * kr i j))
  have hz (i : Axis) : partialD 0 i = 0 := by simp
  simpa only [Fields.momentum, Matrix.of_apply, diff, hz, Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero, sub_zero] using h

end SolutionGerm
end QG.Geometry
