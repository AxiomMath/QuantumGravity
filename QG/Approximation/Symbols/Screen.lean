import QG.Approximation.Symbols.Reality
import QG.Approximation.Symbols.Plan
import QG.Approximation.Symbols.Axes
import QG.Geometry.Constraints.Gauge

/-! The same spatial change acts on every tensor entry. Radiality keeps
the Fourier divergence zero. Both inverses act jointly continuously. -/

noncomputable section
open SchwartzMap FourierTransform LineDeriv
open scoped FourierTransform InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry

theorem complexify_deriv (j : Axis) (u : Test) :
    complexify (testD j u) = lineDerivOp (axis j) (complexify u) := by
  ext x
  rw [lineDerivOp_apply_eq_fderiv]
  change Complex.ofRealCLM (fderiv ℝ u x (axis j)) =
    (fderiv ℝ (Complex.ofRealCLM ∘ u) x) (axis j)
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (u.differentiable _),
    ContinuousLinearMap.fderiv]
  rfl

theorem analyze_deriv (j : Axis) (u : Test) (k : Space3) :
    analyze (testD j u) k = Complex.I * ⟪k, axis j⟫_ℝ * analyze u k := by
  have ht : Function.HasTemperateGrowth (fun x : Space3 => ⟪x, axis j⟫_ℝ) :=
    ((innerSL ℝ).flip (axis j)).hasTemperateGrowth
  change 𝓕 (complexify (testD j u)) (angularScale k) = _ * 𝓕 (complexify u) (angularScale k)
  rw [complexify_deriv, fourier_lineDerivOp_eq, smul_apply,
    smulLeftCLM_apply_apply ht, smul_eq_mul, Complex.real_smul]
  rw [show angularScale k = (2 * Real.pi)⁻¹ • k from rfl, real_inner_smul_left]
  have hp := Real.pi_pos
  push_cast
  field_simp

namespace SpatialChange

variable {f g : SpatialFamily} (h : SpatialChange f g) (i : SpatialChange g f)

theorem divergence (t : Code) (u : Axis → Test) (hu : ∑ j, testD j (u j) = 0) :
    ∑ j, testD j (h.onTest i t (u j)) = 0 := by
  apply analyze_injective
  rw [map_sum, map_zero]
  ext x
  obtain ⟨a,ha,he⟩ := h.ray t x
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')
  calc
    _ = (multiplier f t x : ℂ) * analyze (∑ j, testD j (u j)) (f t x) := by
      rw [map_sum, sum_apply, sum_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [analyze_deriv, analyze_onTest, pull_apply, Complex.real_smul,
        analyze_deriv, he, real_inner_smul_left, Complex.ofReal_mul]
      ring
    _ = _ := by simp [hu]

def onTT (t : Code) (u : TT) : TT :=
  ⟨fun j k => h.onTest i t (u.val j k), Submodule.subset_span (by
    refine ⟨fun j k => congrArg _ ((tt_spec u).1 j k), fun x => ?_, fun k x => ?_⟩
    · rw [← sum_apply, ← map_sum, tt_trace, map_zero]
      rfl
    · have he := h.divergence i t (fun j => u.val j k) (tt_div u k)
      exact (sum_apply _ _ x).symm.trans
        (congrArg (fun f : Test => f x) he))⟩

theorem onTT_inverse (t : Code) (u : TT) : h.onTT i t (i.onTT h t u) = u := by
  apply Subtype.ext
  funext j k
  exact h.onTest_inverse i _ _

theorem onTT_continuous (t : Code) : Continuous (h.onTT i t) :=
  Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun k =>
    (h.onTest i t).continuous.comp ((continuous_apply k).comp
      ((continuous_apply j).comp continuous_subtype_val))) _

def tensorEquiv (t : Code) : TT ≃L[ℝ] TT where
  toFun := h.onTT i t
  invFun := i.onTT h t
  left_inv := i.onTT_inverse h t
  right_inv := h.onTT_inverse i t
  map_add' u v := Subtype.ext (funext fun j => funext fun k =>
    (h.onTest i t).map_add (u.val j k) (v.val j k))
  map_smul' r u := Subtype.ext (funext fun j => funext fun k =>
    (h.onTest i t).map_smul r (u.val j k))
  continuous_toFun := h.onTT_continuous i t
  continuous_invFun := i.onTT_continuous h t

theorem continuous_tensor {T : Type} [TopologicalSpace T] [CompactSpace T] {e : T → Code}
    (he : Continuous e) : Continuous (fun z : T × TT => h.tensorEquiv i (e z.1) z.2) :=
  Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun k =>
    (h.continuous_test i he).comp (continuous_fst.prodMk ((continuous_apply k).comp
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))))) _

end SpatialChange

namespace Direction
variable (D : Direction)

def action : ShapeAction D.flow where
  tensor θ := D.forward_spec.tensorEquiv D.backward_spec (encode θ.val)
  scalar θ := D.forward_spec.testEquiv D.backward_spec (encode θ.val)
  tensor_pull θ u j k := D.forward_spec.transform_onTest D.backward_spec _ (u.val j k)
  scalar_pull θ u := D.forward_spec.transform_onTest D.backward_spec _ u
  continuous_tensor b u := by
    have hs := (D.forward_spec.continuous_tensor D.backward_spec (continuous_encode b)).comp
      (continuous_id.prodMk (continuous_const (y := u)))
    exact hs
  continuous_scalar b u := by
    have hs := (D.forward_spec.continuous_test D.backward_spec (continuous_encode b)).comp
      (continuous_id.prodMk (continuous_const (y := u)))
    exact hs

theorem continuous_inverse (bg bs : ℕ) :
    Continuous fun z : (Shape bg × Shape bs) × Slice =>
      (D.action.change (boxParameters z.1)).symm z.2 := by
  have hg := D.backward_spec.continuous_tensor D.forward_spec (continuous_encode bg)
  have hs := D.backward_spec.continuous_test D.forward_spec (continuous_encode bs)
  have ht : Continuous (fun z : (Shape bg × Shape bs) × Slice => (z.1.1,z.2.1)) :=
    continuous_fst.fst.prodMk continuous_snd.fst
  have hu : Continuous (fun z : (Shape bg × Shape bs) × Slice => (z.1.2,z.2.2)) :=
    continuous_fst.snd.prodMk continuous_snd.snd
  have hc := (hg.comp ht).prodMk (hs.comp hu)
  exact hc

theorem weighted_projection (m : Modes) (h : SplitOrtho m)
    (hb : ShapeAction.OriginalBound m h) :
    D.action.EighthMomentBound m h :=
  D.action.bound_of_original m h hb D.continuous_inverse

end Direction

theorem shaped_axes :
    ∃ (D : ShapeFlow) (_ : ShapeAction D) (m : Modes), SplitOrtho m := by
  obtain ⟨D⟩ := direction_exists
  obtain ⟨m,h⟩ := dense_axes
  exact ⟨D.flow,D.action,m,h⟩

end QG.Approximation
