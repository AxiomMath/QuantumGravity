import QG.Scalar.Integration.ClockLines.RegisteredLineInverseCut
import QG.Scalar.Integration.ClockLines.RegisteredLineInverseEvents
import QG.Scalar.Scattering.Radial.RadialMotionCore

/-! Recover both guard resolutions by minimizing on invariant cuts.
The minimizing vectors stay in the cut by the operator graph, even
though the invariance test itself concerns only the diagonal form. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Recognition QG.Spectral
open Scattering (RadialMotion)

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
    (C : Spectrum x.H) (hC : C.nonnegative) (M : RadialMotion)

include hC

private theorem lineCut_minimum (P : Op x.H) (hP : IsStarProjection P)
    (stable : ∀ v, P v = v → ∃ y, Graph C.operator v y ∧ P y = y)
    (motion : Function.Commute P (M.act x))
    (price : ∀ v, P v = v → rawMean C (M.act x v) = rawMean C v)
    (v : x.H.E) (hv : P v = v) :
    M.act x (inversePower C 1 v) = inversePower C 1 (M.act x v) := by
  let T := M.act x
  let R := inversePower C 1
  let F (v u : x.H.E) := ‖u - v‖ ^ 2 + rawMean C u
  have hT : Isometry T := by
    unfold T
    rw [← funext (M.realAction_apply x)]
    exact (M.realAction x).isometry
  have hF (u : x.H.E) (hu : P u = u) : F (T v) (T u) = F v u := by
    unfold F
    rw [← dist_eq_norm, hT.dist_eq, dist_eq_norm, price _ hu]
  have min (w u : x.H.E) (hu : P u = u) :
      F w (R w) + ‖u - R w‖ ^ 2 ≤ F w u := by
    obtain ⟨y, hy, _⟩ := stable u hu
    let t : C.root.domain := ⟨u, operatorToRoot hC hy.choose⟩
    have eq := lineInverse_minimum C hC w t
    let z : C.root.domain := ⟨R w, lineInverse_root C hC w⟩
    change F w u = F w (R w) + ‖u - R w‖ ^ 2 + ‖C.root (t - z)‖ ^ 2 at eq
    rw [eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have fixed := lineInverse_cut C hC P hP stable
  have hR : P (R v) = R v := fixed _ hv
  have hTv : P (T v) = T v := (motion v).trans (congrArg T hv)
  obtain ⟨b, hb⟩ := M.act_surjective x (R (T v))
  change T b = R (T v) at hb
  have hPb : P b = b := hT.injective <| by
    change M.act x (P b) = T b
    rw [← motion b]
    change P (T b) = T b
    rw [hb]
    exact fixed _ hTv
  have lower : F v (R v) ≤ F (T v) (R (T v)) := by
    rw [← hb, hF b hPb]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (min v b hPb)
  have upper := min (T v) (T (R v)) ((motion _).trans (congrArg T hR))
  rw [hF _ hR] at upper
  have hz : ‖T (R v) - R (T v)‖ ^ 2 ≤ 0 := by linarith only [lower, upper]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))))

/-- Finite cut graph stability and equality of the first moment on
each cut imply radial commutation of every measurable event. -/
theorem lineCut_events (P : ℕ → Op x.H) (hP : ∀ N, IsStarProjection (P N))
    (limit : ∀ v, Tendsto (fun N => P N v) atTop (𝓝 v))
    (stable : ∀ N v, P N v = v → ∃ y, Graph C.operator v y ∧ P N y = y)
    (motion : ∀ N, Function.Commute (P N) (M.act x))
    (price : ∀ N v, P N v = v → rawMean C (M.act x v) = rawMean C v)
    (E : Set ℝ) (hE : MeasurableSet E) : Function.Commute (C.P E) (M.act x) := by
  have hT : Isometry (M.act x) := by
    rw [← funext (M.realAction_apply x)]
    exact (M.realAction x).isometry
  have h0 : M.act x 0 = 0 := by rw [← M.realAction_apply x, map_zero]
  symm
  refine lineInverse_events C hC _ hT h0 ?_ E hE
  intro v
  let R := inversePower C 1
  have left := (hT.continuous.tendsto (R v)).comp ((R.continuous.tendsto v).comp (limit v))
  have right := (R.continuous.tendsto (M.act x v)).comp ((hT.continuous.tendsto v).comp (limit v))
  apply tendsto_nhds_unique left
  apply right.congr'
  exact Eventually.of_forall fun N =>
    (lineCut_minimum C hC M (P N) (hP N) (stable N) (motion N) (price N)
      (P N v) (DFunLike.congr_fun (hP N).isIdempotentElem v)).symm

end QG.Scalar.Integration.RegisteredClockBlocks
