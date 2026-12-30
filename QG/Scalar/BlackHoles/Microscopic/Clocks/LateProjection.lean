import QG.Canonical.BlackHoles.LateRanges
import QG.Witness.Apparatus
import QG.Witness.MatrixEntries

/-! The full late source projections are pairwise orthogonal on the
actual high-clock realization. No restriction to the original band or
to a single face is taken. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
variable (D : Canonical.BH.HighClock x f J)

private def lineLate (j : ℕ) : Set ℝ := {z | 3 * Δ D.s j < |z|}

private theorem lineLate_measurable (j : ℕ) : MeasurableSet (lineLate D j) :=
  measurableSet_lt measurable_const continuous_abs.measurable

private def lateLeg (j : ℕ) : Op (D.H j) :=
  (D.join j).right.pull (D.line.X.P (lineLate D j))

private theorem lateLeg_project (j : ℕ) : IsStarProjection (lateLeg D j) := by
  let S := lineLate D j
  have hS := lineLate_measurable D j
  let P := D.line.X.P S
  have hP : P * P = P := by rw [← D.line.X.inter S S hS hS, Set.inter_self]
  have hstar := D.line.X.symm S hS
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · apply onTotal (QG.Witness.pairTotal (D.join j))
    rintro ⟨u, v⟩
    have h := DFunLike.congr_fun hP v
    change P (P v) = P v at h
    simp only [lateLeg, mul_apply_eq_comp, Split.second]
    change (D.join j).pair u (P (P v)) = (D.join j).pair u (P v)
    rw [h]
  · change ((D.join j).right.pull P).adjoint = (D.join j).right.pull P
    rw [← QG.Witness.pullAdjoint, hstar.adjoint_eq]

private def lateIso (j : ℕ) : Iso (D.H j) x.H :=
  (f.placement.symm.trans f.binding.symm).toLinearIsometry.comp (D.put j)

private theorem lateIso_adjoint (j : ℕ) (v : x.H.E) :
    (lateIso D j).toContinuousLinearMap.adjoint v =
      (D.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v)) := by
  change (unitaryOp (f.placement.symm.trans f.binding.symm) ∘L
    (D.put j).toContinuousLinearMap).adjoint v = _
  let U := f.placement.symm.trans f.binding.symm
  rw [ContinuousLinearMap.adjoint_comp,
    show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  rfl

/-- Full late source projection in the physical field, before the
emission rotation. -/
def lateProjection (j : ℕ) : Op x.H :=
  if D.s.floor ≤ j then
    (lateIso D j).toContinuousLinearMap ∘L lateLeg D j ∘L
      (lateIso D j).toContinuousLinearMap.adjoint
  else 0

theorem lateProjection_apply (j : ℕ) (v : x.H.E) :
    lateProjection D j v = QG.Canonical.LateRanges.lateBlock D j v := by
  unfold lateProjection QG.Canonical.LateRanges.lateBlock
  split
  · change lateIso D j (lateLeg D j ((lateIso D j).toContinuousLinearMap.adjoint v)) = _
    rw [lateIso_adjoint]
    rfl
  · rfl

theorem lateProjection_project (j : ℕ) : Body.project (lateProjection D j) := by
  unfold lateProjection
  split
  · let V := (lateIso D j).toContinuousLinearMap
    let P := lateLeg D j
    have hP := lateLeg_project D j
    have hV (v : (D.H j).E) : V.adjoint (V v) = v := adjointIso _ _
    refine ⟨?_, ?_⟩
    · change IsSelfAdjoint (V ∘L P ∘L V.adjoint)
      apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
      have hs : P.adjoint = P := hP.isSelfAdjoint.adjoint_eq
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        hs, ContinuousLinearMap.comp_assoc]
    · ext v
      change V (P (V.adjoint (V (P (V.adjoint v))))) = V (P (V.adjoint v))
      rw [hV, show P (P (V.adjoint v)) = P (V.adjoint v) from
          DFunLike.congr_fun hP.isIdempotentElem.eq (V.adjoint v)]
  · exact ⟨by simp [IsSelfAdjoint], by simp⟩

private theorem lateIso_cross {i j : ℕ} (hij : i ≠ j) (v : (D.H j).E) :
    (lateIso D i).toContinuousLinearMap.adjoint (lateIso D j v) = 0 := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  change ⟪(f.placement.symm.trans f.binding.symm) (D.put i u),
    (f.placement.symm.trans f.binding.symm) (D.put j v)⟫_ℂ = 0
  rw [LinearIsometryEquiv.inner_map_map]
  exact D.separate i j hij u v

theorem lateProjection_apart : Pairwise (fun i j => lateProjection D i * lateProjection D j = 0) := by
  intro i j hij
  unfold lateProjection
  split
  · split
    · ext v
      change lateIso D i (lateLeg D i ((lateIso D i).toContinuousLinearMap.adjoint
        (lateIso D j (lateLeg D j ((lateIso D j).toContinuousLinearMap.adjoint v))))) = 0
      rw [lateIso_cross D hij, map_zero, map_zero]
    · exact mul_zero _
  · exact zero_mul _

end QG.Scalar.Microscopic
