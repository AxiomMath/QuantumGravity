import QG.Geometry.Constraints.MetricTangent
import QG.Geometry.Constraints.Sources

/-! First derivatives of the constraints on any finite parameter plane.
The argument tests the homogeneous equations against the variations
themselves, so the flat kernel check uses only the weighted bounds. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → Function3} {d n m e : ℕ} {z : E}
  {c : Constants} {C : Chart c} {L : E →ₗ[ℝ] Label}

structure DoubleZero (z : E) (f : E → Function3) : Prop where
  value (x : Space3) : f 0 x = 0
  tangent : Tangent z f 0

namespace DoubleZero

theorem product (z : E) (hf : Profile n d f) (hg : Profile m e g)
    (h : ∀ x, f 0 x = 0) (k : ∀ x, g 0 x = 0) :
    DoubleZero z (fun y x => f y x * g y x) := by
  refine ⟨fun x => by rw [h, zero_mul], ?_⟩
  simpa only [k, h, mul_zero, zero_mul, add_zero, Pi.zero_def] using
    (hf.tangent z).mul (hg.tangent z)

theorem left (ha : DoubleZero z f) (hg : Profile m e g) :
    DoubleZero z (fun y x => g y x * f y x) := by
  refine ⟨fun x => by rw [ha.value, mul_zero], ?_⟩
  simpa only [Pi.zero_def, mul_zero] using ha.tangent.mul_left ha.value hg

theorem right (ha : DoubleZero z f) (hg : Profile m e g) :
    DoubleZero z (fun y x => f y x * g y x) := by
  refine ⟨fun x => by rw [ha.value, zero_mul], ?_⟩
  simpa only [Pi.zero_def, zero_mul] using ha.tangent.mul_right ha.value hg

theorem add (ha : DoubleZero z f) (hb : DoubleZero z g) :
    DoubleZero z (fun y x => f y x + g y x) := by
  refine ⟨fun x => by rw [ha.value, hb.value, add_zero], ?_⟩
  simpa only [Pi.zero_def, add_zero] using ha.tangent.add hb.tangent

theorem sub (ha : DoubleZero z f) (hb : DoubleZero z g) :
    DoubleZero z (fun y x => f y x - g y x) := by
  refine ⟨fun x => by rw [ha.value, hb.value, sub_zero], ?_⟩
  simpa only [Pi.zero_def, sub_zero] using ha.tangent.sub hb.tangent

theorem sum {ι : Type*} {u : ι → E → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, DoubleZero z (u i)) :
    DoubleZero z (fun y x => ∑ i ∈ s, u i y x) := by
  refine ⟨fun x => Finset.sum_eq_zero fun i hi => (h i hi).value x, ?_⟩
  have he := Tangent.sum s (fun i hi => (h i hi).tangent)
  simpa only [Pi.zero_def, Finset.sum_const_zero] using he

end DoubleZero

namespace PlaneBounds

variable [FiniteDimensional ℝ E] (H : PlaneBounds C L) (z : E)
include H

theorem kinetic_zero :
    DoubleZero z (fun y => kinetic c (L y) (C.solve (L y))) := by
  have hπ := profile_pi L 0 7
  have ha (i : Axis) := (profile_phi L 1 3).diff i
  have h0 (i : Axis) (x : Space3) : diff i (fun y => ⇑((L y).1.2)) 0 x = 0 := by
    simp [diff, partialD]
  unfold kinetic
  simp only [pow_two, div_eq_mul_inv, mul_inv_rev]
  apply DoubleZero.add
  · apply DoubleZero.add
    · apply DoubleZero.left _ ((Profile.const 0 c.gamma).mul_left (H.inv_volume 0))
      apply DoubleZero.sub
      · unfold dot3
        exact DoubleZero.sum _ fun i _ => DoubleZero.sum _ fun j _ =>
          DoubleZero.product z (H.momentum 0 i j) (H.lower 0 i j)
            (by simp) (by simp)
      · exact (DoubleZero.product z (H.trace 0) (H.trace 0)
          (by simp [dot3]) (by simp [dot3])).right (Profile.const 0 _)
    · exact (DoubleZero.product z hπ hπ (by simp) (by simp)).right
        ((H.inv_volume 0).mul_right (Profile.const 0 _))
  · apply DoubleZero.left _ ((H.volume_form 0).mul_right (Profile.const 0 _))
    exact DoubleZero.sum _ fun i _ => DoubleZero.sum _ fun j _ =>
      DoubleZero.product z ((H.inverse 0 i j).mul_left (ha i)) (ha j)
        (by simp [partialD]) (h0 j)

theorem vector_source_zero (i : Axis) :
    DoubleZero z (fun y => vectorSource c (L y) (C.solve (L y)) i) := by
  unfold vectorSource
  simp only [div_eq_mul_inv]
  apply DoubleZero.add
  · apply DoubleZero.right _ (Profile.const 0 _)
    exact DoubleZero.sum _ fun k _ => DoubleZero.sum _ fun l _ =>
      DoubleZero.product z (H.gamma 0 i k l) (H.momentum 0 k l)
        (by simp [gamma_zero]) (by simp)
  · exact (DoubleZero.product z (profile_pi L 0 7) (Profile.sum _ fun j _ =>
      (H.inverse 0 i j).mul_left ((profile_phi L 1 3).diff j))
        (by simp) (by simp [diff, partialD])).right (Profile.const 0 _)

theorem scalar_double_zero :
    Tangent z (fun y => scalar3 (metric c (L y) (C.solve (L y)))) 0 := by
  have h := ((H.kinetic_zero z).left (Profile.const 0 c.gamma)).left (H.inv_volume 0)
  apply h.tangent.congr
  filter_upwards [smallData_plane L C.radii.1] with y hy
  funext x
  have hc := (C.branch _ hy).2.2.1
  rw [← constrained_curvature hc, curvatureVolume,
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (metric_det_pos hc x)).ne']

theorem scalar_first_zero : (potentialFirst C L z).u = 0 := by
  have hs : EndField (potentialFirst C L z).u :=
    (H.u 2).endField (fun _ : Fin 1 => z)
  have he := (H.tangent_trace z).unique (H.scalar_double_zero z)
  apply hs.harmonic
  intro x
  have hx := congrFun he x
  dsimp only [Pi.zero_apply] at hx
  rw [linear_curvature c _ hs.smooth] at hx
  linarith

theorem tangent_vectorLap (i : Axis) :
    Tangent z (fun y => vectorLap (C.solve (L y)).Y i)
      (vectorLap (potentialFirst C L z).Y i) := by
  have hd (a b k : Axis) := (((H.Y 0 a).tangent z).diff (H.Y 1 a) b).diff
    ((H.Y 2 a).diff b) k
  have ht := Tangent.sum Finset.univ fun k _ => ((H.Y 0 k).tangent z).diff (H.Y 1 k) k
  have hp := Profile.sum Finset.univ fun k _ => (H.Y 2 k).diff k
  exact (Tangent.sum Finset.univ fun k _ => hd i k k).add ((ht.diff hp i).scale (1/3))

theorem vector_first_zero : (potentialFirst C L z).Y = 0 := by
  apply longitudinal_kernel (fun i => (H.Y 2 i).endField (fun _ : Fin 1 => z))
  intro i x
  refine congrFun ((H.tangent_vectorLap z i).unique ((H.vector_source_zero z i).tangent.congr ?_)) x
  filter_upwards [smallData_plane L C.radii.1] with y hy
  have hs (j : Axis) : ContDiff ℝ 2 ((C.solve (L y)).Y j) := by
    simpa using (C.branch _ hy).1.2.1 j 2
  exact funext fun w => (constrained_vector (C.branch _ hy).2.2.1 hs i w).symm

end PlaneBounds
end QG.Geometry
