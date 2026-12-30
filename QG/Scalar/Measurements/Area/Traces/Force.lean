import QG.Scalar.Measurements.Area.Traces.Screen

/-! Stability of the spatial displacement in the weighted energy norm.
No differentiated time evaluation on a weighted energy space is needed. -/

noncomputable section

open Filter Set Matrix
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null Geometry.Gauge QG.Scalar.Laboratory Barriers Fields
open private freeVariationTensor from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private coordinate_unit from QG.Scalar.Fields.Reconstruction.CausalNormal
open private annular_zero from QG.Scalar.Fields.Reconstruction.ReadingBasis

set_option maxHeartbeats 800000

/-- A metric with its normalized frame and free tangent. -/
structure Observer (c : Constants) (I : Band) (z : Amp) where
  g : ℝ → Metric4
  V : Set (ℝ × Four)
  field : MetricDomain g V
  E : Frame
  r : ℝ
  atTip : Vertex g (vertex I) E r
  tangent : Tangent g c z
  energy : SmoothEnergy (toEnergy c z)

variable {c : Constants} {I : Band} {z w : Amp}

def flatObserver (c : Constants) (I : Band) (hz : Annular z) : Observer c I z :=
  let h := (annular_domain c hz).choose_spec
  let e := observer_vertex h (vertex I)
  ⟨_,_,h,_,_,e.choose_spec,flat_tangent c z,annular_smooth c hz⟩

def physicalObserver {x : Realized c} (e : Canonical.Background x) (I : Band)
    (hz : SmoothEnergy (toEnergy c z)) : Observer c I z :=
  let h := (evolution_domain e hz).choose_spec.1
  let v := observer_vertex h (vertex I)
  ⟨_,_,h,_,_,v.choose_spec,physical_tangent e hz,hz⟩

namespace Observer

def U (o : Observer c I z) := rays o.g (vertex I) o.E

theorem flat_rays (c : Constants) (I : Band) (hz : Annular z) :
    Canonical.FlatCone.RaysAt c I z (flatObserver c I hz).U :=
  let o := flatObserver c I hz
  ⟨rays_vacuum o.field o.atTip, matched o.field o.atTip,
    fun _ => affine_rays o.field o.atTip⟩

theorem spatial (o : Observer c I z) (p : Four) (i j b : Axis) :
    matrixD (freeVariationTensor c z) b.succ p i.succ j.succ =
      c.kappa * spatialDerivative (position (freeFlight p.1 (toEnergy c z)) (tt i j)) [b] p.2 := by
  let H (q : Four) := freeVariationTensor c z q i.succ j.succ
  let f := position (freeFlight p.1 (toEnergy c z)) (tt i j)
  have hd : DifferentiableAt ℝ H p :=
    (o.tangent.entry o.field i.succ j.succ).differentiable one_ne_zero p
  have hφ : HasFDerivAt (fun y => (p.1,y)) (ContinuousLinearMap.inr ℝ ℝ Space3) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
  have he : HasFDerivAt (fun y => c.kappa * f y)
      ((fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ Space3)) p.2 :=
    hd.hasFDerivAt.comp p.2 (g := H) (f := fun y => (p.1,y)) hφ
  have hS : SmoothEnergy (freeFlight p.1 (toEnergy c z)) := fun m => freeFlight_X _ (o.energy m)
  have hf : DifferentiableAt ℝ f p.2 :=
    (QG.Scalar.Geometry.position_smooth_order hS (tt i j) 1).differentiable one_ne_zero _
  exact DFunLike.congr_fun (he.unique (hf.hasFDerivAt.const_mul c.kappa)) (axis b)

end Observer

def error (c : Constants) (z w : Amp) := xNorm 3 (toEnergy c z - toEnergy c w)

theorem error_nonneg (c : Constants) (z w : Amp) : 0 ≤ error c z w := Real.sqrt_nonneg _

private theorem entry_bound (c : Constants) (I : Band) :
    ∃ C > (0 : ℝ), ∀ {z w : Amp}, Observer c I z → Observer c I w → ∀ p i j,
      ‖freeVariationTensor c z p i j - freeVariationTensor c w p i j‖ ≤ C * error c z w ∧
      ∀ b : Axis, ‖matrixD (freeVariationTensor c z) b.succ p i j -
        matrixD (freeVariationTensor c w) b.succ p i j‖ ≤ C * error c z w := by
  obtain ⟨A,hA,hA'⟩ := free_position_error 3 [] (by decide)
  choose B hB hB' using fun b : Axis => free_position_error 3 [b] (by simp)
  let C := ‖c.kappa‖ * (A + ∑ b, B b) + 1
  have hp : ∀ b, 0 ≤ B b := fun b => (hB b).le
  have hsum : 0 ≤ ∑ b, B b := Finset.sum_nonneg (fun i _ => hp i)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun {z w} u v p i j => ?_⟩
  have h0 : 0 ≤ C * error c z w := mul_nonneg hC.le (error_nonneg _ _ _)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [freeVariationTensor,matrixD_apply,d4,h0]
  · simp [freeVariationTensor,matrixD_apply,d4,h0]
  · simp [freeVariationTensor,matrixD_apply,d4,h0]
  have hm (a : ℝ) (ha : a ≤ A + ∑ b, B b) (s t : ℝ) (hst : ‖s-t‖ ≤ a * error c z w) :
      ‖c.kappa * s - c.kappa * t‖ ≤ C * error c z w := by
    rw [← mul_sub,norm_mul]
    apply (mul_le_mul_of_nonneg_left hst (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)) (error_nonneg _ _ _)
  refine ⟨hm A (le_add_of_nonneg_right hsum) _ _
    (hA' u.energy v.energy (tt i j) p.1 p.2),?_⟩
  intro b
  rw [u.spatial,v.spatial]
  exact hm (B b) ((Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ b)).trans
    (le_add_of_nonneg_left hA.le)) _ _ (hB' b u.energy v.energy _ p.1 p.2)

private theorem pair_bound {M N : Tensor} {D : ℝ} (hd : ∀ i j, ‖M i j - N i j‖ ≤ D)
    {v w : Four} (hv : ∀ i, ‖at4 v i‖ ≤ 1) (hw : ∀ j, ‖at4 w j‖ ≤ 1) :
    ‖metricPair M v w - metricPair N v w‖ ≤ 16 * D := by
  unfold metricPair
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Index, ∑ _ : Index, D := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← sub_mul,← sub_mul,norm_mul,norm_mul]
      exact (mul_le_of_le_one_right (by positivity) (hw j)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hv i)).trans (hd i j))
    _ = 16 * D := by norm_num [Index,Finset.sum_const]; ring

theorem field_bound (c : Constants) (I : Band) :
    ∃ C > (0 : ℝ), ∀ {z w : Amp}, Observer c I z → Observer c I w → ∀ (n : Angle) p,
      (∀ i j, ‖freeMetricEntry c z p i j - freeMetricEntry c w p i j‖ ≤ C * error c z w) ∧
      ∀ b : Axis, ‖tilt c z p n.val b - tilt c w p n.val b‖ ≤ C * error c z w ∧
        ‖force c z p n.val b - force c w p n.val b‖ ≤ C * error c z w := by
  obtain ⟨A,hA,h⟩ := entry_bound c I
  refine ⟨16*A,by positivity,fun {z w} u v n p => ?_⟩
  have hdir : ∀ i, ‖at4 (-1,n.val) i‖ ≤ 1 :=
    Fin.cases (by simp [at4]) (fun i => (PiLp.norm_apply_le n.val i).trans_eq
      (mem_sphere_zero_iff_norm.mp n.property))
  rw [mul_assoc]
  have h₀ := mul_nonneg hA.le (error_nonneg c z w)
  refine ⟨fun i j => ((h u v p i.succ j.succ).1).trans (by linarith),fun b => ?_⟩
  have hb : ∀ i, ‖at4 (unit4 b.succ) i‖ ≤ 1 := by
    intro i
    rw [← coordinate_apply,coordinate_unit]
    split <;> norm_num
  refine ⟨pair_bound (fun i j => (h u v p i j).1) hdir hb,?_⟩
  have hf := pair_bound (fun i j => (h u v p i j).2 b) hdir hdir
  rw [force,force,← sub_div,norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

end QG.Scalar.Measurements.Area.Sky
