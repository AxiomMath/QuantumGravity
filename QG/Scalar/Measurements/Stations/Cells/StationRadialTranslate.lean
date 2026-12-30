import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Strong time derivatives of translations of compactly supported data. -/

open BoundedContinuousFunction Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private def stationRadialShift (f : (ℝ × ℝ) →ᵇ ℝ) (t : ℝ) : (ℝ × ℝ) →ᵇ ℝ :=
  f.compContinuous ⟨fun p => (p.1+t,p.2), by fun_prop⟩

private theorem stationRadialShift_uniformContinuous {f : (ℝ × ℝ) →ᵇ ℝ}
    (hf : UniformContinuous f) : UniformContinuous (stationRadialShift f) := by
  rw [Metric.uniformContinuous_iff_le] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := hf ε hε
  refine ⟨δ, hδ, fun {s t} hst => (BoundedContinuousFunction.dist_le hε.le).2 ?_⟩
  intro p
  change dist (f (p.1+s,p.2)) (f (p.1+t,p.2)) ≤ ε
  apply hclose
  rw [dist_prod_same_right, dist_eq_norm, add_sub_add_left_eq_sub]
  simpa only [dist_eq_norm] using hst

private theorem stationRadialShift_hasDerivAt {f f' : (ℝ × ℝ) →ᵇ ℝ}
    (hf' : UniformContinuous f')
    (hd : ∀ t x : ℝ, HasDerivAt (fun s => f (s,x)) (f' (t,x)) t) (t : ℝ) :
    HasDerivAt (stationRadialShift f) (stationRadialShift f' t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hf' ε hε
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).2 fun p => ?_
  let r (z : ℝ) := f (p.1+z,p.2) - z * f' (p.1+t,p.2)
  have hr (z : ℝ) : HasDerivAt r (f' (p.1+z,p.2) - f' (p.1+t,p.2)) z := by
    simpa only [r, one_mul] using
      ((hd (p.1+z) p.2).comp_const_add p.1 z).fun_sub
        ((hasDerivAt_id' z).mul_const (f' (p.1+t,p.2)))
  have hbound (z : ℝ) (hz : z ∈ segment ℝ t s) :
      ‖f' (p.1+z,p.2) - f' (p.1+t,p.2)‖ ≤ ε := by
    rw [← dist_eq_norm]
    apply (hclose ?_).le
    rw [dist_prod_same_right, dist_eq_norm, add_sub_add_left_eq_sub]
    exact (norm_sub_le_of_mem_segment hz).trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hs)
  have hmean : ‖r s - r t‖ ≤ ε * ‖s - t‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hr z).hasDerivWithinAt) hbound (convex_segment t s)
      (left_mem_segment ℝ t s) (right_mem_segment ℝ t s)
  change ‖f (p.1+s,p.2) - f (p.1+t,p.2) - (s-t) * f' (p.1+t,p.2)‖ ≤ _
  calc
    _ = ‖r s - r t‖ := by
      congr 1
      dsimp only [r]
      ring
    _ ≤ _ := hmean

private theorem stationRadialShift_contDiff (d : ℕ) {F : ℕ → ((ℝ × ℝ) →ᵇ ℝ)}
    (hu : ∀ i ≤ d, UniformContinuous (F i))
    (hd : ∀ i < d, ∀ t x : ℝ, HasDerivAt (fun s => F i (s,x)) (F (i+1) (t,x)) t) :
    ContDiff ℝ (↑d : WithTop ℕ∞) (stationRadialShift (F 0)) := by
  induction d generalizing F with
  | zero =>
    simpa only [Nat.cast_zero, contDiff_zero] using
      (stationRadialShift_uniformContinuous (hu 0 le_rfl)).continuous
  | succ d ih =>
    have hderiv (t : ℝ) :
        HasDerivAt (stationRadialShift (F 0)) (stationRadialShift (F 1) t) t :=
      stationRadialShift_hasDerivAt (hu 1 (Nat.succ_le_succ (Nat.zero_le _)))
        (hd 0 (Nat.zero_lt_succ _)) t
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext (fun t => (hderiv t).deriv)]
    refine ⟨fun t => (hderiv t).differentiableAt, by simp, ?_⟩
    exact ih (F := fun i => F (i+1)) (fun i hi => hu (i+1) (Nat.succ_le_succ hi))
      (fun i hi => hd (i+1) (Nat.succ_lt_succ hi))

/-- Translation in the first coordinate has the stated finite regularity in the uniform norm. -/
theorem stationRadialTranslate {d : ℕ} {f : ℕ → ℝ × ℝ → ℝ}
    (hs : ∀ i ≤ d, Continuous (f i) ∧ HasCompactSupport (f i))
    (hd : ∀ i < d, ∀ t x : ℝ, HasDerivAt (fun s => f i (s,x)) (f (i+1) (t,x)) t) :
    ∃ g : ℝ → ((ℝ × ℝ) →ᵇ ℝ), ContDiff ℝ (↑d : WithTop ℕ∞) g ∧
      ∀ t : ℝ, ∀ p : ℝ × ℝ, g t p = f 0 (p.1+t,p.2) := by
  let F (i : ℕ) : (ℝ × ℝ) →ᵇ ℝ :=
    if hi : i ≤ d then ofCompactSupport (f i) (hs i hi).1 (hs i hi).2 else 0
  have hF (i : ℕ) (hi : i ≤ d) : ⇑(F i) = f i := by
    simp only [F, dite_eq_left hi]
    rfl
  refine ⟨stationRadialShift (F 0), stationRadialShift_contDiff d ?_ ?_, ?_⟩
  · intro i hi
    rw [hF i hi]
    exact (hs i hi).2.uniformContinuous_of_continuous (hs i hi).1
  · intro i hi t x
    simpa only [hF i hi.le, hF (i+1) (Nat.succ_le_of_lt hi)] using hd i hi t x
  · intro t p
    change F 0 (p.1+t,p.2) = f 0 (p.1+t,p.2)
    rw [hF 0 (Nat.zero_le d)]


end QG.Scalar.Measurements.Stations
