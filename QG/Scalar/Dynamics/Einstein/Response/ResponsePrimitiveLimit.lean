import QG.Scalar.Dynamics.Einstein.Response.ResponsePrimitiveBound
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDuhamelApprox
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseAnnularPrimitive

/-! `sp:II:dy:brackets`. Extend the finite-pulse limit to the actual linear term at an
arbitrary Schwartz prefix. The annular approximation is chosen independently of the scale.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {W : Canonical.RadialDelay.Windows}
    {w : SplittingWindows N c}

theorem response_primitive_limit {x : Realized c} (e : Canonical.Background x)
    {G : Phase → Phase} (hG : AnalyticAt ℝ G 0)
    (hGeq : ∀ p, inBall e.radius p → G (coordinates 2 p) = coordinates 2 (e.grad p))
    (hGid : ∀ p ∈ freeSpace, fderiv ℝ G 0 p = p)
    (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (hCoeff : ResponsePulseLimit e C w)
    (T : ℝ) {u : Amp} (hu : Amplitude u) (hW : ∀ m, Amplitude (weightAmp (labelWeight m) u)) :
    Tendsto (fun l => coordinates 0 (toEnergy c (freeFlight T (broadFreePrimitive C w (lateShear c) l u) -
      broadFreePrimitive C w (lateShear c) l (freeFlight T u)))) atTop
      (𝓝 ((1/2 : ℝ) • ∫ s in 0..T, flightSpeed (T-s)
        (vacuumGradientSecond G (coordinates 2 (freeFlight s (toEnergy c u)))))) := by
  let M (y : Amp) := normAmp (weightAmp (labelWeight 4) y)
  let P := broadFreePrimitive C w (lateShear c)
  let F (y : Amp) (l : ℝ) := coordinates 0 (toEnergy c (freeFlight T (P l y) - P l (freeFlight T y)))
  let I (y : Amp) := (1/2 : ℝ) • ∫ s in 0..T, flightSpeed (T-s)
    (vacuumGradientSecond G (coordinates 2 (freeFlight s (toEnergy c y))))
  obtain ⟨K,_,hLip⟩ := response_primitive_bound C hw (lateShear c) T
  obtain ⟨a,ha,hNear,hNorm,hSource⟩ := response_duhamel_approx c G T hu hW
  have hDist : Tendsto (fun n => K * (M (a n) + M u) * M (a n - u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (((hNorm.add_const (M u)).const_mul K).mul hNear)
  have hI : Tendsto (fun n => I (a n)) atTop (𝓝 (I u)) :=
    hSource.const_smul (1/2:ℝ)
  change Tendsto (F u) atTop (𝓝 (I u))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : 0 < ε/3 := by positivity
  obtain ⟨n,h₁,h₂⟩ := ((hDist.eventually_lt_const ht).and (Metric.tendsto_nhds.mp hI _ ht)).exists
  have hA : Tendsto (F (a n)) atTop (𝓝 (I (a n))) :=
    response_annular_primitive e hG hGeq hGid C w hCoeff T (ha n)
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp hA _ ht] with l hl h₃
  have h₄ : dist (F u l) (F (a n) l) < ε/3 := by
    rw [dist_comm, dist_eq_norm]
    exact ((hLip hl (ha n).1 hu (response_annular_label_weight (ha n)) hW).2).trans_lt h₁
  calc
    _ ≤ dist (F u l) (F (a n) l) + dist (F (a n) l) (I u) := dist_triangle _ _ _
    _ ≤ dist (F u l) (F (a n) l) + (dist (F (a n) l) (I (a n)) + dist (I (a n)) (I u)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε/3 + (ε/3 + ε/3) := add_lt_add h₄ (add_lt_add h₃ h₂)
    _ = _ := by ring

end QG.Scalar.Fields
