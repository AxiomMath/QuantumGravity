import QG.Scalar.Geometry.Flow.ScaleSmooth
import QG.Scalar.Geometry.Flow.LinearizedAxis

/-! Realize the physical gradient as an analytic map on each weighted phase
space of order at least two. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- Lower the weighted coordinate order by the indicated number of steps. -/
def scaleDrop : ℕ → Phase →L[ℝ] Phase
  | 0 => ContinuousLinearMap.id ℝ Phase
  | m + 1 => scaleDrop m ∘L scaleBase

theorem scaleDrop_coordinates (m : ℕ) {y : Amp} (hy : SmoothEnergy y) :
    scaleDrop m (coordinates (2 + m) y) = coordinates 2 y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change scaleDrop m (scaleBase (coordinates ((2 + m) + 1) y)) = _
    rw [← coordinates_lower (hy ((2 + m) + 1)), ih]

private theorem scaleBase_injective : Function.Injective scaleBase := by
  intro u v h
  funext i
  apply Lp.ext
  let w (k : Space3) : ℂ := (1 : ℂ) * ((1 / bracket k : ℝ) : ℂ)
  have hw : Measurable w := by unfold w bracket; fun_prop
  have hb (k : Space3) : ‖w k‖ ≤ 1 := by
    have hk : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hp : 0 < bracket k := zero_lt_one.trans_le hk
    simp only [w, one_mul, Complex.norm_real, Real.norm_eq_abs, one_div,
      abs_of_nonneg (inv_nonneg.mpr hp.le)]
    exact inv_le_one_of_one_le₀ hk
  change ⇑(u i) =ᵐ[volume] ⇑(v i)
  have hmul (p : Phase) : ⇑(scaleBase p i) =ᵐ[volume]
      fun k => ((1 / bracket k : ℝ) : ℂ) * p i k := by
    have he : scaleBase = mulPhase hw hb := rfl
    rw [he]
    exact (mulPhase_ae hw hb p i).mono (fun k hk => by simpa only [w, one_mul] using hk)
  filter_upwards [hmul u, hmul v] with k hu hv
  have he := congrArg (fun z : Phase => z i k) h
  change scaleBase u i k = scaleBase v i k at he
  rw [hu, hv] at he
  have hk : 0 < bracket k := by unfold bracket; positivity
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero hk.ne')) he

theorem scaleDrop_injective (m : ℕ) : Function.Injective (scaleDrop m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih => exact fun _ _ h => scaleBase_injective (ih h)

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- At order `2 + m`, this map evaluates the gradient on valid inputs of the
same order. Its recurrence recovers the next order from spatial derivatives. -/
def gradScale : ℕ → Phase → Phase
  | 0 => physicalRiesz ∘ G.load
  | m + 1 => fun z =>
    scaleBase (gradScale m (scaleBase z)) +
      ∑ j : Axis, scaleAxisLift j
        (fderiv ℝ (gradScale m) (scaleBase z) (scaleAxis j z))

theorem gradScale_analyticAt (m : ℕ) {z : Phase}
    (hz : scaleDrop m z ∈ Metric.ball 0 G.radius) : AnalyticAt ℝ (G.gradScale m) z := by
  induction m generalizing z with
  | zero => exact (physicalRiesz.analyticAt _).comp (G.analytic z hz)
  | succ m ih =>
    have h : AnalyticAt ℝ (G.gradScale m) (scaleBase z) := ih hz
    have hbase := (scaleBase.analyticAt _).comp (h.comp (scaleBase.analyticAt z))
    have hD := h.fderiv.comp (scaleBase.analyticAt z)
    have hterm (j : Axis) : AnalyticAt ℝ
        (fun w => scaleAxisLift j (fderiv ℝ (G.gradScale m) (scaleBase w) (scaleAxis j w))) z := by
      let app := ContinuousLinearMap.id ℝ (Phase →L[ℝ] Phase)
      exact ((scaleAxisLift j).analyticAt _).comp
        ((app.analyticAt_bilinear _).comp (hD.prod ((scaleAxis j).analyticAt z)))
    convert hbase.add (Finset.univ.analyticAt_sum (fun j _ => hterm j)) using 1
    funext w
    simp only [gradScale, Pi.add_apply, Finset.sum_apply, Function.comp_apply]

theorem gradScale_coordinates (m : ℕ) {y : Amp} (hy : inBall G.radius y) (hs : SmoothEnergy y) :
    G.gradScale m (coordinates (2 + m) y) = coordinates (2 + m) (G.grad y) := by
  induction m generalizing y with
  | zero => exact (coordinates_loadAmplitude _).symm
  | succ m ih =>
    let q := 2 + m
    have hg := G.grad_smoothEnergy hy hs
    have hdrop : scaleBase (coordinates (q + 1) y) = coordinates q y :=
      (coordinates_lower (hs (q + 1))).symm
    have ha : AnalyticAt ℝ (G.gradScale m) (coordinates q y) := by
      apply G.gradScale_analyticAt
      change scaleDrop m (coordinates (2 + m) y) ∈ _
      rw [scaleDrop_coordinates m hs]
      exact G.coordinates_mem hy
    have haxis (j : Axis) :
        fderiv ℝ (G.gradScale m) (coordinates q y) (scaleAxis j (coordinates (q + 1) y)) =
          coordinates q (spatialAxis j (G.grad y)) := by
      let u : ℝ → Space3 := fun t => t • axis j
      have hzero : DS.translate (u 0) y = y := by
        funext k
        simp [DS.translate, cis, u]
      have hd := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
        (spatialAxis_smooth q j hs).2 (congrArg (coordinates q) hzero.symm)
      rw [coordinates_spatialAxis (hs (q + 1)) j] at hd
      apply hd.unique ((spatialAxis_smooth q j hg).2.congr_of_eventuallyEq ?_)
      refine Eventually.of_forall fun t => ?_
      change G.gradScale m (coordinates q (DS.translate (u t) y)) =
        coordinates q (DS.translate (u t) (G.grad y))
      have hyt : inBall G.radius (DS.translate (u t) y) :=
        ⟨X_translate hy.1 _, by rw [xNorm_translate]; exact hy.2⟩
      have hst : SmoothEnergy (DS.translate (u t) y) := fun p => X_translate (hs p) _
      rw [ih hyt hst]
      exact SmallBranch.coordinates_congr (G.grad_smoothEnergy hyt hst q) (X_translate (hg q) _)
        (by simpa only [neg_neg] using G.grad_translate hy (-u t))
    change scaleBase (G.gradScale m (scaleBase (coordinates (q + 1) y))) +
      ∑ j : Axis, scaleAxisLift j
        (fderiv ℝ (G.gradScale m) (scaleBase (coordinates (q + 1) y))
          (scaleAxis j (coordinates (q + 1) y))) = coordinates (q + 1) (G.grad y)
    rw [hdrop, ih hy hs]
    simp_rw [haxis]
    exact (coordinates_succ (hg (q + 1))).symm

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
