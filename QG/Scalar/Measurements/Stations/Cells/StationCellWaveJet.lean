import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import QG.Scalar.Measurements.Stations.Cells.StationCellForce

/-! Vanishing time jets of the conformal wave residual on the face. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationCellWaveOp (V w : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  -(2 * deriv (fun x => deriv (fun t => w (t,x)) z.1) z.2 +
    deriv (deriv (fun x => w (z.1,x))) z.2) + V z * w z

private def wavePartial (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z v

private theorem wavePartial_time {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun t => f (t,z.2)) z.1 = wavePartial (1,0) f z :=
  (hf.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

private theorem wavePartial_space {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun x => f (z.1,x)) z.2 = wavePartial (0,1) f z :=
  (hf.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv

private theorem wavePartial_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : ℝ × ℝ) : ContDiff ℝ ∞ (wavePartial v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem wavePartial_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (u v : ℝ × ℝ) :
    wavePartial u (wavePartial v f) = wavePartial v (wavePartial u f) := by
  funext z
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have hEval (a b : ℝ × ℝ) :
      wavePartial a (wavePartial b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
    have hComp := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt
      (x := fderiv ℝ f z)).comp z hd.hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ b) ∘ fderiv ℝ f) z a = _
    rw [hComp.fderiv]
    rfl
  rw [hEval u v, hEval v u]
  exact (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) u v

private theorem waveTime_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (((wavePartial (1,0))^[j]) f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact wavePartial_smooth ih _

private theorem waveTime_eval {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ)
    (z : ℝ × ℝ) :
    (((wavePartial (1,0))^[j]) f) z = iteratedDeriv j (fun t => f (t,z.2)) z.1 := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',
      ← wavePartial_time ((waveTime_smooth hf j).differentiable (by simp) z),
      iteratedDeriv_succ]
    exact congrArg (fun g : ℝ → ℝ => deriv g z.1) (funext fun t => ih (t,z.2))

private theorem waveTime_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ((wavePartial (1,0))^[j]) (wavePartial (0,1) f) =
      wavePartial (0,1) (((wavePartial (1,0))^[j]) f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      wavePartial_comm (waveTime_smooth hf j)]

private theorem wavePartial_eventuallyZero {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : f =ᶠ[𝓝 z] 0) (v : ℝ × ℝ) : wavePartial v f =ᶠ[𝓝 z] 0 :=
  hf.eventuallyEq_nhds.mono fun _ hq => by simp [wavePartial, hq.fderiv_eq (𝕜 := ℝ)]

private theorem waveOp_eq_partials {V w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    stationCellWaveOp V w =
      fun z => -(2 * wavePartial (0,1) (wavePartial (1,0) w) z +
        wavePartial (0,1) (wavePartial (0,1) w) z) + V z * w z := by
  funext z
  have hTime : (fun y => deriv (fun t => w (t,y)) z.1) =
      fun y => wavePartial (1,0) w (z.1,y) :=
    funext fun y => wavePartial_time (hw.differentiable (by simp) (z.1,y))
  have hSpace : deriv (fun y => w (z.1,y)) = fun y => wavePartial (0,1) w (z.1,y) :=
    funext fun y => wavePartial_space (hw.differentiable (by simp) (z.1,y))
  rw [stationCellWaveOp, hTime, hSpace,
    wavePartial_space ((wavePartial_smooth hw (1,0)).differentiable (by simp) z),
    wavePartial_space ((wavePartial_smooth hw (0,1)).differentiable (by simp) z)]

theorem stationCellWaveJet {V w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hV : ∀ z ∈ tsupport w, ContDiffAt ℝ ∞ V z)
    {b : ℝ} {d : ℕ} {F : ℕ → ℝ → ℝ}
    (ht : ∀ j ≤ d, ∀ x, iteratedDeriv j (fun t => w (t,x)) b = F j x)
    (he : ∀ j < d, ∀ x, 2 * deriv (F (j+1)) x + deriv (deriv (F j)) x =
      stationCellForce (fun i y => iteratedDeriv i (fun t => V (t,y)) b) F j x) :
    ∀ j < d, ∀ x, iteratedDeriv j (fun t => stationCellWaveOp V w (t,x)) b = 0 := by
  intro j hj x
  let Dt := wavePartial (1,0)
  let Dx := wavePartial (0,1)
  have htSmooth : ContDiff ℝ ∞ (Dt w) := wavePartial_smooth hw _
  have hxSmooth : ContDiff ℝ ∞ (Dx w) := wavePartial_smooth hw _
  rw [waveOp_eq_partials hw]
  have hLine : ContDiff ℝ ∞ (fun t : ℝ => (t,x)) := contDiff_id.prodMk contDiff_const
  by_cases hx : (b,x) ∈ tsupport w
  · have hTrace (i : ℕ) (hi : i ≤ d) : (fun y => ((Dt^[i]) w) (b,y)) = F i :=
      funext fun y => (waveTime_eval hw i (b,y)).trans (ht i hi y)
    have hMixed :
        iteratedDeriv j (fun t => Dx (Dt w) (t,x)) b = deriv (F (j+1)) x := calc
      _ = (((Dt^[j]) (Dx (Dt w)))) (b,x) :=
        (waveTime_eval (wavePartial_smooth htSmooth _) j (b,x)).symm
      _ = Dx (((Dt^[j+1]) w)) (b,x) := by
        rw [waveTime_comm htSmooth j, Function.iterate_succ_apply]
      _ = _ :=
        (wavePartial_space ((waveTime_smooth hw (j+1)).differentiable (by simp) (b,x))).symm.trans
          (congrArg (fun f : ℝ → ℝ => deriv f x) (hTrace (j+1) hj))
    have hSecond :
        iteratedDeriv j (fun t => Dx (Dx w) (t,x)) b = deriv (deriv (F j)) x := calc
      _ = (((Dt^[j]) (Dx (Dx w)))) (b,x) :=
        (waveTime_eval (wavePartial_smooth hxSmooth _) j (b,x)).symm
      _ = Dx (Dx (((Dt^[j]) w))) (b,x) := by
        rw [waveTime_comm hxSmooth j, waveTime_comm hw j]
      _ = _ := by
        have hs := waveTime_smooth hw j
        have hSpace : (fun y => Dx (((Dt^[j]) w)) (b,y)) = deriv (F j) := by
          rw [← hTrace j hj.le]
          exact funext fun y => (wavePartial_space (hs.differentiable (by simp) (b,y))).symm
        exact (wavePartial_space ((wavePartial_smooth hs (0,1)).differentiable (by simp) (b,x))).symm.trans
          (congrArg (fun f : ℝ → ℝ => deriv f x) hSpace)
    have hVs : ContDiffAt ℝ j (fun t => V (t,x)) b :=
      (((hV (b,x) hx).comp b hLine.contDiffAt).of_le (by simp))
    have hWs : ContDiffAt ℝ j (fun t => w (t,x)) b := (hw.comp hLine).contDiffAt.of_le (by simp)
    have hProduct : iteratedDeriv j (fun t => V (t,x) * w (t,x)) b =
        stationCellForce (fun i y => iteratedDeriv i (fun t => V (t,y)) b) F j x := by
      simp_rw [mul_comm (V _) (w _)]
      rw [iteratedDeriv_fun_mul hWs hVs, stationCellForce, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by
        rw [ht i ((Nat.le_of_lt_succ i.isLt).trans hj.le), mul_assoc, mul_comm (F i x)]
    have hM : ContDiffAt ℝ j (fun t => Dx (Dt w) (t,x)) b :=
      ((wavePartial_smooth htSmooth (0,1)).comp hLine).contDiffAt.of_le (by simp)
    have hS : ContDiffAt ℝ j (fun t => Dx (Dx w) (t,x)) b :=
      ((wavePartial_smooth hxSmooth (0,1)).comp hLine).contDiffAt.of_le (by simp)
    have h2M : ContDiffAt ℝ j (fun t => 2 * Dx (Dt w) (t,x)) b := contDiffAt_const.mul hM
    rw [iteratedDeriv_fun_add (h2M.add hS).neg (hVs.mul hWs), iteratedDeriv_fun_neg,
      iteratedDeriv_fun_add h2M hS, iteratedDeriv_const_mul_field,
      hMixed, hSecond, hProduct, he j hj x, neg_add_cancel]
  · have hZero : w =ᶠ[𝓝 (b,x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hMixed := wavePartial_eventuallyZero (wavePartial_eventuallyZero hZero (1,0)) (0,1)
    have hSecond := wavePartial_eventuallyZero (wavePartial_eventuallyZero hZero (0,1)) (0,1)
    have hResidual : (fun z => -(2 * Dx (Dt w) z + Dx (Dx w) z) + V z * w z)
        =ᶠ[𝓝 (b,x)] 0 := by
      filter_upwards [hZero, hMixed, hSecond] with z hz hm hs
      change w z = 0 at hz
      change Dx (Dt w) z = 0 at hm
      change Dx (Dx w) z = 0 at hs
      simp only [hz, hm, hs, mul_zero, add_zero, neg_zero, Pi.zero_apply]
    have hTime := hResidual.comp_tendsto (hLine.continuous.tendsto b)
    exact (hTime.iteratedDeriv_eq j).trans iteratedDeriv_const_zero

end QG.Scalar.Measurements.Stations
