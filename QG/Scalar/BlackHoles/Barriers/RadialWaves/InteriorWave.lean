import QG.Scalar.BlackHoles.Barriers.RadialWaves.InteriorWaveSeries
import Mathlib.MeasureTheory.Integral.Prod

/-! Smoothness, the mixed equation and the characteristic data for the
interior Volterra wave. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel.BH
open scoped ContDiff Topology Interval

namespace QG.Scalar.Barriers

private def interiorWaveSeed (a : ℝ) (f j : ℝ → ℂ) (p : Plane) : ℂ :=
  f p.2 + interiorWaveTemporal a (j ∘ Prod.fst) p

/-- The interior mode in time and outgoing-label coordinates. The initial
value is `f` and the time derivative on the moving cut is `j`. -/
def interiorWave (a : ℝ) (g : ℝ → ℝ) (V : Radial) (f j : ℝ → ℂ) : Plane → ℂ :=
  interiorWaveSeries a g V (interiorWaveSeed a f j)

theorem interiorWave_one_zero (a : ℝ) (g : ℝ → ℝ) (V : Radial) :
    interiorWave a g V (fun _ => 1) (fun _ => 0) =
      interiorWaveSeries a g V (fun _ => 1) := by
  unfold interiorWave
  congr 1
  funext p
  simp [interiorWaveSeed,interiorWaveTemporal]

private theorem interiorWaveSeed_continuous {a : ℝ} {f j : ℝ → ℂ}
    (hf : Continuous f) (hj : Continuous j) : Continuous (interiorWaveSeed a f j) :=
  (hf.comp continuous_snd).add
    (interiorWaveTemporal_contDiff 0 a (contDiff_zero.mpr (hj.comp continuous_fst))).continuous

private theorem interiorWave_equation {a : ℝ} {g : ℝ → ℝ} {V : Radial} {f j : ℝ → ℂ}
    (hg : Continuous g) (hV : Continuous V) (hf : Continuous f) (hj : Continuous j)
    (s y : ℝ) :
    interiorWave a g V f j (s,y) =
      f y + (∫ t in a..s, j t) +
        interiorWaveTemporal a (interiorWaveRadial g (fun p => V p • interiorWave a g V f j p)) (s,y) :=
  interiorWaveSeries_equation hg hV (interiorWaveSeed_continuous hf hj) (s,y)

theorem interiorWave_continuous {a : ℝ} {g : ℝ → ℝ} {V : Radial} {f j : ℝ → ℂ}
    (hg : Continuous g) (hV : Continuous V) (hf : Continuous f) (hj : Continuous j) :
    Continuous (interiorWave a g V f j) :=
  interiorWaveSeries_continuous hg hV (interiorWaveSeed_continuous hf hj)

/-- The initial characteristic data on the starting time line. -/
theorem interiorWave_initial {a : ℝ} {g : ℝ → ℝ} {V : Radial} {f j : ℝ → ℂ}
    (hg : Continuous g) (hV : Continuous V) (hf : Continuous f) (hj : Continuous j) (y : ℝ) :
    interiorWave a g V f j (a,y) = f y := by
  rw [interiorWave_equation hg hV hf hj]
  simp [interiorWaveTemporal]

private theorem interiorWave_primitive {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (fun x => ∫ t in a..x, f t) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a b)
    (hf.stronglyMeasurableAtFilter volume (𝓝 b)) hf.continuousAt

private theorem interiorWave_temporal_slice {a : ℝ} {g : ℝ → ℝ} {V : Radial} {f j : ℝ → ℂ}
    (hg : Continuous g) (hV : Continuous V) (hf : Continuous f) (hj : Continuous j)
    (s y : ℝ) :
    HasDerivAt (fun t => interiorWave a g V f j (t,y))
      (j s + interiorWaveRadial g (fun p => V p • interiorWave a g V f j p) (s,y)) s := by
  let H := fun p => V p • interiorWave a g V f j p
  have hH : Continuous H := hV.smul (interiorWave_continuous hg hV hf hj)
  have hR := (interiorWaveRadial_contDiff 0 (contDiff_zero.mpr hg)
    (contDiff_zero.mpr hH)).continuous
  have hRy : Continuous (fun t => interiorWaveRadial g H (t,y)) :=
    hR.comp (continuous_id.prodMk continuous_const)
  have h := ((interiorWave_primitive hj a s).const_add (f y)).add
    (interiorWave_primitive hRy a s)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => interiorWave_equation hg hV hf hj t y)

private theorem interiorWave_doubleIntegral_sub {a s y : ℝ} {g : ℝ → ℝ} {H : Plane → ℂ}
    (hg : Continuous g) (hH : Continuous H) :
    interiorWaveTemporal a (interiorWaveRadial g H) (s,y) -
      interiorWaveTemporal a (interiorWaveRadial g H) (s,0) =
      ∫ v in (0:ℝ)..y, interiorWaveTemporal a H (s,v) := by
  have hR := (interiorWaveRadial_contDiff 0 (contDiff_zero.mpr hg)
    (contDiff_zero.mpr hH)).continuous
  have hc (x : ℝ) : Continuous (fun t => interiorWaveRadial g H (t,x)) :=
    hR.comp (continuous_id.prodMk continuous_const)
  have hswap : (∫ t in a..s, ∫ v in (0:ℝ)..y, H (t,v)) =
      ∫ v in (0:ℝ)..y, ∫ t in a..s, H (t,v) := by
    apply intervalIntegral_intervalIntegral_swap (F := fun t v => H (t,v))
    exact (hH.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  simp only [interiorWaveTemporal]
  rw [← intervalIntegral.integral_sub ((hc y).intervalIntegrable a s)
    ((hc 0).intervalIntegrable a s), ← hswap]
  apply intervalIntegral.integral_congr
  intro t _
  have hh : Continuous (fun v => H (t,v)) := hH.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_interval_sub_left (hh.intervalIntegrable (g t) y)
    (hh.intervalIntegrable (g t) 0)

private theorem interiorWave_radial_slice {a : ℝ} {g : ℝ → ℝ} {V : Radial} {f j : ℝ → ℂ}
    (hg : Continuous g) (hV : Continuous V) (hf : Differentiable ℝ f) (hj : Continuous j)
    (s y : ℝ) :
    HasDerivAt (fun v => interiorWave a g V f j (s,v))
      (deriv f y + interiorWaveTemporal a (fun p => V p • interiorWave a g V f j p) (s,y)) y := by
  let W := interiorWave a g V f j
  let H := fun p => V p • W p
  have hH : Continuous H := hV.smul (interiorWave_continuous hg hV hf.continuous hj)
  have hT := (interiorWaveTemporal_contDiff 0 a (contDiff_zero.mpr hH)).continuous
  have hTs : Continuous (fun v => interiorWaveTemporal a H (s,v)) :=
    hT.comp (continuous_const.prodMk continuous_id)
  have h := (((hf y).hasDerivAt).add_const (W (s,0)-f 0)).add
    (interiorWave_primitive hTs 0 y)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  have he := interiorWave_doubleIntegral_sub (a := a) (s := s) (y := v) hg hH
  change W (s,v) = f v + (W (s,0)-f 0) + ∫ u in (0:ℝ)..v, interiorWaveTemporal a H (s,u)
  simp only [W] at he ⊢
  rw [interiorWave_equation hg hV hf.continuous hj s v,
    interiorWave_equation hg hV hf.continuous hj s 0]
  linear_combination he

/-- Smooth inputs bootstrap the continuous ordered sum to joint smoothness.
The two derivative formulas only involve integration of the preceding
regularity order. -/
theorem interiorWave_smooth {a : ℝ} {g : ℝ → ℝ} {V : Radial} {f j : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (hj : ContDiff ℝ ∞ j) : ContDiff ℝ ∞ (interiorWave a g V f j) := by
  let W := interiorWave a g V f j
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero =>
      exact contDiff_zero.mpr (interiorWave_continuous hg.continuous hV.continuous
        hf.continuous hj.continuous)
  | succ n ih =>
      let H := fun p => V p • W p
      have hH : ContDiff ℝ n H := (hV.of_le (by simp)).smul ih
      let Wt := fun p : Plane => j p.1 + interiorWaveRadial g H p
      let Wy := fun p : Plane => deriv f p.2 + interiorWaveTemporal a H p
      have ht : ContDiff ℝ n Wt :=
        ((hj.of_le (by simp)).comp contDiff_fst).add
          (interiorWaveRadial_contDiff n (hg.of_le (by simp)) hH)
      have hy : ContDiff ℝ n Wy := ((hf.of_le (show (n:ℕ∞ω)+1 ≤ ∞ by simp)).deriv'.comp contDiff_snd).add (interiorWaveTemporal_contDiff n a hH)
      rw [← contDiffOn_univ]
      apply QG.Scalar.Geometry.Dirichlet.contDiffOn_prod_of_directions isOpen_univ
      · intro w
        have hsmooth : ContDiff ℝ n (fun p => w • Wt p) := ContDiff.const_smul w ht
        refine ⟨fun p => w • Wt p, hsmooth.contDiffOn, fun p _ => ?_⟩
        rcases p with ⟨s,y⟩
        have h := interiorWave_temporal_slice (a := a) hg.continuous hV.continuous
          hf.continuous hj.continuous s y
        have hline := ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add s
        simpa only [Wt, H, W, Function.comp_def, smul_eq_mul, one_mul, zero_mul, add_zero] using
          h.scomp_of_eq (0:ℝ) hline (by simp)
      · exact ⟨Wy,hy.contDiffOn,fun p _ => interiorWave_radial_slice (a := a)
          hg.continuous hV.continuous (hf.differentiable (by simp)) hj.continuous p.1 p.2⟩

/-- The time derivative has the specified cut value and differentiates
in the outgoing label to the interaction coefficient times the mode. -/
theorem interiorWave_mixed {a : ℝ} {g : ℝ → ℝ} {V : Radial} {f j : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (hj : ContDiff ℝ ∞ j) (s y : ℝ) :
    fderiv ℝ (interiorWave a g V f j) (s,g s) (1,0) = j s ∧
    HasDerivAt (fun v => fderiv ℝ (interiorWave a g V f j) (s,v) (1,0))
      (V (s,y) • interiorWave a g V f j (s,y)) y := by
  let W := interiorWave a g V f j
  let H := fun p => V p • W p
  have hs := interiorWave_smooth hg hV hf hj (a := a)
  have ht (v : ℝ) : fderiv ℝ W (s,v) (1,0) = j s + interiorWaveRadial g H (s,v) := by
    have hd := (hs.differentiable (by simp) (s,v)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s v))
    exact hd.unique (interiorWave_temporal_slice (a := a) hg.continuous hV.continuous
      hf.continuous hj.continuous s v)
  refine ⟨by rw [ht]; simp [interiorWaveRadial], ?_⟩
  have hH : Continuous (fun v => H (s,v)) :=
    (hV.continuous.smul hs.continuous).comp (continuous_const.prodMk continuous_id)
  exact ((interiorWave_primitive hH (g s) y).const_add (j s)).congr_of_eventuallyEq
    (Eventually.of_forall ht)

end QG.Scalar.Barriers
