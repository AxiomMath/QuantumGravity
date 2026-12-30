import QG.Geometry.Constraints.FluxCalc

/-! Local divergence and limiting fluxes of the spinor currents. -/

noncomputable section

open Filter MeasureTheory Metric
open scoped Topology

namespace QG.Geometry

open ScalarModel

/-- A continuously differentiable current with a convergent surface flux. -/
structure FluxLimit (v : Vector3) (L : ℝ) : Prop where
  smooth : Current v
  limit : Tendsto (surfaceFlux v) atTop (𝓝 L)

private theorem normalComponent_integrable {v : Vector3} (hv : Current v) (r : ℝ) :
    Integrable (normalComponent v r) angular := by
  have hc : Continuous (normalComponent v r) := by
    unfold normalComponent
    refine continuous_finsetSum _ fun i _ => ?_
    exact (by fun_prop : Continuous (fun n : UnitSphere => n.val i)).mul
      ((hv i).continuous.comp (by fun_prop : Continuous (fun n : UnitSphere => r • n.val)))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem surfaceFlux_add {u v : Vector3} (hu : Current u) (hv : Current v) (r : ℝ) :
    surfaceFlux (u + v) r = surfaceFlux u r + surfaceFlux v r := by
  have h (n : UnitSphere) :
      normalComponent (u + v) r n = normalComponent u r n + normalComponent v r n := by
    simp only [normalComponent, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  simp only [surfaceFlux, h, integral_add (normalComponent_integrable hu r)
    (normalComponent_integrable hv r), mul_add]

theorem surfaceFlux_sub {u v : Vector3} (hu : Current u) (hv : Current v) (r : ℝ) :
    surfaceFlux (u - v) r = surfaceFlux u r - surfaceFlux v r := by
  have h (n : UnitSphere) :
      normalComponent (u - v) r n = normalComponent u r n - normalComponent v r n := by
    simp only [normalComponent, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [surfaceFlux, h, integral_sub (normalComponent_integrable hu r)
    (normalComponent_integrable hv r), mul_sub]

theorem surfaceFlux_scale (r : ℝ) (v : Vector3) (t : ℝ) :
    surfaceFlux (r • v) t = r * surfaceFlux v t := by
  have h (n : UnitSphere) : normalComponent (r • v) t n = r * normalComponent v t n := by
    simp only [normalComponent, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [surfaceFlux, h, integral_const_mul]
  ring

/-- The divergence theorem on a ball for a continuously differentiable current. -/
theorem divergence_ball_local {v : Vector3} (hv : Current v) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : Space3) r, divergence v x) = surfaceFlux v r := by
  let φ : ContDiffBump (0 : Space3) := ⟨r + 1, r + 2, by linarith, by linarith⟩
  let w : Vector3 := fun i x => φ x * v i x
  have hw : Current w := fun i => φ.contDiff.mul (hv i)
  have hcompact (i : Axis) : HasCompactSupport (w i) := φ.hasCompactSupport.mul_right
  have hint : Integrable (divergence w) :=
    integrable_finsetSum _ fun i _ => (partialD_continuous (hw i) i).integrable_of_hasCompactSupport
      ((hcompact i).fderiv_apply ℝ (axis i))
  have hinner : r ≤ φ.rIn := by change r ≤ r + 1; linarith
  have heq (x : Space3) (hx : x ∈ ball (0 : Space3) r) : divergence v x = divergence w x := by
    have hφ := φ.eventuallyEq_one_of_mem_ball (ball_subset_ball hinner hx)
    unfold divergence
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : w i =ᶠ[𝓝 x] v i := hφ.mono fun y hy => by
      change φ y * v i y = v i y
      rw [show φ y = 1 from hy, one_mul]
    exact congrArg (fun D : Space3 →L[ℝ] ℝ => D (axis i)) h.fderiv_eq.symm
  have hflux : surfaceFlux w r = surfaceFlux v r := by
    unfold surfaceFlux
    congr 1
    refine integral_congr_ae (.of_forall fun n => ?_)
    have hn : ‖n.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using n.property
    have hmem : r • n.val ∈ closedBall (0 : Space3) φ.rIn := by
      rw [mem_closedBall_iff_norm, sub_zero, norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one]
      exact hinner
    simp only [normalComponent, w, φ.one_of_mem_closedBall hmem, one_mul]
  rw [setIntegral_congr_fun measurableSet_ball heq, divergence_ball hw hint hr, hflux]

namespace FluxLimit

variable {u v : Vector3} {L M : ℝ}

theorem add (hu : FluxLimit u L) (hv : FluxLimit v M) : FluxLimit (u + v) (L + M) :=
  ⟨hu.smooth.add hv.smooth, (hu.limit.add hv.limit).congr fun r =>
    (surfaceFlux_add hu.smooth hv.smooth r).symm⟩

theorem sub (hu : FluxLimit u L) (hv : FluxLimit v M) : FluxLimit (u - v) (L - M) :=
  ⟨hu.smooth.sub hv.smooth, (hu.limit.sub hv.limit).congr fun r =>
    (surfaceFlux_sub hu.smooth hv.smooth r).symm⟩

theorem scale (hv : FluxLimit v L) (r : ℝ) : FluxLimit (r • v) (r * L) :=
  ⟨hv.smooth.scale r, (hv.limit.const_mul r).congr fun t => (surfaceFlux_scale r v t).symm⟩

theorem nonneg (hv : FluxLimit v L) (hd : 0 ≤ divergence v) : 0 ≤ L := by
  apply ge_of_tendsto hv.limit
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [← divergence_ball_local hv.smooth hr]
  exact integral_nonneg hd

end FluxLimit

def flatSpinCurrent (u : Spinor) (ψ : SpinField) (i : Axis) (x : Space3) : ℝ :=
  ∑ j, spinPair u (spinBivector i j) (spinD ψ j x)

private theorem flatSpinCurrent_term_smooth (u : Spinor) {ψ : SpinField}
    (hψ : SpinSmooth 2 ψ) (i j : Axis) :
    ContDiff ℝ 1 (fun x => spinPair u (spinBivector i j) (spinD ψ j x)) :=
  spinPair_smooth (fun _ => contDiff_const) (fun _ _ => contDiff_const) (spinD_smooth (n := 1) hψ j)

theorem flatSpinCurrent_smooth (u : Spinor) {ψ : SpinField} (hψ : SpinSmooth 2 ψ) :
    Current (flatSpinCurrent u ψ) :=
  fun i => ContDiff.sum fun j _ => flatSpinCurrent_term_smooth u hψ i j

theorem flatSpinCurrent_divergence (u : Spinor) {ψ : SpinField} (hψ : SpinSmooth 2 ψ) :
    divergence (flatSpinCurrent u ψ) = 0 := by
  funext x
  have hterm (i j : Axis) :
      partialD (fun y => spinPair u (spinBivector i j) (spinD ψ j y)) i x =
        spinPair u (spinBivector i j) (spinD (spinD ψ j) i x) := by
    have hconst : spinD (fun _ => u) i x = 0 := by funext r; simp [spinD, partialD]
    rw [partialD_spinPair (u := fun _ => u) (A := fun _ => spinBivector i j)
      (fun _ => contDiff_const) (fun _ _ => contDiff_const) (spinD_smooth (n := 1) hψ j),
      hconst, matD_const]
    simp [spinPair]
  have hD (i : Axis) :
      partialD (flatSpinCurrent u ψ i) i x =
        ∑ j, spinPair u (spinBivector i j) (spinD (spinD ψ j) i x) := by
    change partialD (fun y => ∑ j, spinPair u (spinBivector i j) (spinD ψ j y)) i x = _
    rw [partialD_sum _ (f := fun j y => spinPair u (spinBivector i j) (spinD ψ j y))
      (fun j _ => (flatSpinCurrent_term_smooth u hψ i j).differentiable one_ne_zero x)]
    exact Finset.sum_congr rfl fun j _ => hterm i j
  have hswap : (∑ i, ∑ j, spinPair u (spinBivector i j) (spinD (spinD ψ j) i x)) =
      -(∑ i, ∑ j, spinPair u (spinBivector i j) (spinD (spinD ψ j) i x)) := calc
    _ = ∑ j, ∑ i, spinPair u (spinBivector i j) (spinD (spinD ψ j) i x) := Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [spinBivector_swap i j, spinPair_neg, spinD_comm hψ j i]
  simp only [divergence, hD, Pi.zero_apply]
  linarith

theorem flatSpinCurrent_limit (u : Spinor) {ψ : SpinField} (hψ : SpinSmooth 2 ψ) :
    FluxLimit (flatSpinCurrent u ψ) 0 := by
  have hs := flatSpinCurrent_smooth u hψ
  have hd : Integrable (divergence (flatSpinCurrent u ψ)) := by
    simp [flatSpinCurrent_divergence u hψ]
  exact ⟨hs, by simpa only [flatSpinCurrent_divergence u hψ, Pi.zero_apply, integral_zero] using surface_limit hs hd⟩

end QG.Geometry
