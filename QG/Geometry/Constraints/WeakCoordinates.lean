import QG.Geometry.Constraints.CutoffApproximation
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Identification of weighted Sobolev coordinates by compactly supported tests. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace QG.Geometry

open ScalarModel

private theorem spatial_append (f : Function3) (a b : List Axis) :
    spatialDerivative f (a ++ b) = spatialDerivative (spatialDerivative f b) a := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change partialD (spatialDerivative f (a ++ b)) i = partialD (spatialDerivative _ a) i
    rw [ih]

private theorem spatial_compact {f : Function3} (hf : HasCompactSupport f) (a : List Axis) :
    HasCompactSupport (spatialDerivative f a) := by
  induction a with
  | nil => exact hf
  | cons i a ih => exact ih.fderiv_apply ℝ (axis i)

private theorem spatial_integral_ibp {f : Function3} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (a : List Axis) {φ : Function3} (hφ : ∀ m : ℕ, ContDiff ℝ m φ) (hφc : HasCompactSupport φ) :
    (∫ x, φ x * spatialDerivative f a x) =
      (-1 : ℝ) ^ a.length * ∫ x, spatialDerivative φ a.reverse x * f x := by
  induction a generalizing φ with
  | nil => simp [spatialDerivative]
  | cons i a ih =>
    let g := spatialDerivative f a
    have hg : ContDiff ℝ 1 g := spatial_smooth hf a 1
    have hφd (m : ℕ) : ContDiff ℝ m (partialD φ i) := partialD_smooth (hφ (m + 1)) i
    have hφdc : HasCompactSupport (partialD φ i) := hφc.fderiv_apply ℝ (axis i)
    have h₁ : Integrable (fun x => partialD φ i x * g x) :=
      ((hφd 0).continuous.mul hg.continuous).integrable_of_hasCompactSupport hφdc.mul_right
    have h₂ : Integrable (fun x => φ x * partialD g i x) :=
      ((hφ 0).continuous.mul ((partialD_smooth (m := 0) hg i).continuous)).integrable_of_hasCompactSupport hφc.mul_right
    have h₃ : Integrable (fun x => φ x * g x) :=
      ((hφ 0).continuous.mul hg.continuous).integrable_of_hasCompactSupport hφc.mul_right
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := axis i)
      h₁ h₂ h₃ (fun x _ => (hφ 1).differentiable (by simp) x)
      (fun x _ => hg.differentiable one_ne_zero x)
    rw [List.length_cons, List.reverse_cons, spatial_append]
    change (∫ x, φ x * partialD g i x) =
      (-1 : ℝ) ^ (a.length + 1) * ∫ x, spatialDerivative (partialD φ i) a.reverse x * f x
    calc
      _ = -(∫ x, partialD φ i x * g x) := hibp
      _ = _ := by rw [show g = spatialDerivative f a from rfl, ih hφd hφdc, pow_succ]; ring

private theorem bracket_power_smooth (k : ℕ) : ContDiff ℝ ∞ (fun x : Space3 => bracket x ^ k) := by
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space3 ((1 / 2 : ℝ) * k)).1
  convert h using 1
  funext x
  rw [← Real.rpow_natCast, bracket, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]

private theorem lp_integrals_tendsto {F : ℕ → Four} {v : Four}
    (hF : Tendsto F atTop (𝓝 v)) {φ : Function3} (hφ : MemLp φ (4 / 3) volume) :
    Tendsto (fun n => ∫ x, φ x * F n x) atTop (𝓝 (∫ x, φ x * v x)) := by
  have : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num⟩
  have : ENNReal.HolderConjugate (4 / 3) 4 := by
    have h : (4 / 3 : ℝ).HolderConjugate 4 := by rw [Real.holderConjugate_iff]; norm_num
    simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)] using h.ennrealOfReal
  let P : Four →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume (4 / 3) 4 (hφ.toLp φ)
  have hP (z : Four) : P z = ∫ x, φ x * z x := by
    dsimp only [P]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp] with x hx
    change hφ.toLp φ x * z x = φ x * z x
    rw [hx]
  simpa only [Function.comp_def, hP] using P.continuous.continuousAt.tendsto.comp hF

private theorem uniform_integrals_tendsto {g : ℕ → Test} {f φ : Function3}
    (hfg : TendstoUniformly (fun n => ⇑(g n)) f atTop)
    (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, φ x * g n x) atTop (𝓝 (∫ x, φ x * f x)) := by
  let bound (x : Space3) := ‖φ x‖ * (‖f x‖ + 1)
  have hint : Integrable bound :=
    (hφ.norm.mul (hf.norm.add continuous_const)).integrable_of_hasCompactSupport hφc.norm.mul_right
  refine tendsto_integral_filter_of_dominated_convergence bound
    (.of_forall fun n => (hφ.mul (g n).continuous).aestronglyMeasurable) ?_ hint ?_
  · filter_upwards [(Metric.tendstoUniformly_iff.mp hfg) 1 zero_lt_one] with n hn
    refine .of_forall fun x => ?_
    have hdist : ‖g n x - f x‖ < 1 := by
      simpa only [dist_comm (f x) (g n x), dist_eq_norm] using hn x
    have hg : ‖g n x‖ ≤ ‖f x‖ + 1 := calc
      ‖g n x‖ = ‖(g n x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖g n x - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ ‖f x‖ + 1 := by linarith
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)
  · exact .of_forall fun x => tendsto_const_nhds.mul (hfg.tendsto_at x)

/-- Each weighted completion coordinate of a smooth uniform limit is the
corresponding weighted derivative, almost everywhere. -/
theorem weak_coordinates {s d : ℕ} {u : Sob s d} {f : Function3} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    {g : ℕ → Test} (hg : Tendsto (fun n => includeTest s d (g n)) atTop (𝓝 u))
    (hfg : TendstoUniformly (fun n => ⇑(g n)) f atTop) (a : Orders s) :
    ⇑(u.val a) =ᵐ[volume] fun x => bracket x ^ (d + a.1.val) * spatialDerivative f (List.ofFn a.2) x := by
  let l := List.ofFn a.2
  let k := d + a.1.val
  let F (n : ℕ) : Four := weightedL4 k (testDerivatives l (g n))
  have hF : Tendsto F atTop (𝓝 (u.val a)) :=
    (((continuous_apply a).comp continuous_subtype_val).continuousAt.tendsto).comp hg
  have htarget : Continuous (fun x => bracket x ^ k * spatialDerivative f l x) :=
    (continuous_bracket.pow _).mul (spatial_smooth hf l 0).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (u.val a)).locallyIntegrable (by norm_num)) htarget.locallyIntegrable
  intro φ hφ hφc
  change (∫ x, φ x * u.val a x) = ∫ x, φ x * (bracket x ^ k * spatialDerivative f l x)
  let ψ : Function3 := fun x => φ x * bracket x ^ k
  have hψ : ∀ m : ℕ, ContDiff ℝ m ψ := contDiff_infty.mp (hφ.mul (bracket_power_smooth k))
  have hψc : HasCompactSupport ψ := hφc.mul_right
  let η := spatialDerivative ψ l.reverse
  have hη : Continuous η := (spatial_smooth hψ l.reverse 0).continuous
  have hηc : HasCompactSupport η := spatial_compact hψc _
  have hlim₁ := lp_integrals_tendsto hF (hφ.continuous.memLp_of_hasCompactSupport hφc)
  have hlim₂ := tendsto_const_nhds (x := (-1 : ℝ) ^ l.length) |>.mul
    (uniform_integrals_tendsto hfg (hf 0).continuous hη hηc)
  have hpair (n : ℕ) :
      (∫ x, φ x * F n x) = (-1 : ℝ) ^ l.length * ∫ x, η x * g n x := by
    calc
      _ = ∫ x, ψ x * spatialDerivative (g n) l x := by
        refine integral_congr_ae ?_
        filter_upwards [weightedL4_ae k (testDerivatives l (g n))] with x hx
        rw [show F n x = _ from hx]
        simp only [testDerivatives_apply, ψ, mul_assoc]
      _ = _ := spatial_integral_ibp (fun m => (g n).smooth m) l hψ hψc
  have hpairf :
      (∫ x, φ x * (bracket x ^ k * spatialDerivative f l x)) =
        (-1 : ℝ) ^ l.length * ∫ x, η x * f x := by
    simpa only [ψ, η, mul_assoc] using spatial_integral_ibp hf l hψ hψc
  rw [← hpairf] at hlim₂
  exact tendsto_nhds_unique hlim₁ (hlim₂.congr' (.of_forall fun n => (hpair n).symm))

end QG.Geometry
