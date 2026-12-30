import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowGeometry
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Positive spatial Jacobian of the signed aperture flow on the whole line. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
variable {d : Mesh} {R : ℝ}

open private slitVelocity slitVelocity_regular from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowGeometry

private def slitMeanDerivative (a : Aperture d R) (u v : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, deriv (slitVelocity a) (u + s * (v - u))

private theorem slitMeanDerivative_continuous (a : Aperture d R) (hR : 0 < R) :
    Continuous (fun p : ℝ × ℝ => slitMeanDerivative a p.1 p.2) := by
  have hder : Continuous (deriv (slitVelocity a)) :=
    (slitVelocity_regular a hR).2.continuous_deriv le_rfl
  have hf : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      deriv (slitVelocity a) (p.1.1 + p.2 * (p.1.2 - p.1.1))) := by fun_prop
  simpa only [slitMeanDerivative, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] using
    (continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun (p : ℝ × ℝ) s => deriv (slitVelocity a) (p.1 + s * (p.2 - p.1)))
      hf (isCompact_Icc (a := (0 : ℝ)) (b := 1)))

private theorem slitMeanDerivative_mul (a : Aperture d R) (hR : 0 < R) (u v : ℝ) :
    slitMeanDerivative a u v * (v - u) = slitVelocity a v - slitVelocity a u := by
  have h := (slitVelocity_regular a hR).2
  have hf (s : ℝ) : HasDerivAt (fun s => slitVelocity a (u + s * (v - u)))
      (deriv (slitVelocity a) (u + s * (v - u)) * (v - u)) s := by
    have hd : HasDerivAt (fun s => u + s * (v - u)) (v-u) s := by
      simpa only [id_eq, one_mul] using (((hasDerivAt_id s).mul_const (v-u)).const_add u)
    exact ((ContDiff.differentiable h one_ne_zero) _).hasDerivAt.comp s hd
  have hcont : Continuous (fun s => deriv (slitVelocity a) (u + s * (v - u)) * (v - u)) :=
    ((h.continuous_deriv le_rfl).comp (by fun_prop)).mul continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
    (hcont.intervalIntegrable 0 1)
  simpa only [intervalIntegral.integral_mul_const, slitMeanDerivative,
    one_mul, zero_mul, add_zero, add_sub_cancel] using hint

private theorem slitMeanDerivative_self (a : Aperture d R) (u : ℝ) :
    slitMeanDerivative a u u = deriv (slitVelocity a) u := by
  simp [slitMeanDerivative]

private theorem aperture_flow_sub_eq (a : Aperture d R) (hR : 0 < R) (b x y : ℝ) :
    a.G b y - a.G b x = (y - x) * Real.exp
      (∫ s in 0..b, slitMeanDerivative a (a.G s x) (a.G s y)) := by
  let V := fun s => slitMeanDerivative a (a.G s x) (a.G s y)
  let D := fun s => a.G s y - a.G s x
  let A := fun s => ∫ t in 0..s, V t
  have hG (z : ℝ) : Continuous (fun s => a.G s z) := by
    have h := aperture_flow_continuous_joint a hR
    exact h.comp (continuous_id.prodMk continuous_const)
  have hV : Continuous V :=
    (slitMeanDerivative_continuous a hR).comp ((hG x).prodMk (hG y))
  have hA (s : ℝ) : HasDerivAt A (V s) s :=
    intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable _ _)
      hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
  have hD (s : ℝ) : HasDerivAt D (V s * D s) s := by
    dsimp only [V, D]
    rw [slitMeanDerivative_mul a hR]
    exact ((a.flow y).2 s).sub ((a.flow x).2 s)
  have hconst (s : ℝ) : HasDerivAt (fun s => D s * Real.exp (-A s)) 0 s := by
    convert (hD s).mul (hA s).neg.exp using 1
    ring
  have hvalue : D b * Real.exp (-A b) = y - x := by
    have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hconst s)
      (intervalIntegrable_const (c := (0 : ℝ)) (a := 0) (b := b))
    simp only [intervalIntegral.integral_zero, intervalIntegral.integral_same,
      neg_zero, Real.exp_zero, mul_one, D, A, (a.flow x).1, (a.flow y).1] at hc
    exact sub_eq_zero.mp hc.symm
  change D b = (y - x) * Real.exp (A b)
  rw [← hvalue, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Differentiate the actual signed slit flow in its spatial coordinate.
The exact exponential Jacobian is positive, including at fixed points. -/
theorem aperture_flow_hasDerivAt_space (a : Aperture d R) (hR : 0 < R) (b x : ℝ) :
    HasDerivAt (a.G b) (Real.exp (∫ s in 0..b, deriv (slitVelocity a) (a.G s x))) x := by
  let f := fun (y s : ℝ) => slitMeanDerivative a (a.G s x) (a.G s y)
  have hG := aperture_flow_continuous_joint a hR
  have hf : Continuous f.uncurry := by
    have h₁ : Continuous (fun p : ℝ × ℝ => a.G p.2 x) :=
      hG.comp (continuous_snd.prodMk continuous_const)
    have h₂ : Continuous (fun p : ℝ × ℝ => a.G p.2 p.1) :=
      hG.comp (continuous_snd.prodMk continuous_fst)
    exact (slitMeanDerivative_continuous a hR).comp (h₁.prodMk h₂)
  have hg : Continuous (fun y => ∫ s in 0..b, f y s) := by
    rcases le_total 0 b with hb | hb
    · simp only [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc]
      exact continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_Icc
    · simp only [intervalIntegral.integral_of_ge hb, ← integral_Icc_eq_integral_Ioc]
      exact (continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_Icc).neg
  rw [hasDerivAt_iff_tendsto_slope]
  have he : slope (a.G b) x =ᶠ[𝓝[≠] x] fun y => Real.exp (∫ s in 0..b, f y s) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : (y - x) ≠ 0 := sub_ne_zero.mpr (show y ≠ x from hy)
    simp only [slope, vsub_eq_sub, smul_eq_mul, aperture_flow_sub_eq a hR b x y, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul, f]
  have ht := ((Real.continuous_exp.comp hg).continuousAt (x := x)).tendsto
  have ht' := (ht.mono_left nhdsWithin_le_nhds).congr' he.symm
  simpa only [Function.comp_apply, f, slitMeanDerivative_self] using ht'


/-- Signed optical transport on spatial wave representatives, with the
Jacobian half-density in the same convention as the slit generator. -/
def aperturePullback (a : Aperture d R) (b : ℝ) (f : Wave) : Wave :=
  fun z => (Real.sqrt (deriv (a.G b) z) : ℂ) * f (a.G b z)

theorem aperture_flow_jacobian_pos (a : Aperture d R) (hR : 0 < R) (b z : ℝ) :
    0 < deriv (a.G b) z := by
  rw [(aperture_flow_hasDerivAt_space a hR b z).deriv]
  exact Real.exp_pos _

/-- Squared Lebesgue L² mass on each measured set equals the original
wave mass on its exact characteristic image. -/
theorem aperturePullback_mass (a : Aperture d R) (hR : 0 < R) (b : ℝ)
    (f : Wave) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ z in S, ‖aperturePullback a b f z‖ ^ 2) =
      ∫ x in a.G b '' S, ‖f x‖ ^ 2 := by
  have hG (z : ℝ) : HasDerivAt (a.G b) (deriv (a.G b) z) z :=
    (aperture_flow_hasDerivAt_space a hR b z).differentiableAt.hasDerivAt
  rw [integral_image_eq_integral_deriv_smul_of_monotoneOn hS
    (fun z _ => (hG z).hasDerivWithinAt) ((aperture_flow_strictMono a hR b).monotone.monotoneOn S)]
  apply setIntegral_congr_fun hS
  intro z _
  dsimp only [aperturePullback]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (aperture_flow_jacobian_pos a hR b z).le, smul_eq_mul]

theorem aperturePullback_mass_univ (a : Aperture d R) (hR : 0 < R) (b : ℝ) (f : Wave) :
    (∫ z, ‖aperturePullback a b f z‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have h : Function.Surjective (a.G b) := fun x =>
    ⟨a.G (-b) x, by simpa only [neg_neg] using aperture_flow_inverse a hR (-b) x⟩
  simpa only [image_univ, h.range_eq, Measure.restrict_univ] using
    aperturePullback_mass a hR b f (S := univ) MeasurableSet.univ

end QG.Scalar.Records
