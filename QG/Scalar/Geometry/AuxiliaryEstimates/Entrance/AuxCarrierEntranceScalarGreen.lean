import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFluxTail
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSourceTail
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxNewtonTail
import QG.Geometry.Constraints.NewtonPotential

/-! The scalar Newton identity with a value load and a divergence load.
It uses the integrable divergence of the total flux. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry QG.Canonical
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

private def radialFluxDensity (F : Vector3) (x : Space3) : ℝ :=
  (∑ i : Axis, x i * F i x) / ‖x‖ ^ 3

private theorem radialFluxDensity_sphere (F : Vector3) {r : ℝ} (hr : 0 < r) (n : UnitSphere) :
    radialFluxDensity F (r • n.val) = normalComponent F r n / r ^ 2 := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  rw [radialFluxDensity, norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, normalComponent]
  field_simp [hr.ne']

private theorem continuous_angularFlux {F : Vector3} (hF : ∀ i, Continuous (F i)) :
    Continuous (fun r => ∫ n, normalComponent F r n ∂angular) := by
  have h : Continuous (Function.uncurry (normalComponent F)) := by
    unfold Function.uncurry normalComponent
    refine continuous_finsetSum _ fun i _ => ?_
    exact (by fun_prop : Continuous (fun z : ℝ × UnitSphere => z.2.val i)).mul
      ((hF i).comp (continuous_fst.smul continuous_snd.subtype_val))
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous (μ := angular)
    h isCompact_univ

private theorem angularFlux_integrable {F : Vector3} (hF : ∀ i, Continuous (F i)) (r : ℝ) :
    Integrable (normalComponent F r) angular := by
  have hc : Continuous (normalComponent F r) := by
    unfold normalComponent
    refine continuous_finsetSum _ fun i _ => ?_
    have hn : Continuous (fun n : UnitSphere => n.val i) := by fun_prop
    have hs : Continuous (fun n : UnitSphere => r • n.val) := continuous_subtype_val.const_smul r
    exact hn.mul ((hF i).comp hs)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem angularFlux_integral_ball {F : Vector3} (hW : Integrable (radialFluxDensity F))
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ y in ball (0 : Space3) R, radialFluxDensity F y) =
      ∫ r in (0 : ℝ)..R, ∫ n, normalComponent F r n ∂angular := by
  rw [← integral_indicator measurableSet_ball, polar_integral (hW.indicator measurableSet_ball),
    intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo, ← Iio_inter_Ioi,
    ← Measure.restrict_restrict measurableSet_Iio, ← integral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  have hnorm (n : UnitSphere) : ‖r • n.val‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hp.le, mem_sphere_zero_iff_norm.mp n.property, mul_one]
  by_cases hb : r < R
  · rw [indicator_of_mem (show r ∈ Iio R from hb)]
    have h (n : UnitSphere) :
        (ball (0 : Space3) R).indicator (radialFluxDensity F) (r • n.val) =
          normalComponent F r n / r ^ 2 := by
      rw [indicator_of_mem (mem_ball_zero_iff.mpr ((hnorm n).trans_lt hb)),
        radialFluxDensity_sphere F hp]
    simp_rw [h, integral_div]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')
  · rw [indicator_of_notMem (show r ∉ Iio R from hb)]
    have h (n : UnitSphere) :
        (ball (0 : Space3) R).indicator (radialFluxDensity F) (r • n.val) = 0 := by
      rw [indicator_of_notMem (fun hm => hb ((hnorm n).symm.trans_lt (mem_ball_zero_iff.mp hm)))]
    simp_rw [h, integral_zero, mul_zero]

private theorem newton_with_flux_origin {u f : Function3} {F : Vector3}
    (hu : ContDiff ℝ 2 u) (hu₀ : Tendsto u (Bornology.cobounded Space3) (𝓝 0))
    (hF : ∀ i, ContDiff ℝ 1 (F i)) (hf : Continuous f) (hfi : Integrable f)
    (hW : Integrable (radialFluxDensity F))
    (hEq : ∀ y, divergence (fun i p => partialD u i p + F i p) y = f y) :
    u 0 = -(∫ y, f y / (4 * Real.pi * ‖y‖)) +
      (∫ y, radialFluxDensity F y) / (4 * Real.pi) := by
  let P (i : Axis) : Function3 := fun x => partialD u i x + F i x
  have hP (i : Axis) : ContDiff ℝ 1 (P i) := (partialD_smooth (m := 1) hu i).add (hF i)
  have hdiv : divergence P = f := funext hEq
  obtain ⟨_,hi,hRadial⟩ := newton_radial hf hfi
  have hV : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, (∫ y in ball 0 r, f y) / r ^ 2)
      atTop (𝓝 (∫ y, f y / ‖y‖)) := by
    rw [hRadial]
    exact intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id
  have hFlux : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, ∫ n, normalComponent F r n ∂angular)
      atTop (𝓝 (∫ y, radialFluxDensity F y)) := by
    apply (ball_integral_limit hW).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact angularFlux_integral_ball hW hR
  have hGrad := newton_surface (hu.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)) hu₀
  have he : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, (∫ y in ball 0 r, f y) / r ^ 2)
      atTop (𝓝 (-(4 * Real.pi) * u 0 + ∫ y, radialFluxDensity F y)) := by
    apply (hGrad.add hFlux).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [← intervalIntegral.integral_add
      ((continuous_angularFlux (fun i => (partialD_smooth (m := 1) hu i).continuous)).intervalIntegrable _ _)
      ((continuous_angularFlux (fun i => (hF i).continuous)).intervalIntegrable _ _),
      intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hp : 0 < r := hr.1
    have hBall : (∫ y in ball 0 r, f y) = surfaceFlux P r := by
      rw [← hdiv]
      exact divergence_ball hP (hdiv.symm ▸ hfi) hp
    have hNormal (n : UnitSphere) : normalComponent P r n =
        normalComponent (partialD u) r n + normalComponent F r n := by
      simp only [normalComponent, P, mul_add, Finset.sum_add_distrib]
    dsimp only
    rw [hBall, surfaceFlux]
    simp_rw [hNormal]
    rw [integral_add (angularFlux_integrable (fun i => (partialD_smooth (m := 1) hu i).continuous) r)
      (angularFlux_integrable (fun i => (hF i).continuous) r)]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')).symm
  have h := tendsto_nhds_unique hV he
  have hi' : (∫ y, f y / (4 * Real.pi * ‖y‖)) = (∫ y, f y / ‖y‖) / (4 * Real.pi) := by
    rw [← integral_div]
    congr 1
    funext y
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hi', h]
  field_simp [Real.pi_ne_zero]
  ring

/-- The first derivative of the scalar Newton kernel before normalization. -/
def scalarFluxKernel (i : Axis) (x : Space3) : ℝ := -x i / ‖x‖ ^ 3

theorem scalarFluxKernel_measurable (i : Axis) : Measurable (scalarFluxKernel i) := by
  unfold scalarFluxKernel
  fun_prop

theorem norm_scalarFluxKernel_le (i : Axis) (x : Space3) :
    ‖scalarFluxKernel i x‖ ≤ (‖x‖ ^ 2)⁻¹ := by
  by_cases hx : x = 0
  · subst x
    simp [scalarFluxKernel, PiLp.zero_apply]
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [scalarFluxKernel, norm_div, norm_neg, Real.norm_of_nonneg (pow_nonneg hp.le _)]
  calc
    _ ≤ ‖x‖ / ‖x‖ ^ 3 := div_le_div_of_nonneg_right (PiLp.norm_apply_le _ _) (by positivity)
    _ = _ := by field_simp [hp.ne']

/-- Exact signed scalar Newton representation when the divergence of
the total gradient and nonlinear flux is an integrable value source.
The flux need only have an a.e. inverse-square bound in Lebesgue measure.
No integrability of its divergence is required. -/
theorem scalar_newton_with_flux {u f : Function3} {F : Vector3}
    (hu : ContDiff ℝ 2 u) (hu₀ : Tendsto u (Bornology.cobounded Space3) (𝓝 0))
    (hF : ∀ i, ContDiff ℝ 1 (F i)) (hf : Continuous f) (hfi : Integrable f)
    (hFlux : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂volume, ‖F i y‖ ≤ C * (‖y‖ ^ 2)⁻¹)
    (hEq : ∀ y, divergence (fun i p => partialD u i p + F i p) y = f y)
    (x : Space3) (hx : 0 < ‖x‖) :
    u x = -(∫ y, f y / (4 * Real.pi * ‖x-y‖)) +
      (∑ i : Axis, ∫ y, scalarFluxKernel i (x-y) * F i y) / (4 * Real.pi) := by
  let v : Function3 := fun y => u (y + x)
  let g : Function3 := fun y => f (y + x)
  let G (i : Axis) : Function3 := fun y => F i (y + x)
  have hc : ContDiff ℝ 2 v := hu.comp (contDiff_id.add contDiff_const)
  have hc₀ : Tendsto v (Bornology.cobounded Space3) (𝓝 0) :=
    hu₀.comp (tendsto_add_const_cobounded x)
  have hcG (i : Axis) : ContDiff ℝ 1 (G i) := (hF i).comp (contDiff_id.add contDiff_const)
  have hcg : Continuous g := hf.comp (continuous_id.add continuous_const)
  have hig : Integrable g := hfi.comp_add_right x
  have hd (p : Function3) (i : Axis) :
      partialD (fun y => p (y + x)) i = fun y => partialD p i (y + x) := by
    funext y
    unfold partialD
    rw [fderiv_comp_add_right]
  have hTranslate (i : Axis) : (fun y => partialD v i y + G i y) =
      fun y => partialD u i (y + x) + F i (y + x) := by
    change (fun y => partialD (fun z => u (z + x)) i y + F i (y + x)) = _
    rw [hd]
  have hEq' (y : Space3) : divergence (fun i p => partialD v i p + G i p) y = g y := by
    simp only [divergence, hTranslate, g]
    calc
      _ = divergence (fun i p => partialD u i p + F i p) (y + x) :=
        Finset.sum_congr rfl fun i _ =>
          congrFun (hd (fun p => partialD u i p + F i p) i) y
      _ = _ := hEq (y + x)
  let w (i : Axis) : Function3 := fun y => scalarFluxKernel i (x-y) * F i y
  have hw (i : Axis) : Integrable (w i) := by
    obtain ⟨C,hC,hCEnv⟩ := hFlux i
    refine (derivative_newton_tail zero_le_one hC (scalarFluxKernel_measurable i)
      (hF i).continuous.measurable (fun y => ?_) hCEnv x hx).1
    simpa only [one_mul] using norm_scalarFluxKernel_le i y
  have hW : radialFluxDensity G = fun y => ∑ i : Axis, w i (y+x) := by
    funext y
    have hsub : x-(y+x) = -y := by abel
    simp only [radialFluxDensity, w, hsub, scalarFluxKernel, norm_neg, PiLp.neg_apply,
      neg_neg, G, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hWi : Integrable (radialFluxDensity G) := by
    rw [hW]
    exact integrable_finsetSum _ (fun i _ => (hw i).comp_add_right x)
  have huRep := newton_with_flux_origin hc hc₀ hcG hcg hig hWi hEq'
  have hvInt : (∫ y, g y / (4 * Real.pi * ‖y‖)) =
      ∫ y, f y / (4 * Real.pi * ‖x-y‖) := by
    rw [← integral_add_right_eq_self (fun y => f y / (4 * Real.pi * ‖x-y‖)) x]
    simp only [g, show ∀ y : Space3, x-(y+x) = -y from fun y => by abel, norm_neg]
  have hWInt : (∫ y, radialFluxDensity G y) = ∑ i : Axis, ∫ y, w i y := by
    rw [hW, integral_finsetSum _ (fun i _ => (hw i).comp_add_right x)]
    exact Finset.sum_congr rfl (fun i _ => integral_add_right_eq_self (w i) x)
  rw [hvInt, hWInt] at huRep
  simpa only [v, zero_add, w] using huRep

open private CylinderInitialSlice.newton_flux_regular from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCriticalEquation

/-- The two scalar combinations whose Cartesian gradients are the
corresponding scalar components of the flat physical flux. -/
def scalarVacuumPotential (c : Constants) (a : Aux) : Bool → Function3
  | false => fun x => -c.gamma⁻¹ * a.1.1 x + (-2 / c.gamma) * a.2.1 x
  | true => fun x => (-2 / c.gamma) * a.1.1 x

private theorem partialD_scalarVacuumPotential {c : Constants} {a : Aux}
    (h₀ : ContDiff ℝ 1 a.1.1) (h₁ : ContDiff ℝ 1 a.2.1) (j : Bool) (i : Axis) (x : Space3) :
    partialD (scalarVacuumPotential c a j) i x = physicalVacuumFlux c a x i (j,none) := by
  cases j
  · have hd₀ : DifferentiableAt ℝ (fun y => -c.gamma⁻¹ * a.1.1 y) x :=
      (h₀.differentiable one_ne_zero x).const_mul _
    have hd₁ : DifferentiableAt ℝ (fun y => (-2 / c.gamma) * a.2.1 y) x :=
      (h₁.differentiable one_ne_zero x).const_mul _
    have he : partialD (scalarVacuumPotential c a false) i x =
        partialD (fun y => -c.gamma⁻¹ * a.1.1 y) i x +
          partialD (fun y => (-2 / c.gamma) * a.2.1 y) i x := by
      rw [scalarVacuumPotential, partialD, fderiv_fun_add hd₀ hd₁, add_apply]
      rfl
    rw [he, partialD_scale, partialD_scale]
    rfl
  · rw [scalarVacuumPotential, partialD_scale]
    rfl

/-- Both scalar components of the actual periodic entrance satisfy
the signed value-source and flux-source Newton representation. -/
theorem CarrierEntranceSlice.scalar_green_representation
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume)
    (j : Bool) (x : Space3) (hx : 0 < ‖x‖) :
    let H := baseDensityValues c (E.amplitude t) (a t)
    let D := baseDensityRates c (E.amplitude t) (a t)
    scalarVacuumPotential c (a t) j x =
      -(∫ y, valueSource c (H y) (D y) (D y) (j,none) / (4 * Real.pi * ‖x-y‖)) +
      (∑ i : Axis, ∫ y, scalarFluxKernel i (x-y) * fluxSource c (H y) (D y) ((j,none),i)) /
        (4 * Real.pi) := by
  let H := baseDensityValues c (E.amplitude t) (a t)
  let D := baseDensityRates c (E.amplitude t) (a t)
  let f : Function3 := fun y => valueSource c (H y) (D y) (D y) (j,none)
  let F (i : Axis) : Function3 := fun y => fluxSource c (H y) (D y) ((j,none),i)
  let v := scalarVacuumPotential c (a t) j
  have hv₀ := (E.slice t).regular (auxiliarySlot (a t) (false,none)) (auxiliarySlot_mem _ _)
  have hv₁ := (E.slice t).regular (auxiliarySlot (a t) (true,none)) (auxiliarySlot_mem _ _)
  have hs₀ : ContDiff ℝ 2 (a t).1.1 := hv₀.1.of_le (by decide)
  have hs₁ : ContDiff ℝ 2 (a t).2.1 := hv₁.1.of_le (by decide)
  have he₀ : Tendsto (a t).1.1 (Bornology.cobounded Space3) (𝓝 0) := hv₀.2.1
  have he₁ : Tendsto (a t).2.1 (Bornology.cobounded Space3) (𝓝 0) := hv₁.2.1
  have hv : ContDiff ℝ 2 v := by
    cases j
    · exact (contDiff_const.mul hs₀).add (contDiff_const.mul hs₁)
    · exact contDiff_const.mul hs₀
  have hEnd : Tendsto v (Bornology.cobounded Space3) (𝓝 0) := by
    cases j
    · have h₀ := (tendsto_const_nhds (x := -c.gamma⁻¹)).mul he₀
      have h₁ := (tendsto_const_nhds (x := -2 / c.gamma)).mul he₁
      simpa only [v, scalarVacuumPotential, mul_zero, zero_add] using h₀.add h₁
    · have h := (tendsto_const_nhds (x := -2 / c.gamma)).mul he₀
      simpa only [v, scalarVacuumPotential, mul_zero] using h
  obtain ⟨R,A,hR,hA,hFirst⟩ := E.first_spatial_decay hu t ha
  obtain ⟨T,C,hT,hC,hSup⟩ := E.newtonSources_of_decay hu t hR hA hFirst hL2
  have hf : Continuous f := (CylinderInitialSlice.newton_flux_regular (E.slice t) (j,none)).1
  have hF (i : Axis) : ContDiff ℝ 1 (F i) := E.newtonFlux_contDiff t (j,none) i
  have hEq (y : Space3) : divergence (fun i p => partialD v i p + F i p) y = f y := by
    have hve (i : Axis) : partialD v i = fun y => physicalVacuumFlux c (a t) y i (j,none) :=
      funext (partialD_scalarVacuumPotential (hs₀.of_le (by decide)) (hs₁.of_le (by decide)) j i)
    simpa only [hve] using E.newtonEquation hu t (j,none) y
  exact scalar_newton_with_flux hv hEnd hF hf (hSup (j,none)).1
    (fun i => ((hSup (j,none)).2.2 i).2) hEq x hx

open private radialConstant from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFluxTail

/-- Sharp inverse-distance decay for both scalar auxiliary values of the
original entrance, for a fixed carrier, frequency and phase. -/
theorem CarrierEntranceSlice.sharp_scalar_value_decay
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    (hL2 : ∀ i : RateIndex, MemLp
      (fun x => (baseDensityRates c (E.amplitude t) (a t) x).entry i) 2 volume) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ ∀ (x : Space3), T ≤ ‖x‖ → ∀ j : Bool,
      ‖auxiliarySlot (a t) (j,none) x‖ ≤ C / ‖x‖ := by
  let H := baseDensityValues c (E.amplitude t) (a t)
  let D := baseDensityRates c (E.amplitude t) (a t)
  let f (j : Bool) : Function3 := fun x => valueSource c (H x) (D x) (D x) (j,none)
  let F (j : Bool) (i : Axis) : Function3 := fun x => fluxSource c (H x) (D x) ((j,none),i)
  obtain ⟨R,A,hR,hA,hFirst⟩ := E.first_spatial_decay hu t ha
  obtain ⟨T,C,hT,hC,hSup⟩ := E.newtonSources_of_decay hu t hR hA hFirst hL2
  have hf (j : Bool) : Integrable (f j) := (hSup (j,none)).1
  have hF (j : Bool) (i : Axis) : Measurable (F j i) := ((hSup (j,none)).2.2 i).1
  choose M hM hEnv using fun (j : Bool) (i : Axis) => ((hSup (j,none)).2.2 i).2
  let N := 4 * Real.pi
  have hN : 0 < N := by dsimp [N]; positivity
  let V (j : Bool) := N⁻¹ * (2 * (∫ y, ‖f j y‖) + 2 * newtonBallConstant * C)
  let W (j : Bool) (i : Axis) := 6 * radialConstant * M j i
  let L (j : Bool) := V j + (∑ i, W j i) / N
  have hV (j : Bool) : 0 ≤ V j := by dsimp only [V, newtonBallConstant]; positivity
  have hW (j : Bool) (i : Axis) : 0 ≤ W j i := by
    dsimp only [W, radialConstant]
    exact mul_nonneg (by positivity) (hM j i)
  have hL (j : Bool) : 0 ≤ L j :=
    add_nonneg (hV j) (div_nonneg (Finset.sum_nonneg fun i _ => hW j i) hN.le)
  have hP (x : Space3) (hx : 2 * T ≤ ‖x‖) (j : Bool) :
      ‖scalarVacuumPotential c (a t) j x‖ ≤ L j / ‖x‖ := by
    have hp : 0 < ‖x‖ := by linarith
    have hf' : ‖∫ y, f j y / (N * ‖x-y‖)‖ ≤ V j / ‖x‖ := by
      have hv := (scalar_newton_tail hC (hf j)
        (Eventually.of_forall (hSup (j,none)).2.1) x hp (by linarith)).2
      have he : newton (f j) x = ∫ y, f j y / (N * ‖x-y‖) := rfl
      rwa [he] at hv
    have hF' (i : Axis) :
        ‖∫ y, scalarFluxKernel i (x-y) * F j i y‖ ≤ W j i / ‖x‖ := by
      have h := (derivative_newton_tail zero_le_one (hM j i) (scalarFluxKernel_measurable i)
        (hF j i) (fun y => by simpa only [one_mul] using norm_scalarFluxKernel_le i y)
        (hEnv j i) x hp).2
      simpa only [mul_one, W] using h
    have hSum : ‖∑ i : Axis, ∫ y, scalarFluxKernel i (x-y) * F j i y‖ ≤
        (∑ i, W j i) / ‖x‖ := by
      rw [Finset.sum_div]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hF' i)
    have he : scalarVacuumPotential c (a t) j x = -(∫ y, f j y / (N * ‖x-y‖)) +
        (∑ i : Axis, ∫ y, scalarFluxKernel i (x-y) * F j i y) / N :=
      E.scalar_green_representation hu t ha hL2 j x hp
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_div, Real.norm_of_nonneg hN.le]
    exact (add_le_add hf' (div_le_div_of_nonneg_right hSum hN.le)).trans_eq (by dsimp [L]; ring)
  let C₀ := (c.gamma / 2) * L true
  let C₁ := (c.gamma / 2) * (L false + c.gamma⁻¹ * C₀)
  have hγ : 0 < c.gamma := gamma_pos c
  have hC₀ : 0 ≤ C₀ := mul_nonneg (by positivity) (hL true)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (by positivity)
    (add_nonneg (hL false) (mul_nonneg (inv_nonneg.mpr hγ.le) hC₀))
  refine ⟨2 * T, C₀ + C₁, by linarith, add_nonneg hC₀ hC₁, fun x hx j => ?_⟩
  have hx₀ : 0 < ‖x‖ := by linarith
  have he₀ : (a t).1.1 x = -(c.gamma / 2) * scalarVacuumPotential c (a t) true x := by
    rw [scalarVacuumPotential]
    field_simp [hγ.ne']
  have he₁ : (a t).2.1 x = -(c.gamma / 2) *
      (scalarVacuumPotential c (a t) false x + c.gamma⁻¹ * (a t).1.1 x) := by
    rw [scalarVacuumPotential]
    field_simp [hγ.ne']
    ring
  have ha₀ : ‖(a t).1.1 x‖ ≤ C₀ / ‖x‖ := by
    rw [he₀, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ c.gamma / 2)]
    exact (mul_le_mul_of_nonneg_left (hP x hx true) (by positivity)).trans_eq (by dsimp [C₀]; ring)
  have ha₁ : ‖(a t).2.1 x‖ ≤ C₁ / ‖x‖ := by
    rw [he₁, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ c.gamma / 2)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hP x hx false)
      (mul_le_mul_of_nonneg_left ha₀ (inv_nonneg.mpr hγ.le))) (by positivity)).trans_eq
        (by dsimp [C₁]; ring)
  cases j
  · exact ha₀.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₁) hx₀.le)
  · exact ha₁.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₀) hx₀.le)

end QG.Scalar.Geometry.AuxiliaryPrice
