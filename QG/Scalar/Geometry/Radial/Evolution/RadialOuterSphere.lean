import QG.Scalar.Geometry.Radial.Evolution.RadialRepresentation
import QG.Geometry.Constraints.NewtonSurface
import QG.Geometry.Constraints.FluxLimit

/-! The nonpositive Laplacian and ADM flux give an outer six-mass sphere
with a uniform derivative margin for every positive-mass radial solve. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (units)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 400000

private theorem radial_ray_hasDerivAt {ψ : ℝ → ℝ}
    (h : ContDiff ℝ 1 (fun x : Space3 => ψ ‖x‖)) (n : UnitSphere)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt ψ (normalComponent (partialD (fun x : Space3 => ψ ‖x‖)) r n) r := by
  let u (x : Space3) := ψ ‖x‖
  have hline := (hasDerivAt_id r).smul_const n.val
  have hd := ((h.differentiable one_ne_zero) (r • n.val)).hasFDerivAt.comp_hasDerivAt r hline
  have hx : fderiv ℝ u (r • n.val) n.val = normalComponent (partialD u) r n := by
    calc
      _ = fderiv ℝ u (r • n.val) (∑ i, n.val i • axis i) :=
        congrArg (fun y => fderiv ℝ u (r • n.val) y) (axis_sum n.val).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, normalComponent, partialD]
  have he : (fun t : ℝ => u (t • n.val)) =ᶠ[𝓝 r] ψ := by
    have hpos : ∀ᶠ t : ℝ in 𝓝 r, 0 < t := Ioi_mem_nhds hr
    filter_upwards [hpos] with t ht
    simp only [u]
    rw [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.mp n.prop, mul_one]
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  change HasDerivAt (u ∘ fun t : ℝ => t • n.val) _ r
  rw [← hx]
  simpa only [id_eq, one_smul] using hd

private def firstAngle : UnitSphere :=
  ⟨axis 0, mem_sphere_zero_iff_norm.mpr (by simp [axis])⟩

private theorem radial_end {ψ : ℝ → ℝ}
    (he : Tendsto (fun x : Space3 => ψ ‖x‖) (Bornology.cobounded Space3) (𝓝 1)) :
    Tendsto ψ atTop (𝓝 1) := by
  have hproper : Tendsto (fun r : ℝ => r • firstAngle.val) atTop (Bornology.cobounded Space3) := by
    apply atTop_basis_Ioi.cobounded_of_norm.tendsto_right_iff.mpr
    intro R _
    filter_upwards [eventually_gt_atTop R, eventually_ge_atTop (0 : ℝ)] with r hR h₀
    change R < ‖r • firstAngle.val‖
    rwa [norm_smul, Real.norm_of_nonneg h₀, mem_sphere_zero_iff_norm.mp firstAngle.prop, mul_one]
  refine (he.comp hproper).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r h₀
  simp only [Function.comp_apply, norm_smul, Real.norm_of_nonneg h₀,
    mem_sphere_zero_iff_norm.mp firstAngle.prop, mul_one]

private theorem radial_deriv_bounds {ψ : ℝ → ℝ}
    (hreg : ContDiff ℝ 2 (fun x : Space3 => ψ ‖x‖))
    (hint : Integrable (grad2 (fun x : Space3 => ψ ‖x‖)))
    (hsign : ∀ x : Space3, grad2 (fun y : Space3 => ψ ‖y‖) x ≤ 0)
    {r : ℝ} (hr : 0 < r) :
    -mass ψ / (2 * r^2) ≤ deriv ψ r ∧ deriv ψ r ≤ 0 := by
  let u (x : Space3) := ψ ‖x‖
  have hCurrent : Current (partialD u) := fun i => partialD_smooth (m := 1) hreg i
  have hflux : (∫ x in ball (0 : Space3) r, grad2 u x) = (4 * Real.pi * r^2) * deriv ψ r := by
    change (∫ x in ball (0 : Space3) r, divergence (partialD u) x) = _
    rw [divergence_ball_local hCurrent hr]
    have hnormal (n : UnitSphere) : normalComponent (partialD u) r n = deriv ψ r :=
      (radial_ray_hasDerivAt (hreg.of_le (by decide)) n hr).deriv.symm
    simp only [surfaceFlux, hnormal, integral_const, smul_eq_mul, angular_mass]
    ring
  have hball : (∫ x in ball (0 : Space3) r, grad2 u x) ≤ 0 :=
    setIntegral_nonpos measurableSet_ball (fun x _ => hsign x)
  have hlower : (∫ x, grad2 u x) ≤ ∫ x in ball (0 : Space3) r, grad2 u x := by
    rw [← integral_add_compl measurableSet_ball hint]
    exact add_le_of_nonpos_right (setIntegral_nonpos measurableSet_ball.compl (fun x _ => hsign x))
  have hm : (∫ x, grad2 u x) = -(2 * Real.pi) * mass ψ := by
    unfold mass u
    field_simp [Real.pi_ne_zero]
  rw [hflux] at hball hlower
  rw [hm] at hlower
  have hp : 0 < 4 * Real.pi * r^2 := by positivity
  refine ⟨(div_le_iff₀ (by positivity : 0 < 2 * r^2)).2 ?_,
    nonpos_of_mul_nonpos_right hball hp⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.pi by positivity)
  calc
    (2 * Real.pi) * -mass ψ = -(2 * Real.pi) * mass ψ := by ring
    _ ≤ (4 * Real.pi * r^2) * deriv ψ r := hlower
    _ = (2 * Real.pi) * (deriv ψ r * (2 * r^2)) := by ring

private theorem radial_value_bounds {ψ : ℝ → ℝ}
    (hreg : ContDiff ℝ 2 (fun x : Space3 => ψ ‖x‖))
    (hint : Integrable (grad2 (fun x : Space3 => ψ ‖x‖)))
    (hsign : ∀ x : Space3, grad2 (fun y : Space3 => ψ ‖y‖) x ≤ 0)
    (he : Tendsto (fun x : Space3 => ψ ‖x‖) (Bornology.cobounded Space3) (𝓝 1))
    {r : ℝ} (hr : 0 < r) : 1 ≤ ψ r ∧ ψ r ≤ 1 + mass ψ / (2*r) := by
  have hlim := radial_end he
  have hdiff (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : DifferentiableAt ℝ ψ x :=
    (radial_ray_hasDerivAt (hreg.of_le (by decide)) firstAngle hx).differentiableAt
  have hanti : AntitoneOn ψ (Ioi (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff x (interior_subset hx)).differentiableWithinAt)
      (fun x hx => (radial_deriv_bounds hreg hint hsign (interior_subset hx)).2)
  let F (x : ℝ) := ψ x - (mass ψ / 2) * x⁻¹
  have hF (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt F (deriv ψ x + mass ψ / (2*x^2)) x := by
    have hx₀ : (0 : ℝ) < x := hx
    have hd := ((hdiff x hx).hasDerivAt).sub (((hasDerivAt_id x).inv hx₀.ne').const_mul (mass ψ / 2))
    change HasDerivAt F (deriv ψ x - (mass ψ / 2) * (-1 / x^2)) x at hd
    rw [show deriv ψ x - (mass ψ / 2) * (-1 / x^2) = deriv ψ x + mass ψ / (2*x^2) by
      field_simp [hx₀.ne']
      ring] at hd
    exact hd
  have hmono : MonotoneOn F (Ioi (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hF x (interior_subset hx)).deriv]
        have h := (radial_deriv_bounds hreg hint hsign (interior_subset hx)).1
        rw [neg_div] at h
        linarith only [h])
  have hlimF : Tendsto F atTop (𝓝 1) := by
    simpa only [F, mul_zero, sub_zero] using
      hlim.sub (tendsto_inv_atTop_zero.const_mul (mass ψ / 2))
  refine ⟨le_of_tendsto hlim (eventually_ge_atTop r |>.mono fun x hx => hanti hr (hr.trans_le hx) hx), ?_⟩
  have h := ge_of_tendsto hlimF (eventually_ge_atTop r |>.mono fun x hx => hmono hr (hr.trans_le hx) hx)
  change ψ r - (mass ψ / 2) * r⁻¹ ≤ 1 at h
  have ht : (mass ψ / 2) * r⁻¹ = mass ψ / (2*r) := by field_simp
  rw [ht] at h
  exact (sub_le_iff_le_add).mp h

private theorem areaRadius_deriv_lower_of_superharmonic {ψ : ℝ → ℝ}
    (hreg : ContDiff ℝ 2 (fun x : Space3 => ψ ‖x‖))
    (hint : Integrable (grad2 (fun x : Space3 => ψ ‖x‖)))
    (hsign : ∀ x : Space3, grad2 (fun y : Space3 => ψ ‖y‖) x ≤ 0)
    (he : Tendsto (fun x : Space3 => ψ ‖x‖) (Bornology.cobounded Space3) (𝓝 1))
    (hM : 0 < mass ψ) {r : ℝ} (hr : 2 * mass ψ ≤ r) :
    1 / 2 ≤ deriv (areaRadius ψ) r := by
  have hr₀ : 0 < r := (by positivity : 0 < 2 * mass ψ).trans_le hr
  have hψ := (radial_value_bounds hreg hint hsign he hr₀).1
  have hd := (radial_ray_hasDerivAt (hreg.of_le (by decide)) firstAngle hr₀).differentiableAt
  have hf := (hasDerivAt_id r).mul (hd.hasDerivAt.pow 2)
  change 1 / 2 ≤ deriv (id * ψ ^ 2) r
  rw [hf.deriv]
  have h := mul_le_mul_of_nonneg_left (radial_deriv_bounds hreg hint hsign hr₀).1
    (show 0 ≤ 2*r*ψ r by positivity)
  have h' : -((mass ψ / r) * ψ r) ≤ (2*r*ψ r) * deriv ψ r := by
    calc
      _ = (2*r*ψ r) * (-mass ψ / (2*r^2)) := by field_simp
      _ ≤ _ := h
  have hmass : mass ψ / r ≤ 1/2 := (div_le_iff₀ hr₀).2 (by linarith)
  have hh := mul_le_mul_of_nonneg_right hmass (show 0 ≤ ψ r by positivity)
  norm_num [Pi.pow_apply] at ⊢
  nlinarith only [h', hh, mul_nonneg (sub_nonneg.mpr hψ) (show 0 ≤ ψ r + 1/2 by positivity)]

/-- Every positive-ADM-mass regular spherical solve has a greatest
six-mass sphere. Its isotropic derivative is at least one half. -/
theorem regularSolve_outerSixSphere {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) (hM : 0 < mass ψ) :
    IsGreatest (sixSphere ψ) (sSup (sixSphere ψ)) ∧
      1 / 2 ≤ deriv (areaRadius ψ) (sSup (sixSphere ψ)) := by
  obtain ⟨_, _, hEq, hreg, hint, he, _, _⟩ := hs
  have hsign (x : Space3) : grad2 (fun y : Space3 => ψ ‖y‖) x ≤ 0 := by
    apply nonpos_of_neg_nonneg
    obtain ⟨hpos, _, _, _, hx⟩ := hEq x
    rw [hx]
    have hmat (A : Mat3) : 0 ≤ dot3 A A :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hgrad : 0 ≤ ∑ i : Axis, partialD (position (toEnergy units q) sc) i x ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact add_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hgrad) hpos.le)
      (mul_nonneg (add_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _))
        (mul_nonneg (by positivity) (hmat _))) (zpow_nonneg hpos.le _))
  let L := 2 * mass ψ
  let U := 6 * mass ψ
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLU : L ≤ U := by dsimp only [L, U]; linarith
  have hleft : areaRadius ψ L ≤ U := by
    have hb := radial_value_bounds (hreg 2) hint hsign he hL
    have hv : ψ L ≤ 5 / 4 := by
      have h := hb.2
      dsimp only [L] at h
      field_simp [hM.ne'] at h
      nlinarith only [h]
    unfold areaRadius
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hb.1]) hv 2) hL.le)
    dsimp only [L, U]
    nlinarith only [hM]
  have hright : U ≤ areaRadius ψ U := by
    have hb := (radial_value_bounds (hreg 2) hint hsign he (hL.trans_le hLU)).1
    apply le_trans (le_of_eq (mul_one U).symm) (mul_le_mul_of_nonneg_left _ (hL.trans_le hLU).le)
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hb 2
  have hdiff (x : ℝ) (hx : x ∈ Ici L) : DifferentiableAt ℝ (areaRadius ψ) x :=
    (differentiableAt_id.mul ((radial_ray_hasDerivAt (hreg 1) firstAngle (hL.trans_le hx)).differentiableAt.pow 2))
  have hcont : ContinuousOn (areaRadius ψ) (Ici L) :=
    fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (areaRadius ψ) (Ici L) :=
    strictMonoOn_of_deriv_pos (convex_Ici L) hcont
      (fun x hx => (by norm_num : (0:ℝ) < 1/2).trans_le
        (areaRadius_deriv_lower_of_superharmonic (hreg 2) hint hsign he hM (interior_subset hx)))
  obtain ⟨r, hr, hrEq⟩ := intermediate_value_Icc hLU
    (hcont.mono (fun _ hx => hx.1)) (show U ∈ Icc (areaRadius ψ L) (areaRadius ψ U) from ⟨hleft, hright⟩)
  have hgreat : IsGreatest (sixSphere ψ) r := by
    refine ⟨⟨hL.trans_le hr.1, hrEq⟩, fun t ht => le_of_not_gt fun hrt => ?_⟩
    exact (hmono hr.1 (hr.1.trans hrt.le) hrt).ne (hrEq.trans ht.2.symm)
  rw [hgreat.csSup_eq]
  exact ⟨hgreat, areaRadius_deriv_lower_of_superharmonic (hreg 2) hint hsign he hM hr.1⟩


/-- The selected exact centres have unit ADM mass and the same uniform
areal-radius derivative margin. -/
theorem continuation_centre_uniform_outerSixSphere
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) :
    let ψ := ScalarModel.BH.conf (A.D t)
    mass ψ = 1 ∧ IsGreatest (sixSphere ψ) (sSup (sixSphere ψ)) ∧
      1 / 2 ≤ deriv (areaRadius ψ) (sSup (sixSphere ψ)) := by
  have hM : mass (ScalarModel.BH.conf (A.D t)) = 1 := (A.lift t).2.2.2.2.1.2.2.1
  refine ⟨hM, regularSolve_outerSixSphere (regularSolve_toAmp_of_represents (A.lift t)) ?_⟩
  rw [hM]
  norm_num


end QG.Scalar.Geometry
