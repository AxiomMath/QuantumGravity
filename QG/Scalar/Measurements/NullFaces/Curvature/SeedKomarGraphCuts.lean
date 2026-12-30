import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraph

/-! Cartesian Komar charges on the two spheres of a radial time graph. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel
open QG.Geometry (UnitSphere normalComponent surfaceFlux)
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private seedKomar_sum_symm_skew from QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraph

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The spherical charge in Cartesian ADM coordinates, with the date evaluated on the graph. -/
def seedKomarGraphCharge (f : Function3) (K : Index → Index → Function4) (r : ℝ) : ℝ :=
  surfaceFlux (fun i x => K 0 i.succ (f x,x)) r

private theorem seedKomar_norm_on_sphere (r : ℝ) (hr : 0 < r) (n : UnitSphere) :
    ‖r • n.val‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp n.property, mul_one]

private theorem seedKomar_radial_partial {T : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hT : DifferentiableAt ℝ T r) (n : UnitSphere) (i : Axis) :
    partialD (fun y : Space3 => T ‖y‖) i (r • n.val) = deriv T r * n.val i := by
  let x := r • n.val
  have hn : ‖x‖ = r := seedKomar_norm_on_sphere r hr n
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (show ‖x‖ ^ 2 ≠ 0 by rw [hn]; positivity)
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hsq
  have hT' : DifferentiableAt ℝ T ‖x‖ := hn.symm ▸ hT
  have h := hT'.hasFDerivAt.comp x hsq
  change fderiv ℝ (T ∘ fun y : Space3 => ‖y‖) x (axis i) = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, axis, EuclideanSpace.inner_single_right, hn]
  simp only [fderiv_eq_smul_deriv, smul_eq_mul, one_mul, starRingEnd_apply, star_trivial, two_nsmul]
  change (1 / (2 * r) * (((r • n.val) i) + ((r • n.val) i))) * deriv T r = _
  rw [PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- On a sphere the radial graph slope gives no contribution to the normal cut flux. -/
theorem seedKomarGraph_surfaceFlux {T : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hT : DifferentiableAt ℝ T r) {K : Index → Index → Function4}
    (hSkew : ∀ a b p, K a b p = -K b a p) :
    surfaceFlux (seedKomarGraphVector (fun x => T ‖x‖) K) r =
      seedKomarGraphCharge (fun x => T ‖x‖) K r := by
  unfold surfaceFlux seedKomarGraphCharge
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun n => ?_
  let x := r • n.val
  let p : Four := (T ‖x‖,x)
  have hZ : (∑ i : Axis, ∑ j : Axis, (n.val i * n.val j) * K j.succ i.succ p) = 0 :=
    seedKomar_sum_symm_skew (fun i j => n.val i * n.val j) (fun i j => K j.succ i.succ p)
      (fun _ _ => mul_comm _ _) (fun i j => hSkew j.succ i.succ p)
  have hCorr : (∑ i : Axis, n.val i * ∑ j : Axis,
      (deriv T r * n.val j) * K j.succ i.succ p) = 0 := by
    calc
      _ = deriv T r * ∑ i : Axis, ∑ j : Axis, (n.val i * n.val j) * K j.succ i.succ p := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hZ, mul_zero]
  simp only [normalComponent, seedKomarGraphVector, seedKomar_radial_partial hr hT n,
    mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_self.mpr hCorr

/-- Integrating the graph density over a punctured radial graph gives the outer
Cartesian charge minus the inner one. The regularity is local to the closed annulus. -/
theorem seedKomarGraph_integral {S : Set Four} {V : Set ℝ} (hS : IsOpen S) (hV : IsOpen V)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ 2 T V) {K : Index → Index → Function4}
    (hK : ∀ a b, ContDiffOn ℝ 1 (K a b) S) (hSkew : ∀ a b p, K a b p = -K b a p)
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (hI : Icc δ R ⊆ V)
    (hband : ∀ x ∈ closedBall (0 : Space3) R \ ball 0 δ, (T ‖x‖,x) ∈ S) :
    let f : Function3 := fun x => T ‖x‖
    (∫ x in ball (0 : Space3) R \ ball 0 δ,
      seedKomarGraphDensity f (fun a p => ∑ b, d4 (K a b) b p) x) =
        seedKomarGraphCharge f K R - seedKomarGraphCharge f K δ := by
  intro f
  let path (x : Space3) := (f x,x)
  let O := ({x : Space3 | x ≠ 0} ∩ (fun x : Space3 => ‖x‖) ⁻¹' V) ∩ path ⁻¹' S
  have hV' : IsOpen ((fun x : Space3 => ‖x‖) ⁻¹' V) := hV.preimage continuous_norm
  have hf : ContDiffOn ℝ 2 f ({x : Space3 | x ≠ 0} ∩ (fun x : Space3 => ‖x‖) ⁻¹' V) := by
    intro x hx
    exact ((hT.contDiffAt (hV.mem_nhds hx.2)).comp x (contDiffAt_norm ℝ hx.1)).contDiffWithinAt
  have hO : IsOpen O :=
    (hf.continuousOn.prodMk continuousOn_id).isOpen_inter_preimage (isOpen_ne.inter hV') hS
  have hfO : ContDiffOn ℝ 2 f O := hf.mono inter_subset_left
  have hmap : MapsTo path O S := fun _ hx => hx.2
  have hB : closedBall (0 : Space3) R \ ball 0 δ ⊆ O := by
    intro x hx
    have hUpper : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx.1
    have hLower : δ ≤ ‖x‖ := le_of_not_gt fun h => hx.2 (by simpa only [mem_ball, dist_zero_right] using h)
    have hx' : x ≠ 0 := fun h => hx.2 (h.symm ▸ mem_ball_self hδ)
    exact ⟨⟨hx',hI ⟨hLower,hUpper⟩⟩,hband x hx⟩
  have hVdiff (r : ℝ) (hr : r ∈ Icc δ R) : DifferentiableAt ℝ T r :=
    (hT.contDiffAt (hV.mem_nhds (hI hr))).differentiableAt (by norm_num)
  have hr : 0 < R := hδ.trans_le hδR
  rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) (fun x hx => by
    have hxo := hB ⟨ball_subset_closedBall hx.1,hx.2⟩
    exact (seedKomarGraph_divergence (hfO.contDiffAt (hO.mem_nhds hxo))
      (fun a b => ((hK a b).contDiffAt (hS.mem_nhds (hmap hxo))).differentiableAt one_ne_zero)
      hSkew).symm),
    faceSpatialDivergence_integral_annulus hδ hδR hO hB
      (seedKomarGraphVector_contDiffOn hO hfO hmap hK),
    seedKomarGraph_surfaceFlux hr (hVdiff R ⟨hδR,le_rfl⟩) hSkew,
    seedKomarGraph_surfaceFlux hδ (hVdiff δ ⟨le_rfl,hδR⟩) hSkew]

end QG.Scalar.Laboratory
