import QG.ScalarModel.Entanglement
import QG.Geometry.Constraints.EinsteinChart
import QG.Geometry.Hamiltonian.MixedVertex
import QG.Geometry.Hamiltonian.NewtonVertex
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Newton geometry and finite outcome calculations for the four-path experiment. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open ScalarModel
open ScalarModel.Paths

open QG.Geometry (partialD_smooth partialD_scale normalComponent surfaceFlux angular angular_mass
  axis_sum divergence_ball einsteinChart rayPot_end rayPot vertexU scalar_vertex newton_vertex
  quadraticSource tensorSquare gradientSquare curvCoeff_zero partialD_zero)

private theorem bump_nonzero_point {p : Test} (hp : p ≠ 0) : ∃ x, p x ≠ 0 := by
  by_contra! h
  exact hp (SchwartzMap.ext fun x => by simpa using h x)

private theorem bump_square_integrable {p : Test} (hp : HasCompactSupport p) :
    Integrable (fun y => p y ^ 2) := by
  simp only [pow_two]
  exact (p.continuous.mul p.continuous).integrable_of_hasCompactSupport hp.mul_left

/-- The aligned and diagonal distances are different and the nonzero radial bump
has positive squared mass. -/
theorem path_distanceCombination_pos (l : Layout) : 0 < distanceCombination l := by
  have hm : 0 < ∫ x, l.bump x ^ 2 := by
    obtain ⟨x, hx⟩ := bump_nonzero_point l.compact.2.1
    exact integral_pos_of_integrable_nonneg_nonzero (l.bump.continuous.pow 2)
      (bump_square_integrable l.compact.1) (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
  have hv := l.positive.2
  have hs : l.v < Real.sqrt (l.u ^ 2 + l.v ^ 2) := by
    apply (Real.lt_sqrt (show 0 ≤ l.v from hv.le)).mpr
    linarith [sq_pos_of_pos l.positive.1]
  have hdist : (2 * Real.sqrt (l.u ^ 2 + l.v ^ 2))⁻¹ < (2 * l.v)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith)
  unfold distanceCombination
  exact mul_pos (by positivity) (sub_pos.mpr hdist)

private theorem tsupport_preimage_homeomorph (f : Space3 → ℝ) (T : Space3 ≃ₜ Space3) :
    tsupport (f ∘ T) = T ⁻¹' tsupport f := by
  change closure (Function.support (f ∘ T)) = T ⁻¹' closure (Function.support f)
  rw [T.preimage_closure]
  rfl

private theorem tsupport_radial {p : Test} (hp : radialTest p) {x y : Space3}
    (h : ‖x‖ = ‖y‖) (hx : x ∈ tsupport p) : y ∈ tsupport p := by
  let T : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (y - x))ᗮ.reflection
  have hT : T y = x := Submodule.reflection_sub h.symm
  have he : (p : Space3 → ℝ) ∘ T.toHomeomorph = p :=
    funext fun z => hp.2.2 (T z) z (T.norm_map z)
  rw [← he, tsupport_preimage_homeomorph]
  simpa [Set.mem_preimage, hT] using hx

private def pathCenter (l : Layout) (i : Paths.Slot) : Space3 :=
  (if i.2 = 0 then l.u else -l.u) • axis 0 + (if i.1 then -l.v else l.v) • axis 1

private theorem tsupport_path (l : Layout) (i : Paths.Slot) (z : Space3) :
    z ∈ tsupport (l.f i) ↔ z - pathCenter l i ∈ tsupport l.bump := by
  let T : Space3 ≃ₜ Space3 := Homeomorph.addRight (-pathCenter l i)
  have he : ((l.f i) : Space3 → ℝ) = (l.bump : Space3 → ℝ) ∘ T :=
    funext fun y => by simpa [T, pathCenter, sub_eq_add_neg] using l.translate i y
  rw [he, tsupport_preimage_homeomorph]
  simp [T, sub_eq_add_neg]

private theorem norm_axes_sq (a b : ℝ) :
    ‖a • axis 0 + b • axis 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [axis, PiLp.add_apply, PiLp.smul_apply]

private theorem path_radius (l : Layout) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < l.v ∧ ∀ y ∈ tsupport l.bump, ‖y‖ ≤ ρ := by
  obtain ⟨x, hx⟩ := bump_nonzero_point l.compact.2.1
  obtain ⟨y, hy, hmax⟩ := l.compact.1.isCompact.exists_isMaxOn
    ⟨x, subset_tsupport _ hx⟩ continuous_norm.continuousOn
  refine ⟨‖y‖, norm_nonneg _, ?_, fun z hz => hmax hz⟩
  by_contra! h
  let d := Real.sqrt (‖y‖ ^ 2 - l.v ^ 2)
  have hd : d ^ 2 = ‖y‖ ^ 2 - l.v ^ 2 :=
    Real.sq_sqrt (by nlinarith [l.positive.2])
  have hnorm (b : ℝ) (hb : b ^ 2 = l.v ^ 2) : ‖d • axis 0 + b • axis 1‖ = ‖y‖ := by
    have hs := norm_axes_sq d b
    rw [hd, hb, sub_add_cancel] at hs
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  let z := (d + l.u) • axis 0
  have h0 : z - pathCenter l (false, 0) = d • axis 0 + (-l.v) • axis 1 := by
    simp [z, pathCenter, add_smul, neg_smul]
    abel
  have h1 : z - pathCenter l (true, 0) = d • axis 0 + l.v • axis 1 := by
    simp [z, pathCenter, add_smul, neg_smul]
    abel
  have h0' : z ∈ tsupport (l.f (false, 0)) := by
    rw [tsupport_path, h0]
    exact tsupport_radial l.compact (hnorm (-l.v) (by ring)).symm hy
  have h1' : z ∈ tsupport (l.f (true, 0)) := by
    rw [tsupport_path, h1]
    exact tsupport_radial l.compact (hnorm l.v rfl).symm hy
  exact Set.disjoint_left.mp (l.separate (by decide)) h0' h1'

private theorem newton_radiality {p : Test} (hp : radialTest p) {x y : Space3}
    (h : ‖x‖ = ‖y‖) : newton p x = newton p y := by
  let T : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (x - y))ᗮ.reflection
  have hT : T x = y := Submodule.reflection_sub h
  unfold newton
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
    (g := fun z => p z ^ 2 / (4 * Real.pi * ‖y - z‖))]
  apply integral_congr_ae
  filter_upwards with z
  change p z ^ 2 / (4 * Real.pi * ‖x - z‖) =
    p (T z) ^ 2 / (4 * Real.pi * ‖y - T z‖)
  rw [hp.2.2 (T z) z (T.norm_map z), ← hT, ← T.map_sub, T.norm_map]

private theorem normalComponent_hasDerivAt {u : Function3} (hu : ContDiff ℝ 1 u)
    (n : QG.Geometry.UnitSphere) (r : ℝ) :
    HasDerivAt (fun t : ℝ => u (t • n.val)) (normalComponent (partialD u) r n) r := by
  have hline := (hasDerivAt_id r).smul_const n.val
  have h := ((hu.differentiable one_ne_zero) (r • n.val)).hasFDerivAt.comp_hasDerivAt r hline
  have he : fderiv ℝ u (r • n.val) n.val = normalComponent (partialD u) r n := by
    calc
      _ = fderiv ℝ u (r • n.val) (∑ i, n.val i • axis i) :=
        congrArg (fun y => fderiv ℝ u (r • n.val) y) (axis_sum n.val).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, normalComponent, partialD]
  change HasDerivAt (u ∘ fun t : ℝ => t • n.val) _ r
  simpa only [id_eq, one_smul, he] using h

private theorem radial_flux_outside {p : Test} {u : Function3} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hsupport : ∀ y ∈ tsupport p, ‖y‖ ≤ ρ)
    (hp : HasCompactSupport p) (hu : ContDiff ℝ 2 u)
    (hP : ∀ x, -grad2 u x = p x ^ 2) (hU : ∀ x y, ‖x‖ = ‖y‖ → u x = u y)
    (n : QG.Geometry.UnitSphere) {r : ℝ} (hr : ρ < r) :
    HasDerivAt (fun t : ℝ => u (t • n.val))
      (-((∫ y, p y ^ 2) / (4 * Real.pi)) / r ^ 2) r := by
  have hr₀ := hρ.trans_lt hr
  have hD := normalComponent_hasDerivAt (hu.of_le (by norm_num)) n r
  have hrows (m : QG.Geometry.UnitSphere) :
      normalComponent (partialD u) r m = normalComponent (partialD u) r n := by
    have hEq : (fun t : ℝ => u (t • m.val)) = fun t : ℝ => u (t • n.val) :=
      funext fun t => hU _ _ (by simp [norm_smul])
    exact (hEq ▸ normalComponent_hasDerivAt (hu.of_le (by norm_num)) m r).unique hD
  have he : grad2 u = fun y => -(p y ^ 2) :=
    funext fun y => neg_eq_iff_eq_neg.mp (hP y)
  have hi : Integrable (grad2 u) := by
    rw [he]
    exact (bump_square_integrable hp).neg
  have hf : (∫ y in ball 0 r, grad2 u y) = surfaceFlux (partialD u) r :=
    divergence_ball (fun i => partialD_smooth (m := 1) hu i) hi hr₀
  have hmass : (∫ y in ball 0 r, grad2 u y) = -(∫ y, p y ^ 2) := by
    rw [he, integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy
      (mem_ball_zero_iff.mpr ((hsupport y h).trans_lt hr))), zero_pow (by decide)]
  rw [hmass, surfaceFlux, show (fun m => normalComponent (partialD u) r m) =
    (fun _ => normalComponent (partialD u) r n) from funext hrows,
    integral_const, smul_eq_mul, angular_mass] at hf
  convert hD using 1
  field_simp [hr₀.ne', Real.pi_ne_zero]
  linarith only [hf]

/-- Newton's exterior formula for smooth compact radial densities in three
dimensions. Radial symmetry makes the flux constant on each exterior sphere. -/
private theorem newton_of_radial_outside {p : Test} (hp : radialTest p) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hsupport : ∀ y ∈ tsupport p, ‖y‖ ≤ ρ) {x : Space3} (hx : ρ < ‖x‖) :
    newton p x = (∫ y, p y ^ 2) / (4 * Real.pi * ‖x‖) := by
  let c : Constants := ⟨1, 1, by norm_num, by norm_num⟩
  let C := einsteinChart c
  let z := momentumPulse p
  let u : Function3 := fun y => 8 * vertexU C z y
  have hQ : quadraticSource z = fun y => (1 / 8) * p y ^ 2 := by
    funext y
    simp [quadraticSource, z, momentumPulse, tensorSquare, gradientSquare, curvCoeff_zero,
      partialD_zero]
    ring
  have hN (y : Space3) : u y = newton p y := by
    change 8 * vertexU C z y = _
    rw [(newton_vertex C z y).2, hQ, QG.Geometry.newton_scale]
    unfold newton QG.Geometry.newton
    ring
  have hP (y : Space3) : -grad2 u y = p y ^ 2 := by
    have hv := scalar_vertex C z y
    rw [hQ] at hv
    simp only [u, grad2, partialD_scale, ← Finset.mul_sum]
    change -(8 * grad2 (vertexU C z) y) = _
    linarith only [hv]
  have hU (y w : Space3) (h : ‖y‖ = ‖w‖) : u y = u w := by
    rw [hN, hN, newton_radiality hp h]
  have hu : ContDiff ℝ 2 u :=
    contDiff_const.mul ((rayPot_end C z 2).scalar.smooth.div_const _)
  have hx₀ := hρ.trans_lt hx
  let n : QG.Geometry.UnitSphere := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    simp [norm_smul, hx₀.ne'])⟩
  have hn₁ : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.prop
  have hnx : ‖x‖ • n.val = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hx₀.ne', one_smul]
  let f := fun t : ℝ => u (t • n.val)
  let m := (∫ y, p y ^ 2) / (4 * Real.pi)
  let g := fun t : ℝ => m * t⁻¹
  have hf (t : ℝ) (ht : t ∈ Ioi ρ) : HasDerivAt f (-m / t ^ 2) t :=
    radial_flux_outside hρ hsupport hp.1 hu hP hU n ht
  have hg (t : ℝ) (ht : t ∈ Ioi ρ) : HasDerivAt g (-m / t ^ 2) t := by
    convert (hasDerivAt_inv (hρ.trans_lt ht).ne').const_mul m using 1
    ring
  obtain ⟨k, hk⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq (convex_Ioi ρ).isPreconnected
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).deriv.trans (hg t ht).deriv.symm)
  have hnlim : Tendsto (fun t : ℝ => t • n.val) atTop (Bornology.cobounded Space3) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h₀
    simp [norm_smul, hn₁, Real.norm_of_nonneg h₀]
  have hulim : Tendsto u (Bornology.cobounded Space3) (𝓝 0) := by
    have hd := ((rayPot_end C z 2).scalar.field.div_const (c.kappa ^ 2)).scale 8
    exact hd.limit (by decide)
  have hflim : Tendsto f atTop (𝓝 0) := hulim.comp hnlim
  have hglim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using tendsto_inv_atTop_zero.const_mul m
  have hflim' : Tendsto f atTop (𝓝 k) := by
    have ht := hglim.add_const k
    rw [zero_add] at ht
    exact ht.congr' ((eventually_gt_atTop ρ).mono fun t ht => (hk ht).symm)
  have hk₀ : k = 0 := tendsto_nhds_unique hflim' hflim
  have he := hk hx
  change u (‖x‖ • n.val) = m * ‖x‖⁻¹ + k at he
  rw [hk₀, add_zero, hnx, hN] at he
  rw [he]
  simp only [m, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem newton_translate_path (l : Layout) (i : Paths.Slot) (x : Space3) :
    newton (l.f i) x = newton l.bump (x - pathCenter l i) := by
  unfold newton
  rw [← integral_add_right_eq_self
    (fun y => l.f i y ^ 2 / (4 * Real.pi * ‖x - y‖)) (pathCenter l i)]
  apply integral_congr_ae
  filter_upwards with y
  have ht : l.f i (y + pathCenter l i) = l.bump y := by
    simpa [pathCenter] using l.translate i (y + pathCenter l i)
  rw [ht, show x - (y + pathCenter l i) = x - pathCenter l i - y by abel]

private theorem linkEnergy_of_pathCenters (l : Layout) (i j : Paths.Slot) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hsupp : ∀ y ∈ tsupport l.bump, ‖y‖ ≤ ρ)
    (hsep : 2 * ρ < ‖pathCenter l i - pathCenter l j‖) :
    linkEnergy (l.f i) (l.f j) =
      (∫ y, l.bump y ^ 2) ^ 2 / (4 * Real.pi * ‖pathCenter l i - pathCenter l j‖) := by
  let a := pathCenter l i
  let b := pathCenter l j
  let M := ∫ y, l.bump y ^ 2
  have he (x : Space3) : l.f i (x + a) = l.bump x := by
    simpa [a, pathCenter] using l.translate i (x + a)
  have hden (x : Space3) : ‖x + a - b‖ = ‖(b - a) - x‖ := by
    rw [show x + a - b = -((b - a) - x) by abel, norm_neg]
  have hmass :
      (∫ x, l.f i (x + a) ^ 2 * newton (l.f j) (x + a)) = M * newton l.bump (b - a) := by
    rw [newton, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [he, newton_translate_path]
    by_cases hx : x ∈ tsupport l.bump
    · have hn := norm_sub_le (x + a - b) x
      rw [show x + a - b - x = a - b by abel] at hn
      have h : ρ < ‖x + a - b‖ := by
        change 2 * ρ < ‖a - b‖ at hsep
        linarith only [hsep, hn, hsupp x hx]
      rw [show pathCenter l j = b from rfl, newton_of_radial_outside l.compact hρ hsupp h, hden]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  unfold linkEnergy
  rw [← integral_add_right_eq_self (fun x => l.f i x ^ 2 * newton (l.f j) x) a, hmass]
  have hdist : ρ < ‖b - a‖ := by
    change 2 * ρ < ‖a - b‖ at hsep
    rw [norm_sub_rev]
    linarith only [hρ, hsep]
  rw [newton_of_radial_outside l.compact hρ hsupp hdist, norm_sub_rev]
  change M * (M / (4 * Real.pi * ‖a - b‖)) = _
  ring

private theorem pathCenter_dist (l : Layout) (i j : Fin 2) :
    ‖pathCenter l (false, i) - pathCenter l (true, j)‖ =
      if i = j then 2 * l.v else 2 * Real.sqrt (l.u ^ 2 + l.v ^ 2) := by
  have hv := l.positive.2
  have he : pathCenter l (false, i) - pathCenter l (true, j) =
      ((if i = 0 then l.u else -l.u) - (if j = 0 then l.u else -l.u)) • axis 0 +
        (2 * l.v) • axis 1 := by
    simp [pathCenter, sub_smul, two_mul, add_smul, neg_smul]
    abel
  rw [he]
  apply (sq_eq_sq₀ (norm_nonneg _) (by split <;> positivity)).mp
  rw [norm_axes_sq]
  fin_cases i <;> fin_cases j <;> norm_num [Real.mul_self_sqrt (by positivity :
    0 ≤ l.u ^ 2 + l.v ^ 2), mul_pow] <;>
    rw [Real.sq_sqrt (by positivity : 0 ≤ l.u ^ 2 + l.v ^ 2)] <;> ring

/-- The Newton cross term for the specified translates is the inverse-distance
difference, with the Lebesgue squared mass of the bump on both legs. -/
theorem path_cross_eq_distanceCombination (l : Layout) : cross l = distanceCombination l := by
  obtain ⟨ρ, hρ, hv, hsupp⟩ := path_radius l
  have hsep (i j : Fin 2) : 2 * ρ < ‖pathCenter l (false, i) - pathCenter l (true, j)‖ := by
    rw [pathCenter_dist]
    split
    · linarith
    · have hs : l.v < Real.sqrt (l.u ^ 2 + l.v ^ 2) := by
        apply (Real.lt_sqrt l.positive.2.le).mpr
        linarith [sq_pos_of_pos l.positive.1]
      linarith only [hv, hs]
  have hlink (i j : Fin 2) := linkEnergy_of_pathCenters l (false, i) (true, j) hρ hsupp (hsep i j)
  unfold cross distanceCombination
  simp only [hlink, pathCenter_dist]
  norm_num
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem path_cross_pos (l : Layout) : 0 < cross l :=
  path_cross_eq_distanceCombination l ▸ path_distanceCombination_pos l


private theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem normSq_cis (a : ℝ) : Complex.normSq (cis a) = 1 := by
  rw [← Complex.sq_norm]
  simp [cis, Complex.norm_exp_I_mul_ofReal]

private theorem inner_ket_left {ι : Type} [Fintype ι] (i : ι) (z : (Register ι).E) :
    ⟪ket i, z⟫_ℂ = z i := by
  simp only [ket, EuclideanSpace.basisFun_inner]

private theorem ket_sum_coord {ι : Type} [Fintype ι] (z : ι → ℂ) (i : ι) :
    (∑ j, z j • ket j : (Register ι).E) i = z i := by
  simpa only [ket, EuclideanSpace.basisFun_inner, WithLp.equiv_symm_apply] using congrArg (fun v : (Register ι).E => v i)
    ((EuclideanSpace.basisFun ι ℂ).sum_repr' ((WithLp.equiv 2 (ι → ℂ)).symm z))

private theorem ev_outer_re {H : Hilbert} (u v : H.E) :
    (ev v (outer u u)).re = Complex.normSq ⟪u, v⟫_ℂ := by
  rw [ev, outer, InnerProductSpace.inner_right_rankOne_apply, ← inner_conj_symm u v,
    Complex.mul_conj]
  simp only [Complex.ofReal_re, Complex.normSq_conj]

private theorem witness_eval {c : Constants} (x : Realized c) (l : Layout)
    (r τ : ℝ) (z : Out.E) :
    (ev z (witness x l r τ)).re =
      (∑ i : Path, Complex.normSq (z (some i.1, some i.2))) -
        2 * Complex.normSq ⟪bellPreimage x l r τ, z⟫_ℂ := by
  have h_re (w : ℂ) : ((2 : ℂ) * w).re = 2 * w.re := by norm_num [Complex.mul_re]
  simp only [witness, ev, sub_apply, sum_apply, smul_apply, inner_sub_right, inner_sum,
    inner_smul_right, Complex.sub_re, Complex.re_sum, h_re]
  change (∑ i : Path, (ev z (diag (some i.1, some i.2))).re) -
      2 * (ev z (outer (bellPreimage x l r τ) (bellPreimage x l r τ))).re = _
  simp only [diag, mu, ev_outer_re, ket, EuclideanSpace.basisFun_inner]

private theorem hadamard_coeff (i j : Fin 2) :
    hadamard i j / Real.sqrt 2 = (if i = 1 ∧ j = 1 then -1 else 1) / 2 := by
  unfold hadamard
  rw [div_div, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem corrected_factor (E : Path → ℝ) (t : ℝ) (i : Path) :
    corrected E t i = cis (t * (E (i.1, 0) - E (0, 0))) * cis (t * E (0, i.2)) := by
  rw [← cis_add, corrected]
  congr 1
  ring

private theorem two_by_two_bound (a b c d : ℂ) :
    Complex.normSq ((a * (c + d) + b * (c - d)) / 2) * 2 ≤
      (Complex.normSq a + Complex.normSq b) * (Complex.normSq c + Complex.normSq d) := by
  have h :
      2 * (Complex.normSq a + Complex.normSq b) * (Complex.normSq c + Complex.normSq d) -
        Complex.normSq (a * (c + d) + b * (c - d)) =
      Complex.normSq (a * conj (c - d) - b * conj (c + d)) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [Complex.normSq_div]
  norm_num [Complex.normSq_ofNat]
  linarith [Complex.normSq_nonneg (a * conj (c - d) - b * conj (c + d))]

/-- The separable score is nonnegative on the entire outcome space, including local
and joint failures. The bound holds for arbitrary wait and unnormalized product vectors. -/
theorem path_witness_noSeparableGain {c : Constants} (x : Realized c)
    (l : Layout) (r τ : ℝ) : NoSeparableGain (witness x l r τ) := by
  intro u v
  let z : Out.E := ∑ i : Outcome, (u i.1 * v i.2) • ket i
  let E := energy x l r
  let t := τ / c.hbar
  let a := fun i : Fin 2 => cis (t * (E (i, 0) - E (0, 0))) * u (some i)
  let b := fun j : Fin 2 => cis (t * E (0, j)) * v (some j)
  change 0 ≤ (ev z (witness x l r τ)).re
  have hz (i : Outcome) : z i = u i.1 * v i.2 := ket_sum_coord _ i
  have hnorm (i : Path) : Complex.normSq (z (some i.1, some i.2)) =
      Complex.normSq (a i.1) * Complex.normSq (b i.2) := by
    simp [hz, a, b, Complex.normSq_mul, normSq_cis]
  have hover :
      ⟪bellPreimage x l r τ, z⟫_ℂ =
        (a 0 * (b 0 + b 1) + a 1 * (b 0 - b 1)) / 2 := by
    rw [bellPreimage]
    simp only [sum_inner, inner_smul_left, ket, EuclideanSpace.basisFun_inner, hadamard_coeff,
      map_mul, Complex.conj_conj, Complex.conj_ofReal, hz]
    change (∑ i : Path, corrected E t i *
      ((↑((if i.1 = 1 ∧ i.2 = 1 then -1 else 1) / 2 : ℝ)) : ℂ) *
      (u (some i.1) * v (some i.2))) = _
    simp only [corrected_factor, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [a, b, E, t]
    ring
  rw [witness_eval, hover]
  simp only [hnorm, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [← mul_add, ← mul_add, ← add_mul]
  linarith [two_by_two_bound (a 0) (a 1) (b 0) (b 1)]

/-- For a fixed layout, the signed quartic term dominates its sixth-order remainder
as the positive load tends to zero. -/
theorem path_delta_eventually_neg {c : Constants} (x : Realized c) (l : Layout) {Gm : ℝ}
    (hG : 0 < Gm) (hcross : 0 < cross l)
    (h : big (𝓝[>] 0) (fun r => delta x l r + 7 * Real.pi * Gm * r^4 * cross l)
      (fun r => r^6)) : ∀ᶠ r in 𝓝[>] (0 : ℝ), delta x l r < 0 := by
  obtain ⟨B, hB, herr⟩ := h
  let a := 7 * Real.pi * Gm * cross l
  have ha : 0 < a := by dsimp [a]; positivity
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), B * r^2 < a := by
    have ho : IsOpen {r : ℝ | B * r^2 < a} :=
      isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const
    exact mem_of_superset (nhdsWithin_le_nhds (ho.mem_nhds (by simpa using ha))) fun _ hr => hr
  filter_upwards [herr, hsmall, self_mem_nhdsWithin] with r hr hs hp
  have hrp : 0 < r := hp
  have hb := (le_abs_self (delta x l r + 7 * Real.pi * Gm * r^4 * cross l)).trans
    (hr.trans_eq (by rw [abs_of_nonneg (by positivity : 0 ≤ r^6)]))
  have hlt := mul_lt_mul_of_pos_right hs (pow_pos hrp 4)
  dsimp [a] at hlt
  nlinarith only [hb, hlt]

private def passOutcome (i : Path) : Outcome := (some i.1, some i.2)

private theorem passOutcome_injective : Function.Injective passOutcome := by
  intro i j h
  exact Prod.ext (Option.some.inj (congrArg Prod.fst h))
    (Option.some.inj (congrArg Prod.snd h))

private theorem passOrthonormal :
    Orthonormal ℂ (fun i : Path => ket (passOutcome i)) :=
  (EuclideanSpace.basisFun Outcome ℂ).orthonormal.comp _ passOutcome_injective

private def bellCoeff {c : Constants} (x : Realized c) (l : Layout) (r τ : ℝ) (i : Path) : ℂ :=
  conj (corrected (energy x l r) (τ / c.hbar) i) *
    (hadamard i.1 i.2 / Real.sqrt 2 : ℝ)

private theorem bellCoeff_normSq {c : Constants} (x : Realized c)
    (l : Layout) (r τ : ℝ) (i : Path) : Complex.normSq (bellCoeff x l r τ i) = 1 / 4 := by
  simp only [bellCoeff, corrected, Complex.normSq_mul, Complex.normSq_conj, normSq_cis, one_mul,
    hadamard_coeff, Complex.normSq_ofReal]
  split <;> norm_num

private theorem bellPass_coord {c : Constants} (x : Realized c)
    (l : Layout) (r τ : ℝ) (i : Path) :
    bellPreimage x l r τ (passOutcome i) = bellCoeff x l r τ i := by
  rw [← inner_ket_left]
  exact passOrthonormal.inner_right_fintype (bellCoeff x l r τ) i

private theorem bellInner {c : Constants} (x : Realized c) (l : Layout) (r τ : ℝ) :
    ⟪bellPreimage x l r τ, bellPreimage x l r τ⟫_ℂ = 1 := by
  change ⟪∑ i, bellCoeff x l r τ i • ket (passOutcome i),
      ∑ i, bellCoeff x l r τ i • ket (passOutcome i)⟫_ℂ = _
  rw [passOrthonormal.inner_sum]
  simp only [← Complex.normSq_eq_conj_mul_self, bellCoeff_normSq, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- On the exact corrected output vector, the witness scores minus one. -/
theorem path_bell_score {c : Constants} (x : Realized c) (l : Layout) (r τ : ℝ) :
    (ev (bellPreimage x l r τ) (witness x l r τ)).re = -1 := by
  rw [witness_eval, bellInner]
  change (∑ i : Path, Complex.normSq (bellPreimage x l r τ (passOutcome i))) -
    2 * Complex.normSq 1 = _
  norm_num [bellPass_coord, bellCoeff_normSq, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- A local or joint erasure is in the kernel of the witness, including its
off-diagonal matrix entries with passed pairs. -/
theorem path_witness_scores_failure {c : Constants} (x : Realized c) (l : Layout) (r τ : ℝ)
    (y : Outcome) (hy : y.1 = none ∨ y.2 = none) : witness x l r τ (ket y) = 0 := by
  have h (i : Path) : ⟪ket (passOutcome i), ket y⟫_ℂ = 0 := by
    apply (EuclideanSpace.basisFun Outcome ℂ).inner_eq_zero
    intro hi
    rcases hy with hy | hy
    · exact Option.some_ne_none _ ((congrArg Prod.fst hi).trans hy)
    · exact Option.some_ne_none _ ((congrArg Prod.snd hi).trans hy)
  have hφ : ⟪bellPreimage x l r τ, ket y⟫_ℂ = 0 := by
    change ⟪∑ i : Path, bellCoeff x l r τ i • ket (passOutcome i), ket y⟫_ℂ = _
    simp only [sum_inner, inner_smul_left, h, mul_zero, Finset.sum_const_zero]
  simp only [witness, sub_apply, sum_apply, smul_apply, diag, mu, outer,
    InnerProductSpace.rankOne_apply, hφ, zero_smul, smul_zero, sub_zero]
  exact Finset.sum_eq_zero fun i _ => by
    change ⟪ket (passOutcome i), ket y⟫_ℂ • ket (passOutcome i) = 0
    rw [h, zero_smul]

private theorem forward_eq_conj_cis (hbar t e : ℝ) :
    forward hbar t e = conj (cis (t / hbar * e)) := by
  rw [forward, cis, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

private theorem cis_pi (a : ℝ) (ha : a = Real.pi ∨ a = -Real.pi) : cis a = -1 := by
  rcases ha with rfl | rfl
  · rw [cis, mul_comm, Complex.exp_pi_mul_I]
  · rw [cis, Complex.ofReal_neg, mul_neg, mul_comm Complex.I, Complex.exp_neg_pi_mul_I]

private theorem pathEnergy_mixed {c : Constants} (x : Realized c) (l : Layout) (r : ℝ) (i : Path) :
    energy x l r i =
      energy x l r (i.1, 0) + energy x l r (0, i.2) - energy x l r (0, 0) +
        if i.1 = 1 ∧ i.2 = 1 then delta x l r else 0 := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [delta]
  ring

/-- The output of the exact phase evolution on the uniform input equals the
Bell preimage at the wait fixed by the nonzero mixed difference. -/
theorem path_ideal_eq_bellPreimage {c : Constants} (x : Realized c) (l : Layout) (r : ℝ)
    (hδ : delta x l r ≠ 0) :
    let τ := Real.pi * c.hbar / |delta x l r|
    (1 / 2 : ℝ) • (∑ i : Path, target x l r τ i) = bellPreimage x l r τ := by
  let τ := Real.pi * c.hbar / |delta x l r|
  change (1 / 2 : ℝ) • (∑ i : Path, target x l r τ i) = bellPreimage x l r τ
  have ha : τ / c.hbar * delta x l r = Real.pi ∨
      τ / c.hbar * delta x l r = -Real.pi := by
    rcases hδ.lt_or_gt with h | h
    · right
      dsimp only [τ]
      rw [abs_of_neg h]
      field_simp [c.quantum.ne', hδ]
    · left
      dsimp only [τ]
      rw [abs_of_pos h]
      field_simp [c.quantum.ne', hδ]
  rw [Finset.smul_sum, bellPreimage]
  apply Finset.sum_congr rfl
  intro i _
  rw [target, ← IsScalarTower.algebraMap_smul ℂ, smul_smul, forward_eq_conj_cis,
    hadamard_coeff]
  change ((↑(1 / 2 : ℝ) : ℂ) * _) • ket _ = _
  congr 1
  rw [pathEnergy_mixed x l r i, mul_add, cis_add, map_mul, corrected]
  by_cases hi : i.1 = 1 ∧ i.2 = 1
  · simp only [ite_eq_left hi, cis_pi _ ha, map_neg, map_one]
    push_cast
    ring
  · simp only [ite_eq_right hi, mul_zero, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      map_one, mul_one]
    push_cast
    ring

/-- The exact ideal score at the prescribed finite wait. -/
theorem path_ideal_score {c : Constants} (x : Realized c) (l : Layout) (r : ℝ)
    (hδ : delta x l r ≠ 0) :
    let τ := Real.pi * c.hbar / |delta x l r|
    (ev ((1 / 2 : ℝ) • ∑ i : Path, target x l r τ i) (witness x l r τ)).re = -1 := by
  dsimp only
  rw [path_ideal_eq_bellPreimage x l r hδ, path_bell_score]

end QG.Scalar.Laboratory
