import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
import QG.Scalar.Geometry.Radial.Mesh.RadialStageProximity
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Fixed-stage continuity of the recentered and tapered radial datum. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal NNReal InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule units)
open Dirichlet (x_sub)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

variable {s : Schedule} {j : ℕ}

private theorem cutoff_lipschitz (S : Stage s j) : ∃ L : ℝ≥0, LipschitzWith L S.cutoff := by
  have hC := S.cutoffStep.2.1 1
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc S.edge (2 * S.edge))).exists_bound_of_continuousOn
    (hC.continuous_deriv (by decide)).continuousOn
  refine ⟨⟨max M 0, le_max_right _ _⟩, lipschitzWith_of_nnnorm_deriv_le
    (hC.differentiable (by decide)) (fun x => ?_)⟩
  change ‖deriv S.cutoff x‖ ≤ max M 0
  by_cases hx : x ∈ Icc S.edge (2 * S.edge)
  · exact (hM x hx).trans (le_max_left _ _)
  · rcases not_and_or.mp hx with hx | hx
    · have he : S.cutoff =ᶠ[𝓝 x] fun _ => 0 :=
        by
        filter_upwards [Iio_mem_nhds (lt_of_not_ge hx)] with t ht
        exact S.cutoffStep.2.2.2.1 t (mem_Iio.mp ht).le
      rw [he.deriv_eq, deriv_const, norm_zero]
      exact le_max_right _ _
    · have he : S.cutoff =ᶠ[𝓝 x] fun _ => 1 :=
        by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge hx)] with t ht
        exact S.cutoffStep.2.2.2.2 t (mem_Ioi.mp ht).le
      rw [he.deriv_eq, deriv_const, norm_zero]
      exact le_max_right _ _

/-- Near a radial scalar reference with a positive cutoff hit, the
native barycentre is uniformly small in scalar Fourier Lebesgue L². -/
theorem stage_centre_small_near_radial (S : Stage s j) {w : Amp}
    (hw : Amplitude w) (hr : radialScalar w) (y₀ : Space3)
    (hHit : 0 < weight S.probe S.cutoff w y₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ z : Amp, Amplitude z →
      lpNorm (fun k => z k sc - w k sc) 2 volume < δ →
      ‖centre S.probe S.cutoff z‖ < ε ∧
      Integrable (weight S.probe S.cutoff z) ∧
      Integrable (fun y => weight S.probe S.cutoff z y • y) ∧
      0 < normalization S.probe S.cutoff z := by
  obtain ⟨d, hd, lower, hl, R, hR, hMargin⟩ := stage_probe_margins_of_scalar_L2 S hw y₀ hHit
  obtain ⟨L, hL⟩ := cutoff_lipschitz S
  let K := closedBall (0 : Space3) R
  let P (z : Amp) := weight S.probe S.cutoff z
  let B := lpNorm (fun k => w k sc) 2 volume
  let C := ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume)^2
  let g (D : ℝ) := (L : ℝ) * (D * (2 * B + D) * C) * R *
    (volume : Measure Space3).real K / lower
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hsmall : ∀ᶠ D in 𝓝 0, g D < ε :=
    hg.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa [g] using hε))
  obtain ⟨e, he, heSmall⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  have hww : lpNorm (fun k => w k sc - w k sc) 2 volume < d := by simpa using hd
  obtain ⟨hsw, hiw, hmw, hnw⟩ := hMargin w hw hww
  have hMw : (∫ y, P w y • y) = 0 := by
    have h := S.centre_zero hr
    change -(normalization S.probe S.cutoff w)⁻¹ • (∫ y, P w y • y) = 0 at h
    exact (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (inv_ne_zero (hl.trans_le hnw).ne'))
  refine ⟨min d e, lt_min hd he, fun z hz hzδ => ?_⟩
  let D := lpNorm (fun k => z k sc - w k sc) 2 volume
  obtain ⟨hsz, hiz, hmz, hnz⟩ := hMargin z hz (hzδ.trans_le (min_le_left _ _))
  have hNz := hl.trans_le hnz
  refine ⟨?_, hiz, hmz, hNz⟩
  let F (y : Space3) := (P z y - P w y) • y
  have hF : (∫ y, F y) = ∫ y, P z y • y := by
    simp only [F, sub_smul]
    rw [integral_sub hmz hmw, hMw, sub_zero]
  have hSupp (y : Space3) (hy : y ∉ K) : F y = 0 := by
    have h₁ : P z y = 0 := by_contra fun hn => hy (hsz hn)
    have h₂ : P w y = 0 := by_contra fun hn => hy (hsw hn)
    simp [F, h₁, h₂]
  have hPower (y : Space3) : ‖P z y - P w y‖ ≤ (L : ℝ) * (D * (2 * B + D) * C) := by
    change ‖S.cutoff _ - S.cutoff _‖ ≤ _
    have h := hL.dist_le_mul (probePower S.probe (DS.translate y z))
      (probePower S.probe (DS.translate y w))
    rw [dist_eq_norm, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (stage_probePower_sub_bound S hz hw y) L.coe_nonneg)
  have hFbd (y : Space3) (hy : y ∈ K) :
      ‖F y‖ ≤ (L : ℝ) * (D * (2 * B + D) * C) * R := by
    rw [show ‖F y‖ = ‖P z y - P w y‖ * ‖y‖ from norm_smul _ _]
    have hnorm : ‖y‖ ≤ R := by simpa only [K, mem_closedBall, dist_zero_right] using hy
    exact mul_le_mul (hPower y) hnorm (norm_nonneg _) ((norm_nonneg _).trans (hPower y))
  have hM : ‖∫ y, P z y • y‖ ≤
      (L : ℝ) * (D * (2 * B + D) * C) * R * (volume : Measure Space3).real K := by
    rw [← hF, ← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp]
    exact norm_setIntegral_le_of_norm_le_const_ae measure_closedBall_lt_top
      ((ae_restrict_mem measurableSet_closedBall).mono hFbd)
  change ‖-(normalization S.probe S.cutoff z)⁻¹ • (∫ y, P z y • y)‖ < ε
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hNz)]
  have hde : D ∈ ball (0 : ℝ) e := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg]
    exact hzδ.trans_le (min_le_right _ _)
  refine lt_of_le_of_lt ?_ (heSmall D hde)
  change _ ≤ (L : ℝ) * (D * (2 * B + D) * C) * R * (volume : Measure Space3).real K / lower
  rw [div_eq_mul_inv, mul_comm _ lower⁻¹]
  exact mul_le_mul (inv_le_inv₀ hNz hl |>.mpr hnz) hM (norm_nonneg _) (inv_nonneg.mpr hl.le)

open private memLp_angularIntegral from QG.Scalar.Geometry.Radial.Mesh.RadialStageData

private theorem lpNorm_two_sq_complex {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem angularLp_integral_bound {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SigmaFinite ν] {f : Angle × X → ℂ} (hf : MemLp f 2 (solid.prod ν)) :
    let G (r : X) := ⨍ n, f (n,r) ∂solid
    MemLp G 2 ν ∧ solid.real univ * lpNorm G 2 ν ^ 2 ≤ lpNorm f 2 (solid.prod ν) ^ 2 := by
  let _ : IsFiniteMeasure solid := inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)
  let _ : NeZero solid := ⟨(volume : Measure Space3).toSphere_ne_zero⟩
  intro G
  have hG : MemLp G 2 ν := by
    simp only [G, average_eq]
    exact (memLp_angularIntegral hf).const_smul _
  have hsq : Integrable (fun p => ‖f p‖ ^ 2) (solid.prod ν) :=
    hf.integrable_norm_pow (by decide)
  have hSi : Integrable (fun r => ⨍ n, ‖f (n,r)‖ ^ 2 ∂solid) ν := by
    simp only [average_eq, smul_eq_mul]
    exact (hsq.integral_prod_right).const_mul _
  have hJ : ∀ᵐ r ∂ν, ‖G r‖ ^ 2 ≤ ⨍ n, ‖f (n,r)‖ ^ 2 ∂solid := by
    filter_upwards [hf.aestronglyMeasurable.prodMk_right, hsq.prod_left_ae] with r hm hi
    have hL : MemLp (fun n => f (n,r)) 2 solid := by
      apply (memLp_congr_norm hm.norm hm (.of_forall fun _ => norm_norm _)).mp
      exact (memLp_two_iff_integrable_sq hm.norm).mpr hi
    have hC : ConvexOn ℝ (univ : Set ℂ) (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) :=
      (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
    exact hC.map_average_le (continuous_norm.pow 2).continuousOn isClosed_univ
      (.of_forall fun _ => mem_univ _) (hL.integrable (by norm_num)) hi
  refine ⟨hG, ?_⟩
  have hmass_eq : solid.real univ = 4 * Real.pi := QG.Geometry.angular_mass
  have hmass : 0 < solid.real univ := by rw [hmass_eq]; positivity [Real.pi_pos]
  rw [lpNorm_two_sq_complex hG.aestronglyMeasurable, lpNorm_two_sq_complex hf.aestronglyMeasurable]
  calc
    _ ≤ solid.real univ * (∫ r, ⨍ n, ‖f (n,r)‖ ^ 2 ∂solid ∂ν) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae (hG.integrable_norm_pow (by decide)) hSi hJ) hmass.le
    _ = ∫ p, ‖f p‖ ^ 2 ∂solid.prod ν := by
      simp only [average_eq, smul_eq_mul, integral_const_mul, ← mul_assoc,
        mul_inv_cancel₀ hmass.ne', one_mul]
      exact (integral_prod_symm _ hsq).symm

private def sphericalMean (f : Space3 → ℂ) (k : Space3) : ℂ :=
  (∫ n : Angle, f (‖k‖ • (n : Space3)) ∂solid) / (4 * Real.pi : ℝ)

private theorem polar_sphere_L2 {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    (∀ᵐ k : Space3 ∂volume, Integrable (fun n : Angle => f (‖k‖ • (n : Space3))) solid) ∧
      lpNorm (sphericalMean f) 2 volume ≤ lpNorm f 2 volume := by
  let _ : IsFiniteMeasure solid := inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)
  let _ : NeZero solid := ⟨(volume : Measure Space3).toSphere_ne_zero⟩
  let μ : Measure Space3 := volume
  let T := homeomorphUnitSphereProd Space3
  let C : Set Space3 := {0}ᶜ
  let ν := Measure.volumeIoiPow (Module.finrank ℝ Space3 - 1)
  have hC : MeasurableSet C := (measurableSet_singleton _).compl
  have hmap : (μ.comap ((↑) : C → Space3)).map ((↑) : C → Space3) = μ :=
    (map_comap_subtype_coe hC μ).trans (restrict_compl_singleton 0)
  have hp : MeasurePreserving ((↑) : C → Space3) (μ.comap ((↑) : C → Space3)) μ :=
    ⟨measurable_subtype_coe, hmap⟩
  have hT : MeasurePreserving T (μ.comap ((↑) : C → Space3)) (solid.prod ν) :=
    μ.measurePreserving_homeomorphUnitSphereProd
  let Q : Angle × Ioi (0 : ℝ) → Space3 := ((↑) : C → Space3) ∘ T.symm
  have hQeq (p : Angle × Ioi (0 : ℝ)) : Q p = (p.2 : ℝ) • (p.1 : Space3) :=
    homeomorphUnitSphereProd_symm_apply_coe Space3 p
  have hQ : MeasurePreserving Q (solid.prod ν) μ := by
    have hInv : MeasurePreserving T.toMeasurableEquiv.symm (solid.prod ν) (μ.comap ((↑) : C → Space3)) :=
      hT.symm T.toMeasurableEquiv
    exact hp.comp hInv
  have hF := hf.comp_measurePreserving hQ
  have hsq := hF.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hA : ∀ᵐ r ∂ν, Integrable (fun n : Angle => f (r.val • (n : Space3))) solid := by
    filter_upwards [hF.aestronglyMeasurable.prodMk_right, hsq.prod_left_ae] with r hms hI
    have hm : AEStronglyMeasurable (fun n : Angle => f (r.val • (n : Space3))) solid := by
      simpa only [Function.comp_apply, hQeq] using hms
    have hInt : Integrable (fun n : Angle => ‖f (r.val • (n : Space3))‖ ^ 2) solid := by
      simpa only [Function.comp_apply, hQeq] using hI
    have hL : MemLp (fun n : Angle => f (r.val • (n : Space3))) 2 solid := by
      apply (memLp_congr_norm hm.norm hm (.of_forall fun _ => norm_norm _)).mp
      exact (memLp_two_iff_integrable_sq hm.norm).mpr hInt
    exact hL.integrable (by norm_num)
  have hProb : ∀ᵐ k : Space3 ∂μ, Integrable (fun n : Angle => f (‖k‖ • (n : Space3))) solid := by
    rw [← hmap, (MeasurableEmbedding.subtype_coe hC).ae_map_iff]
    simpa only [T, homeomorphUnitSphereProd_apply_snd_coe] using
      hT.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_snd (μ := solid)).ae hA)
  refine ⟨hProb, ?_⟩
  let G (r : Ioi (0 : ℝ)) := ⨍ n : Angle, f (r.val • (n : Space3)) ∂solid
  obtain ⟨hG, hJ⟩ := angularLp_integral_bound hF
  simp only [Function.comp_apply, hQeq] at hG hJ
  change MemLp G 2 ν at hG
  have hgf : MemLp (sphericalMean f) 2 μ := by
    change MemLp (fun k : Space3 => (∫ n : Angle, f (‖k‖ • (n : Space3)) ∂solid) /
      (4 * Real.pi : ℝ)) 2 volume
    simp only [div_eq_mul_inv]
    exact (sphericalIntegral_memLp hf).mul_const _
  have hnorm (p : Angle × Ioi (0 : ℝ)) : ‖Q p‖ = p.2.val := by
    rw [hQeq, norm_smul, mem_sphere_zero_iff_norm.mp p.1.property,
      mul_one, Real.norm_of_nonneg p.2.property.le]
  have hmass_eq : solid.real univ = 4 * Real.pi := QG.Geometry.angular_mass
  have heq : sphericalMean f ∘ Q = fun p : Angle × Ioi (0 : ℝ) => G p.2 := by
    funext p
    simp only [sphericalMean, Function.comp_apply, hnorm, G, average_eq, hmass_eq,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, div_eq_mul_inv]
    ring
  have h1 : lpNorm (f ∘ Q) 2 (solid.prod ν) = lpNorm f 2 μ :=
    congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hQ)
  have h2 : lpNorm (fun p : Angle × Ioi (0 : ℝ) => G p.2) 2 (solid.prod ν) =
      lpNorm (sphericalMean f) 2 μ := by
    rw [← heq]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hgf.aestronglyMeasurable hQ)
  refine le_of_sq_le_sq ?_ lpNorm_nonneg
  rw [← h2, ← h1]
  apply le_trans _ hJ
  rw [lpNorm_two_sq_complex (hG.comp_snd solid).aestronglyMeasurable,
    lpNorm_two_sq_complex hG.aestronglyMeasurable]
  simp only [integral_prod _ ((hG.comp_snd solid).integrable_norm_pow (by decide)),
    integral_const, smul_eq_mul, le_refl]

open private amplitude_translated scalar_L2_eq_dist scalar_L2_triangle
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

/-- At a fixed band, every Fourier norm of the tapered spherical
difference is bounded by the scalar L² difference of the inputs in
their respective native centres. -/
theorem stage_radialData_xNorm_le_centred_distance (S : Stage s j) (m : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ (z w : Amp), Amplitude z → Amplitude w →
      let u := DS.translate (-centre S.probe S.cutoff z) z
      let v := DS.translate (-centre S.probe S.cutoff w) w
      xNorm m (toEnergy units (S.radialData z) - toEnergy units (S.radialData w)) ≤
        M * lpNorm (fun k => u k sc - v k sc) 2 volume := by
  let A (k : Space3) := bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖)
  have hc : Continuous S.taper := by
    have h : Continuous (fun x => (1 : ℝ) - (1 - S.taper x)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hAc : Continuous A := (Real.continuous_sqrt.comp
    (continuous_const.add (continuous_norm.pow 2))).pow m |>.mul
      ((Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).mul (hc.comp continuous_norm))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space3) (s.band j)).exists_bound_of_continuousOn hAc.continuousOn
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hA (k : Space3) : ‖A k‖ ≤ M := by
    by_cases hk : ‖k‖ ≤ s.band j
    · exact (hB k (by simpa only [mem_closedBall, dist_zero_right])).trans (le_max_left _ _)
    · have ht : 1 - S.taper ‖k‖ = 1 := S.taperStep.2.2.2.2 _ (le_of_not_ge hk)
      have ht₀ : S.taper ‖k‖ = 0 := by linarith
      simp only [A, ht₀, mul_zero, norm_zero]
      exact hM
  have hAL : MemLp A ∞ volume := memLp_top_of_bound hAc.aestronglyMeasurable M (.of_forall hA)
  refine ⟨M, hM, fun z w hz hw => ?_⟩
  let R (q : Amp) := DS.translate (-centre S.probe S.cutoff q) q
  let F (q : Amp) (k : Space3) := A k • R q k sc
  have hF (q : Amp) (hq : Amplitude q) : MemLp (F q) 2 volume :=
    hAL.smul ((amplitude_translated hq _).1 sc)
  have hn (k : Space3) (n : Angle) : ‖‖k‖ • (n : Space3)‖ = ‖k‖ := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  have he (q : Amp) (k : Space3) : xWeight m (toEnergy units (S.radialData q)) k sc =
      sphericalMean (F q) k := by
    change bracket k ^ m • (Real.sqrt (units.hbar * ‖k‖) •
      ((∫ n : Angle, S.taper ‖‖k‖ • (n : Space3)‖ • R q (‖k‖ • (n : Space3)) sc ∂solid) /
        (4 * Real.pi : ℝ))) = _
    simp only [sphericalMean, F, A, bracket, hn, mul_smul, integral_smul]
    simp [Complex.real_smul, div_eq_mul_inv, mul_assoc]
  let Y := xWeight m (toEnergy units (S.radialData z) - toEnergy units (S.radialData w))
  have hY : Amplitude Y := x_sub (stage_radialData_smoothEnergy S hz m)
    (stage_radialData_smoothEnergy S hw m)
  have hs : scalar Y = Y := by
    funext k c
    rcases c with c | ⟨⟩
    · change (0 : ℂ) = bracket k ^ m •
        (Real.sqrt (units.hbar * ‖k‖) • (0 : ℂ) - Real.sqrt (units.hbar * ‖k‖) • (0 : ℂ))
      simp
    · rfl
  change normAmp Y ≤ _
  rw [← hs, normAmp_scalar_eq_lpNorm hY]
  have hEq : (fun k => Y k sc) =ᵐ[volume] sphericalMean (F z - F w) := by
    filter_upwards [(polar_sphere_L2 (hF z hz)).1, (polar_sphere_L2 (hF w hw)).1] with k hzi hwi
    have hL : Y k sc = xWeight m (toEnergy units (S.radialData z)) k sc -
      xWeight m (toEnergy units (S.radialData w)) k sc := by
      simp only [Y, xWeight, weightedAmp, Pi.smul_apply, Pi.sub_apply, smul_sub]
    rw [hL, he, he, sphericalMean, sphericalMean, sphericalMean, ← sub_div]
    simp only [Pi.sub_apply, integral_sub hzi hwi]
  have hLpEq : lpNorm (fun k => Y k sc) 2 volume =
      lpNorm (sphericalMean (F z - F w)) 2 volume :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae hEq)
  rw [hLpEq]
  refine (polar_sphere_L2 ((hF z hz).sub (hF w hw))).2.trans ?_
  let D (k : Space3) := R z k sc - R w k sc
  have hD : MemLp D 2 volume := ((amplitude_translated hz _).1 sc).sub ((amplitude_translated hw _).1 sc)
  refine (lpNorm_mono_real (hD.norm.const_mul M) (fun k => ?_)).trans_eq ?_
  · change ‖A k • R z k sc - A k • R w k sc‖ ≤ M * ‖D k‖
    rw [← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (hA k) (norm_nonneg _)
  · change lpNorm (M • fun k => ‖D k‖) 2 volume = M * lpNorm D 2 volume
    rw [lpNorm_const_smul, lpNorm_norm hD.aestronglyMeasurable]
    simp [Real.nnnorm_of_nonneg hM]

/-- The actual recentered, tapered, spherical amplitude is close in any
prescribed Fourier energy norm to the corresponding datum of a centred
radial reference when their scalar L² distance is small. -/
theorem stage_radialData_xNorm_small_near_radial (S : Stage s j) (m : ℕ) {w : Amp}
    (hw : Amplitude w) (hr : radialScalar w) (y₀ : Space3)
    (hHit : 0 < weight S.probe S.cutoff w y₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ z : Amp, Amplitude z →
      lpNorm (fun k => z k sc - w k sc) 2 volume < δ →
      xNorm m (toEnergy units (S.radialData z) - toEnergy units (S.radialData w)) < ε ∧
      Integrable (weight S.probe S.cutoff z) ∧
      Integrable (fun y => weight S.probe S.cutoff z y • y) ∧
      0 < normalization S.probe S.cutoff z := by
  obtain ⟨M, hM, hBand⟩ := stage_radialData_xNorm_le_centred_distance S m
  let b := ε / (2 * (M + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  let f (a : Space3) := ampLp (scalar (DS.translate (-a) w))
  have hfc : Continuous f := by
    simp only [f, scalar_translate]
    exact (ampLp_translate_continuous (amplitude_scalar_part hw)).comp continuous_neg
  have hsmall : ∀ᶠ a in 𝓝 (0 : Space3), dist (f a) (f 0) < b :=
    by
      have hC : Continuous (fun a => dist (f a) (f 0)) :=
        continuous_dist.comp (hfc.prodMk continuous_const)
      exact hC.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa only [dist_self] using hb))
  obtain ⟨ρ, hρ, hDist⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  obtain ⟨δ, hδ, hCentre⟩ := stage_centre_small_near_radial S hw hr y₀ hHit ρ hρ
  refine ⟨min δ b, lt_min hδ hb, fun z hz hzd => ?_⟩
  obtain ⟨ha, hInt, hMoment, hNorm⟩ := hCentre z hz (hzd.trans_le (min_le_left _ _))
  let a := centre S.probe S.cutoff z
  let u := DS.translate (-a) z
  let v := DS.translate (-a) w
  have hzero : DS.translate (0 : Space3) w = w := by
    funext k i
    simp [DS.translate, cis]
  have hDistz : lpNorm (fun k => u k sc - v k sc) 2 volume < b := by
    rw [scalar_L2_distance_translate hz hw]
    exact hzd.trans_le (min_le_right _ _)
  have hDistw : lpNorm (fun k => v k sc - w k sc) 2 volume < b := by
    have h := hDist a (by rwa [mem_ball, dist_zero_right])
    simpa only [f, neg_zero, hzero,
      scalar_L2_eq_dist (amplitude_translated hw (-a)) hw] using h
  have hSum := (scalar_L2_triangle (amplitude_translated hz (-a))
    (amplitude_translated hw (-a)) hw).trans_lt (add_lt_add hDistz hDistw)
  have hband := hBand z w hz hw
  simp only [S.centre_zero hr, neg_zero, hzero] at hband
  refine ⟨hband.trans_lt ?_, hInt, hMoment, hNorm⟩
  calc
    _ ≤ M * (b + b) := mul_le_mul_of_nonneg_left hSum.le hM
    _ < ε := by
      have heq : (M + 1) * (b + b) = ε := by
        dsimp [b]
        field_simp
        ring
      linarith

/-- An unknown physical displacement does not affect the overlap
estimate after recentering, provided the input is scalar L²-close to
the corresponding translate of the radial reference. -/
theorem stage_radialData_xNorm_small_near_placed_translate (S : Stage s j) (m : ℕ)
    {w : Amp} (hw : Amplitude w) (hr : radialScalar w) (y₀ : Space3)
    (hHit : 0 < weight S.probe S.cutoff w y₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (z : Amp) (a : Space3), Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a w k sc) 2 volume < δ →
      xNorm m (toEnergy units (S.radialData z) - toEnergy units (S.radialData w)) < ε := by
  obtain ⟨δ, hδ, hnear⟩ := stage_radialData_xNorm_small_near_radial S m hw hr y₀ hHit ε hε
  refine ⟨δ, hδ, fun z a hz hd => ?_⟩
  let u := DS.translate (-a) z
  have hzero (v : Amp) : DS.translate (0 : Space3) v = v := by
    funext k i
    simp [DS.translate, cis]
  have he : DS.translate (-a) (DS.translate a w) = w := by
    rw [QG.Canonical.BH.FractionSymbol.translate_add, neg_add_cancel, hzero]
  have hdist : lpNorm (fun k => u k sc - w k sc) 2 volume < δ := by
    rw [← he, scalar_L2_distance_translate hz (amplitude_translated hw a)]
    exact hd
  obtain ⟨hU, hInt, hMoment, hNorm⟩ := hnear u (amplitude_translated hz (-a)) hdist
  have hz' : DS.translate a u = z := by
    change DS.translate a (DS.translate (-a) z) = z
    rw [QG.Canonical.BH.FractionSymbol.translate_add, add_neg_cancel, hzero]
  have hRad := stage_radialData_translate S u a hInt hMoment hNorm.ne'
  rw [hz'] at hRad
  simpa only [hRad] using hU

/-- A chosen band with one extra weighted Fourier order supplies exact
chart overlap on a scalar-L² neighbourhood of all translations of a
radial reference. The scalar-L² radius may depend on the fixed stage. -/
theorem stage_radialData_chart_overlap_near_placed_translate (S : Stage s j) (m : ℕ)
    {w : Amp} (hw : Amplitude w) (hr : radialScalar w) (y₀ : Space3)
    (hHit : 0 < weight S.probe S.cutoff w y₀)
    (hFourier : X (m + 1) (toEnergy units (scalar w))) {d : ℝ}
    (hBand : 2 / s.band j * xNorm (m + 1) (toEnergy units (scalar w)) < d) :
    ∃ δ > (0 : ℝ), ∀ (z : Amp) (a : Space3), Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a w k sc) 2 volume < δ →
      SmoothEnergy (toEnergy units (S.radialData z)) ∧
      xNorm m (toEnergy units (S.radialData z) - toEnergy units (scalar w)) < d := by
  let E := 2 / s.band j * xNorm (m + 1) (toEnergy units (scalar w))
  obtain ⟨δ, hδ, hnear⟩ := stage_radialData_xNorm_small_near_placed_translate S m hw hr y₀ hHit
    (d - E) (sub_pos.mpr hBand)
  obtain ⟨hTaperX, hTaper⟩ := stage_radialData_xNorm_error S hr hFourier
  refine ⟨δ, hδ, fun z a hz ha => ⟨stage_radialData_smoothEnergy S hz, ?_⟩⟩
  let u := toEnergy units (S.radialData z)
  let v := toEnergy units (S.radialData w)
  let b := toEnergy units (scalar w)
  have he : u - b = (u - v) + (v - b) := by abel
  change xNorm m (u - b) < d
  rw [he]
  have hUV := x_sub (stage_radialData_smoothEnergy S hz m) (stage_radialData_smoothEnergy S hw m)
  have hTriangle := xNorm_add_le hUV hTaperX
  have hnear' : xNorm m (u - v) < d - E := hnear z a hz ha
  have ht : xNorm m (v - b) ≤ E := hTaper
  linarith

end QG.Scalar.Geometry
