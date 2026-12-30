import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularOpeningNormalization
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularCartesianCutJets

/-! Uniform shape and inverse half-density derivatives on the actual stored support. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Canonical.BindingRanges
open QG.ScalarModel.BH hiding count
open scoped Classical ContDiff Topology

namespace QG.Scalar.Microscopic.StoredAngularHalfDensityJets

open StoredPartnerColumns (count)
open StoredPartnerRegularity StoredPolygonCoordinates StoredPartnerGeometry
open StoredAngularFrameDerivatives (shape_smul)
open private coreRaw_support cut_raw_subset cutCoefficient leg leg_diff angularGate_smooth
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularUniformCut
open private amplitude radius_smul slope_smul regular_smul from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularNormalization
open private labels labels_smul from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularCartesianCutJets
open private regular_nhds from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerRegularity
open private numerator from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerHalfDensity

variable {n : ℕ} {c : Constants} {odd : Bool}

private def scaledRegular (c : Constants) (n : ℕ) : Set (Shell n) :=
  Metric.closedBall 0 2 ∩ {u | ‖Body.momentum c u‖ ≤ c.length/64} ∩
    ⋂ j, {u | 1/14 ≤ ‖u j‖}

private theorem scaledRegular_compact (c : Constants) (n : ℕ) : IsCompact (scaledRegular c n) :=
  ((isCompact_closedBall _ _).inter_right
    (isClosed_le (contDiff_momentum c).continuous.norm continuous_const)).inter_right
    (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j).norm)

private theorem scaledRegular_regular (hn : 0 < n) {u : Shell n} (hu : u ∈ scaledRegular c n) :
    Regular c u := by
  apply regular_of_momentum c hn
  intro j
  have hN : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hp := (div_le_self (norm_nonneg (Body.momentum c u)) hN).trans hu.1.2
  have hleg : (1/14:ℝ) ≤ ‖u j‖ := mem_iInter.mp hu.2 j
  exact hp.trans_lt ((by linarith only [length_pos c] :
    c.length/64 < c.length*(1/14)).trans_le (mul_le_mul_of_nonneg_left hleg (length_pos c).le))

private theorem support_scaledRegular (c : Constants) (odd : Bool) {e δ : ℝ}
    (he : 0 < e) (hδ : 0 < δ) (hsmall : δ ≤ e/(64*count odd)) {k : Shell (count odd)}
    (hk : k ∈ tsupport (numerator c (cutCoefficient e odd hδ))) :
    (e/c.length)⁻¹ • k ∈ scaledRegular c (count odd) := by
  let a := e/c.length
  let u : Shell (count odd) := a⁻¹ • k
  have ha : 0 < a := div_pos he (length_pos c)
  have hku : a • u = k := by simp [u, smul_smul, mul_inv_cancel₀ ha.ne']
  obtain ⟨hlegs, _, hp⟩ := coreRaw_support he hsmall (cut_raw_subset hδ hk)
  have hN : (1 : ℝ) ≤ count odd := by cases odd <;> norm_num [count]
  have hN' : (count odd : ℝ) ≤ 7 := by cases odd <;> norm_num [count]
  have hNp : 0 < (count odd : ℝ) := zero_lt_one.trans_le hN
  have hsmall' : δ ≤ e/64 := by
    have h := hsmall.trans (div_le_div_of_nonneg_left he.le
      (show (0:ℝ) < 64 by norm_num) (show (64:ℝ) ≤ 64*count odd by linarith))
    exact h
  have hfreq (j : Fin (count odd)) : frequency c (k j) = e * ‖u j‖ := by
    rw [← hku, frequency, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    dsimp [a]
    field_simp [(length_pos c).ne']
  refine ⟨⟨?_, ?_⟩, mem_iInter.mpr ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro j
    have hf := (abs_le.mp (hlegs j)).2
    rw [hfreq] at hf
    have hE := div_le_self he.le hN
    by_contra! hj
    have hh := mul_lt_mul_of_pos_left hj he
    linarith only [hf, hE, hh, he]
  · have hP : Body.momentum c k = a • Body.momentum c u := by
      rw [← hku]
      exact congrArg Prod.fst (labels_smul c ha u)
    rw [hP, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hp
    change ‖Body.momentum c u‖ ≤ c.length/64
    apply le_of_mul_le_mul_left ?_ ha
    exact (hp.trans hsmall').trans_eq (by dsimp [a]; field_simp [(length_pos c).ne'])
  · intro j
    change (1/14:ℝ) ≤ ‖u j‖
    have hf := (abs_le.mp (hlegs j)).1
    rw [hfreq] at hf
    have hE := div_le_div_of_nonneg_left he.le hNp hN'
    by_contra! hj
    have hh := mul_lt_mul_of_pos_left hj he
    linarith only [hf, hE, hh]

/-- Pull a fixed shape amplitude with the actual Cartesian half-density. -/
def shapePull (c : Constants) (A : Shell n → ℂ) (k : Shell n) : ℂ :=
  pull c (fun _ _ y => A y) k

theorem shapePull_contDiffAt {A : Shell n → ℂ} (hn : 0 < n) (hA : ContDiff ℝ ∞ A)
    {u : Shell n} (hu : Regular c u) : ContDiffAt ℝ ∞ (shapePull c A) u := by
  have hS : ContDiffAt ℝ ∞ (fun k => A (shape k)) u :=
    hA.contDiffAt.comp u (shape_contDiffAt hu.2.1 hu.2.2.1.ne')
  have hinv := (halfDensity_contDiffAt hn hu).inv (halfDensity_pos hn hu).ne'
  have hh : ContDiffAt ℝ ∞ (fun k => (↑((EmissionProfile.halfDensity c k)⁻¹) : ℂ)) u :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp u hinv
  change ContDiffAt ℝ ∞ (fun k => A (shape k) / (↑(EmissionProfile.halfDensity c k) : ℂ)) u
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
  exact hS.mul hh

private theorem shapePull_smul {A : Shell n → ℂ} (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    {u : Shell n} (hu : Regular c u) :
    shapePull c A (a • u) = (Real.sqrt (a^(3*n-4)))⁻¹ • shapePull c A u := by
  have hh : EmissionProfile.halfDensity c (a • u) =
      Real.sqrt (a^(3*n-4)) * EmissionProfile.halfDensity c u := by
    rw [halfDensity_eq hn (regular_smul ha hu), halfDensity_eq hn hu, radius_smul ha, slope_smul ha,
      mul_pow, mul_div_assoc, Real.sqrt_mul (pow_nonneg ha.le _)]
  simp only [shapePull, pull, shape_smul ha, hh, Complex.ofReal_mul, Complex.real_smul,
    Complex.ofReal_inv, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem pullback_scale {g : Shell n → ℂ} {a : ℝ} (ha : 0 < a) (q : ℕ) (u : Shell n) :
    iteratedFDeriv ℝ q g (a • u) =
      (a⁻¹)^q • iteratedFDeriv ℝ q (fun v => g (a • v)) u := by
  let T : Shell n ≃L[ℝ] Shell n := (LinearEquiv.smulOfNeZero ℝ (Shell n) a⁻¹ (inv_ne_zero ha.ne')).toContinuousLinearEquiv
  let f : Shell n → ℂ := fun v => g (a • v)
  have hT (z : Shell n) : T z = a⁻¹ • z := rfl
  have hfun : f ∘ T = g := by
    funext z
    simp [f, hT, smul_smul, mul_inv_cancel₀ ha.ne']
  have h := T.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := a • u) (mem_univ _) q
  simp only [hfun, preimage_univ, iteratedFDerivWithin_univ, hT, smul_smul,
    inv_mul_cancel₀ ha.ne', one_smul] at h
  rw [h]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, hT, smul_apply]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, f]

private theorem shapePull_jet_scale {A : Shell n → ℂ} (hn : 0 < n) (hA : ContDiff ℝ ∞ A)
    {a : ℝ} (ha : 0 < a) (q : ℕ) {u : Shell n} (hu : Regular c u) :
    iteratedFDeriv ℝ q (shapePull c A) (a • u) =
      (a⁻¹)^q • ((Real.sqrt (a^(3*n-4)))⁻¹ • iteratedFDeriv ℝ q (shapePull c A) u) := by
  have h : (fun v => shapePull c A (a • v)) =ᶠ[𝓝 u]
      (fun v => (Real.sqrt (a^(3*n-4)))⁻¹ • shapePull c A v) :=
    (regular_nhds hu).mono fun _ hv => shapePull_smul hn ha hv
  rw [pullback_scale ha, (h.iteratedFDeriv (𝕜 := ℝ) q).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' ((shapePull_contDiffAt hn hA hu).of_le (by simp))]

/-- The scaled bound applies to the true inverse half-density itself by
taking the shape amplitude to be one. -/
theorem shapePull_derivative_bound (c : Constants) (odd : Bool) (q : ℕ)
    (A : Shell (count odd) → ℂ) (hA : ContDiff ℝ ∞ A) :
    ∃ K ≥ (0 : ℝ), ∀ {e δ : ℝ}, 0 < e → ∀ (hδ : 0 < δ),
      δ ≤ e/(64*count odd) → ∀ k ∈ tsupport (numerator c (cutCoefficient e odd hδ)),
      ‖iteratedFDeriv ℝ q (shapePull c A) k‖ ≤
        K * (Real.sqrt ((e/c.length)^(3*count odd-4)))⁻¹ * ((e/c.length)⁻¹)^q := by
  have hn : 0 < count odd := by cases odd <;> decide
  have hcont : ContinuousOn (iteratedFDeriv ℝ q (shapePull c A)) (scaledRegular c (count odd)) :=
    fun u hu => ((shapePull_contDiffAt hn hA (scaledRegular_regular hn hu)).continuousAt_iteratedFDeriv
      (k := q) (by simp)).continuousWithinAt
  obtain ⟨K, hK⟩ := (scaledRegular_compact c (count odd)).exists_bound_of_continuousOn hcont
  refine ⟨max 0 K, le_max_left _ _, ?_⟩
  intro e δ he hδ hsmall k hk
  let a := e/c.length
  let u : Shell (count odd) := a⁻¹ • k
  have ha : 0 < a := div_pos he (length_pos c)
  have hku : a • u = k := by simp [u, smul_smul, mul_inv_cancel₀ ha.ne']
  have hu : u ∈ scaledRegular c (count odd) := support_scaledRegular c odd he hδ hsmall hk
  have hq := (hK u hu).trans (le_max_right 0 K)
  rw [← hku, shapePull_jet_scale hn hA ha q (scaledRegular_regular hn hu), norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _),
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc
    _ ≤ a⁻¹^q * ((Real.sqrt (a^(3*count odd-4)))⁻¹ * max 0 K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity)
    _ = _ := by ring

theorem amplitude_smooth (odd : Bool) : ContDiff ℝ ∞ (amplitude odd) := by
  have hf : ContDiff ℝ ∞ (fun y : Shell (count odd) => ∏ j, leg odd (y j)) :=
    contDiff_prod fun j _ => (leg_diff odd).comp (contDiff_apply ℝ Space3 j)
  exact (Complex.ofRealCLM.contDiff.comp hf).mul (angularGate_smooth odd)

theorem original_shape_derivative_bound (c : Constants) (odd : Bool) (q : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {e δ : ℝ}, 0 < e → ∀ (hδ : 0 < δ),
      δ ≤ e/(64*count odd) → ∀ k ∈ tsupport (numerator c (cutCoefficient e odd hδ)),
      ‖iteratedFDeriv ℝ q (shapePull c (amplitude odd)) k‖ ≤
        K * (Real.sqrt ((e/c.length)^(3*count odd-4)))⁻¹ * ((e/c.length)⁻¹)^q :=
  shapePull_derivative_bound c odd q (amplitude odd) (amplitude_smooth odd)

end QG.Scalar.Microscopic.StoredAngularHalfDensityJets
