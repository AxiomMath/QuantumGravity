import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularJetBounds
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosine
import QG.Scalar.BlackHoles.Records.Outgoing.SolidAngleModes

/-! Solid-angle pointwise control of the canonical angular cutoff. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Evaporation.TerminalAngularSupNorm

open TerminalAngularTranslation TerminalAngularJetBounds TerminalCauchySymbolBounds
open TerminalOuterLocalization (direction direction_norm)
open TerminalOuterSymbolBudget (directionalJet)

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem unit_norm (k : Angle) : ‖k.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp k.property

private theorem unit_ne_zero (k : Angle) : k.val ≠ 0 :=
  norm_ne_zero_iff.mp ((unit_norm k).trans_ne one_ne_zero)

private theorem extension_at_angle (f : Angle → ℂ) (k : Angle) :
    angularExtension f k.val = f k := by
  simp [angularExtension, direction, unit_ne_zero k, unit_norm k]

private theorem angularDegree_continuous {d : ℕ} {f : Angle → ℂ} (hf : AngularDegree d f) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro k
  have h := (angularExtension_smooth hf (unit_ne_zero k)).continuousAt.comp
    (continuous_subtype_val.continuousAt (x := k))
  simpa only [Function.comp_def, extension_at_angle] using h

private theorem extension_homogeneous (f : Angle → ℂ) :
    Homogeneous 0 (angularExtension f) := by
  intro r hr k hk
  have hn := norm_pos_iff.mpr hk
  have hdir : direction (r • k) = direction k := by
    rw [direction, direction, norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
    congr 1
    field_simp
  simp only [angularExtension, dite_eq_right hk, dite_eq_right (smul_ne_zero hr.ne' hk),
    Real.rpow_zero, one_smul, hdir]

private theorem derivative_bound {d : ℕ} {f : Angle → ℂ} (hf : AngularDegree d f)
    {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ u k : Space3, ‖u‖ = 1 → ‖k‖ = 1 →
      ‖directionalJet u 1 (angularExtension f) k‖ ≤ B)
    {k : Space3} (hk : k ≠ 0) :
    ‖fderiv ℝ (angularExtension f) k‖ ≤ B / ‖k‖ := by
  have hkpos := norm_pos_iff.mpr hk
  let w := direction k
  have hw : ‖w‖ = 1 := direction_norm hk
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hkw : ‖k‖ • w = k := by simp [w, direction, smul_smul, hkpos.ne']
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hB hkpos.le)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hvpos := norm_pos_iff.mpr hv
  let u := direction v
  have huv : ‖v‖ • u = v := by simp [u, direction, smul_smul, hvpos.ne']
  have hs := homogeneous_jet 0 (fun _ h => angularExtension_smooth hf h)
    (extension_homogeneous f) hkpos hw₀ u 1
  rw [hkw] at hs
  change fderiv ℝ (angularExtension f) k u =
    (‖k‖ ^ ((0 : ℝ) - (↑(1 : ℕ) : ℝ))) • fderiv ℝ (angularExtension f) w u at hs
  rw [← huv, map_smul, norm_smul, Real.norm_of_nonneg hvpos.le, hs,
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hkpos.le _)]
  norm_num only [Nat.cast_one, zero_sub, Real.rpow_neg_one]
  calc
    _ ≤ ‖v‖ * (‖k‖⁻¹ * B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hu u w (direction_norm hv) hw) (by positivity)) hvpos.le
    _ = _ := by
      rw [norm_smul, Real.norm_of_nonneg hvpos.le, direction_norm hv, mul_one, div_eq_mul_inv]
      ring

private theorem chord_difference_le {d : ℕ} {f : Angle → ℂ} (hf : AngularDegree d f)
    {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ u k : Space3, ‖u‖ = 1 → ‖k‖ = 1 →
      ‖directionalJet u 1 (angularExtension f) k‖ ≤ B)
    {x y : Angle} (hxy : dist x y < 1 / 2) :
    ‖f y - f x‖ ≤ 2 * B * dist x y := by
  let S := ball x.val (1 / 2 : ℝ)
  have hs (z : Space3) (hz : z ∈ S) : 1 / 2 < ‖z‖ := by
    have hnear : ‖x.val - z‖ < 1 / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact mem_ball.mp hz
    have h := norm_add_le (x.val - z) z
    rw [sub_add_cancel, unit_norm x] at h
    linarith
  have hne (z : Space3) (hz : z ∈ S) : z ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [hs z hz])
  have he := (convex_ball x.val (1 / 2 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (f := angularExtension f) (C := 2 * B)
    (fun z hz => (angularExtension_smooth hf (hne z hz)).differentiableAt (by simp))
    (fun z hz => (derivative_bound hf hB hu (hne z hz)).trans
      ((div_le_iff₀ (by linarith [hs z hz])).mpr (by nlinarith [hs z hz])))
    (mem_ball_self (by norm_num)) (show y.val ∈ S from mem_ball.mpr (by
      rw [dist_comm]
      exact hxy))
  rw [extension_at_angle, extension_at_angle] at he
  rw [dist_comm x y, Subtype.dist_eq, dist_eq_norm]
  exact he

/-- The canonical solid-angle mass of a small chord ball, from the checked
positive-cosine cap formula. -/
theorem solid_chordBall_real (x : Angle) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    solid.real (ball x r) = Real.pi * r ^ 2 := by
  let b := 1 - r ^ 2 / 2
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; nlinarith [sq_pos_of_pos hr]
  have he : ball x r = {y : Angle | b < ⟪x.val, y.val⟫_ℝ} := by
    ext y
    rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hr.le, Subtype.dist_eq, dist_eq_norm,
      norm_sub_sq_real, unit_norm, unit_norm, real_inner_comm]
    change 1 ^ 2 - 2 * ⟪x.val, y.val⟫_ℝ + 1 ^ 2 < r ^ 2 ↔ b < ⟪x.val, y.val⟫_ℝ
    dsimp [b]
    constructor <;> intro h <;> linarith
  have hcap := congrArg ENNReal.toReal (QG.Scalar.Scattering.phaseTwo_cosineCap x hb hb1)
  rw [← he, phaseTwo, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hcap
  change (32 * Real.pi ^ 2)⁻¹ * solid.real (ball x r) = (1 - b) / (16 * Real.pi) at hcap
  calc
    solid.real (ball x r) = (32 * Real.pi ^ 2) * ((32 * Real.pi ^ 2)⁻¹ * solid.real (ball x r)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (32 * Real.pi ^ 2 : ℝ) ≠ 0), one_mul]
    _ = Real.pi * r ^ 2 := by rw [hcap]; dsimp [b]; field_simp; ring

/-- The L² size on the physical solid-angle measure. -/
def solidL2Norm {E : Type*} [Norm E] (f : Angle → E) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂solid)

theorem solidL2Norm_eq_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : Angle → E} (hf : MemLp f 2 solid) : solidL2Norm f = ‖hf.toLp f‖ := by
  unfold solidL2Norm
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f))]
  congr 1
  let F := hf.toLp f
  change _ = ‖F‖ ^ 2
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) F F)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hx]

private theorem angularDegree_memLp {d : ℕ} {f : Angle → ℂ} (hf : AngularDegree d f) :
    MemLp f 2 solid :=
  (angularDegree_continuous hf).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- One fixed quadratic degree loss controls every evaluation of a scalar
angular polynomial by its canonical solid-angle L² norm. -/
theorem angularDegree_pointwise_le :
    ∃ C ≥ 0, ∀ {d : ℕ} {f : Angle → ℂ}, AngularDegree d f →
      ∀ x : Angle, ‖f x‖ ≤ C * ((d : ℝ) + 1) ^ 2 * solidL2Norm f := by
  obtain ⟨C, hC, hjet⟩ := angularDegree_jet_le 1
  refine ⟨8 * (C + 1), by positivity, ?_⟩
  intro d f hf x
  have hfc := angularDegree_continuous hf
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
    hfc.norm.continuousOn
  let M := ‖f z‖
  have hM : ∀ w : Angle, ‖f w‖ ≤ M := fun w => hz (mem_univ w)
  have hM₀ : 0 ≤ M := norm_nonneg _
  let D := (d : ℝ) + 1
  let B := C * M * D ^ 2
  let W := 4 * (C + 1) * D ^ 2
  let r := W⁻¹
  have hD : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg d)
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hW : 4 ≤ W := by
    dsimp [W]
    calc
      4 ≤ 4 * (C + 1) := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hD2
  have hW₀ : 0 < W := by linarith
  have hr : 0 < r := inv_pos.mpr hW₀
  have hrh : r < 1 / 2 := by
    change W⁻¹ < _
    rw [inv_eq_one_div, div_lt_iff₀ hW₀]
    linarith
  have hr1 : r ≤ 1 := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hderiv : ∀ u k : Space3, ‖u‖ = 1 → ‖k‖ = 1 →
      ‖directionalJet u 1 (angularExtension f) k‖ ≤ B :=
    fun u k hu hk => hjet hf hM u k hu hk
  have hBr : 2 * B * r ≤ M / 2 := by
    change 2 * B * W⁻¹ ≤ _
    rw [← div_eq_mul_inv, div_le_iff₀ hW₀]
    dsimp [B, W]
    nlinarith only [mul_nonneg hM₀ (sq_nonneg D)]
  have hcap (y : Angle) (hy : y ∈ ball z r) : M / 2 ≤ ‖f y‖ := by
    have hdy : dist z y < r := by rw [dist_comm]; exact mem_ball.mp hy
    have hdiff := chord_difference_le hf hB hderiv (hdy.trans hrh)
    have h := norm_le_norm_add_norm_sub' (f z) (f y)
    change M ≤ _ at h
    have hs : ‖f z - f y‖ ≤ M / 2 := by
      rw [norm_sub_rev]
      exact (hdiff.trans (mul_le_mul_of_nonneg_left hdy.le (by positivity))).trans hBr
    linarith
  have hfi : Integrable (fun y => ‖f y‖ ^ 2) solid :=
    (memLp_two_iff_integrable_sq_norm hfc.aestronglyMeasurable).mp (angularDegree_memLp hf)
  have hlo : (∫ _ in ball z r, (M / 2) ^ 2 ∂solid) ≤ ∫ y in ball z r, ‖f y‖ ^ 2 ∂solid :=
    integral_mono_ae (integrable_const _) hfi.integrableOn
      (ae_restrict_of_forall_mem measurableSet_ball
        (fun y hy => pow_le_pow_left₀ (by positivity) (hcap y hy) 2))
  rw [setIntegral_const, solid_chordBall_real z hr hr1, smul_eq_mul] at hlo
  have hpow : (M / 2 * r) ^ 2 ≤ (solidL2Norm f) ^ 2 := by
    rw [solidL2Norm, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
    calc
      _ = r ^ 2 * (M / 2) ^ 2 := by ring
      _ ≤ Real.pi * r ^ 2 * (M / 2) ^ 2 := by
        have hp : 1 ≤ Real.pi := (by linarith [Real.pi_gt_three])
        nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg (sq_nonneg r) (sq_nonneg (M/2)))]
      _ ≤ _ := hlo.trans (setIntegral_le_integral hfi (ae_of_all _ fun _ => sq_nonneg _))
  have hsize := (sq_le_sq₀ (by positivity : 0 ≤ M / 2 * r) (Real.sqrt_nonneg _)).mp hpow
  change M / 2 * W⁻¹ ≤ solidL2Norm f at hsize
  rw [← div_eq_mul_inv, div_le_iff₀ hW₀] at hsize
  refine (hM x).trans ?_
  dsimp [W] at hsize
  linarith


/-- The scalar and TT components are packed with the same Euclidean
component norm as the radial half-density. -/
def packedAngular (f : Angle → Fibre) (x : Angle) : EuclideanSpace ℂ Component :=
  WithLp.toLp 2 (f x)

theorem packedAngular_memLp {d : ℕ} {f : Angle → Fibre}
    (hf : ∀ a : Component, AngularDegree d (fun x => f x a)) :
    MemLp (packedAngular f) 2 solid := by
  have h : Continuous (packedAngular f) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => angularDegree_continuous (hf a))
  exact h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem component_solidL2Norm_le {d : ℕ} {f : Angle → Fibre}
    (hf : ∀ a : Component, AngularDegree d (fun x => f x a)) (a : Component) :
    solidL2Norm (fun x => f x a) ≤ solidL2Norm (packedAngular f) := by
  have hpack := packedAngular_memLp hf
  have hc := angularDegree_memLp (hf a)
  apply Real.sqrt_le_sqrt
  exact integral_mono (hc.integrable_norm_pow (by decide)) (hpack.integrable_norm_pow (by decide))
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (packedAngular f x) a) 2)

private theorem scalarTensorCut_angularDegree {d : ℕ} {g t : Angle → Fibre}
    (hg : g ∈ scalarModeCutSpan d) (ht : t ∈ tensorCutSpan d) (a : Component) :
    AngularDegree (d + 2) (fun x => (g + t) x a) := by
  obtain ⟨P, hP, hp⟩ := scalarModeCutSpan_angularDegree hg a
  obtain ⟨Q, hQ, hq⟩ := tensorCutSpan_angularDegree ht a
  exact ⟨P + Q, (MvPolynomial.totalDegree_add P Q).trans
    (max_le (hP.trans (Nat.le_add_right _ _)) hQ), fun x => by
      simp [evaluate, ← hp x, ← hq x]⟩

/-- A single constant works for all Cartesian components of the installed
scalar plus TT bank, with the L² norm of their actual sum. -/
theorem canonicalCut_pointwise_le :
    ∃ C ≥ 0, ∀ {d : ℕ} {g t : Angle → Fibre},
      g ∈ scalarModeCutSpan d → t ∈ tensorCutSpan d →
      ∀ x : Angle, ∀ a : Component,
        ‖(g + t) x a‖ ≤ C * ((d : ℝ) + 3) ^ 2 * solidL2Norm (packedAngular (g + t)) := by
  obtain ⟨C, hC, h⟩ := angularDegree_pointwise_le
  refine ⟨C, hC, ?_⟩
  intro d g t hg ht x a
  have hf := scalarTensorCut_angularDegree hg ht
  calc
    _ ≤ C * (((d + 2 : ℕ) : ℝ) + 1) ^ 2 * solidL2Norm (fun y => (g + t) y a) :=
      h (hf a) x
    _ ≤ C * ((d : ℝ) + 3) ^ 2 * solidL2Norm (packedAngular (g + t)) := by
      push_cast
      rw [add_assoc, show (2 : ℝ) + 1 = 3 by norm_num]
      exact mul_le_mul_of_nonneg_left (component_solidL2Norm_le hf a) (by positivity)

/-- The pointwise input of the physical Cauchy potential is supplied by
the angular L² budget. Its initial power grows by one, with the same
one-third power for every additional Cartesian unit-sphere jet. -/
theorem canonicalCut_potentialSymbol_unitJetBounds_of_solidL2 (f : ℝ → Angle → Fibre)
    (hcut : ∀ R, 1 ≤ R → ∃ g ∈ scalarModeCutSpan (angularCut R),
      ∃ t ∈ tensorCutSpan (angularCut R), f R = g + t)
    {B K h : ℝ} (hB : 0 ≤ B) (hh : 0 < h) (b : Bool) (a : Component)
    (hL2 : ∀ R, 1 ≤ R → solidL2Norm (packedAngular (f R)) ≤ B * R ^ K) :
    let A (R : ℝ) : Amp := fun k c => radialAngularExtension (fun s => f R s c) k
    UnitJetBounds (K + 1) (1 / 3)
      (fun R k => QG.Scalar.Evaporation.TerminalCottonInverse.potentialSymbol h b (A R) k a) := by
  obtain ⟨C, hC, h⟩ := canonicalCut_pointwise_le
  rw [show K + 1 = (K + 2 / 3) + 1 / 3 by ring]
  apply canonicalCut_potentialSymbol_unitJetBounds f hcut
    (B := 16 * C * B) (by positivity) hh b a
  intro R hR x c
  obtain ⟨g, hg, t, ht, hgt⟩ := hcut R hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hscale : (angularCut R : ℝ) + 3 ≤ 4 * R ^ (1 / 3 : ℝ) := by
    have hpow := Real.one_le_rpow hR (by norm_num : 0 ≤ (1 / 3 : ℝ))
    have hfloor := Nat.floor_le (Real.rpow_nonneg hR₀.le (1 / 3 : ℝ))
    unfold angularCut
    linarith
  have hpow : (R ^ (1 / 3 : ℝ)) ^ 2 = R ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hR₀.le]
    congr 1
    norm_num
  calc
    ‖f R x c‖ ≤ C * ((angularCut R : ℝ) + 3) ^ 2 * solidL2Norm (packedAngular (f R)) := by
      rw [hgt]
      exact h hg ht x c
    _ ≤ C * (4 * R ^ (1 / 3 : ℝ)) ^ 2 * (B * R ^ K) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale 2) hC)
        (hL2 R hR) (Real.sqrt_nonneg _) (by positivity)
    _ = 16 * C * B * R ^ (K + 2 / 3) := by
      rw [mul_pow, hpow, Real.rpow_add hR₀]
      ring

/-- The solid-angle norm used above is exactly the coefficient energy
on a finite list of distinct canonical scalar, odd and polar rows. -/
theorem solidL2Norm_modeSum_sq (s : Finset ModeIndex) (c : ModeIndex → ℂ) :
    solidL2Norm (fun x => ∑ i ∈ s, c i • Records.solidModeVector modes i x) ^ 2 =
      ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  let V := Records.solidModeLp modes
  let g (x : Angle) := ∑ i ∈ s, c i • Records.solidModeVector modes i x
  let v := ∑ i ∈ s, c i • V i
  have hgcont : Continuous g := continuous_finsetSum _ fun i _ =>
    (Records.solidModeVector_continuous modes i).const_smul (c i)
  have hg : MemLp g 2 solid :=
    hgcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrow (i : ModeIndex) : V i =ᵐ[solid] Records.solidModeVector modes i :=
    MemLp.coeFn_toLp _
  have hvg : v =ᵐ[solid] g := by
    have hv := Lp.coeFn_finsetSum s (fun i => c i • V i)
    refine hv.trans ?_
    have hs := eventuallyEq_sum (s := s) fun i _ => (Lp.coeFn_smul (c i) (V i)).trans
      ((hrow i).fun_comp (fun z => c i • z))
    filter_upwards [hs] with x hx
    simpa only [g, Function.comp_apply, Finset.sum_apply] using hx
  have he : hg.toLp g = v := Lp.ext (hg.coeFn_toLp.trans hvg.symm)
  have hi : ⟪v, v⟫_ℂ = ∑ i ∈ s, ((‖c i‖ ^ 2 : ℝ) : ℂ) :=
    ((Records.solidModeLp_orthonormal modes).inner_sum c c s).trans
      (Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul', Complex.ofReal_pow])
  change solidL2Norm g ^ 2 = _
  rw [solidL2Norm_eq_toLp hg, he]
  rw [← Complex.ofReal_sum, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at hi
  exact Complex.ofReal_injective hi

/-- The physical Cauchy estimate with the angular norm provided by the
squared coefficient allowance of the retained canonical rows. -/
theorem canonicalCut_potentialSymbol_unitJetBounds_of_modeEnergy
    (f : ℝ → Angle → Fibre)
    (hcut : ∀ R, 1 ≤ R → ∃ g ∈ scalarModeCutSpan (angularCut R),
      ∃ t ∈ tensorCutSpan (angularCut R), f R = g + t)
    {B K h : ℝ} (hB : 0 ≤ B) (hh : 0 < h) (b : Bool) (a : Component)
    (henergy : ∀ R, 1 ≤ R → ∃ (s : Finset ModeIndex) (c : ModeIndex → ℂ),
      packedAngular (f R) = (fun x => ∑ i ∈ s, c i • Records.solidModeVector modes i x) ∧
      ∑ i ∈ s, ‖c i‖ ^ 2 ≤ (B * R ^ K) ^ 2) :
    let A (R : ℝ) : Amp := fun k j => radialAngularExtension (fun x => f R x j) k
    UnitJetBounds (K + 1) (1 / 3)
      (fun R k => QG.Scalar.Evaporation.TerminalCottonInverse.potentialSymbol h b (A R) k a) := by
  apply canonicalCut_potentialSymbol_unitJetBounds_of_solidL2 f hcut hB hh b a
  intro R hR
  obtain ⟨s, c, hrows, hnorm⟩ := henergy R hR
  rw [hrows]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    ((solidL2Norm_modeSum_sq s c).le.trans hnorm)


end QG.Scalar.Evaporation.TerminalAngularSupNorm
