import QG.Scalar.BlackHoles.Records.Histories.GuideProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! First and symmetric second differences of the normalized one-particle guide coefficients. -/

noncomputable section

open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape QG.Canonical.GuideOffset
open MeasureTheory Filter Set

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}

private def guideShiftMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

private abbrev GuideShiftL2 := Lp ℂ 2 guideShiftMeasure

private theorem guideShift_inner {x y : GuideShiftL2} {f g : Wave}
    (hf : ⇑x =ᵐ[guideShiftMeasure] f) (hg : ⇑y =ᵐ[guideShiftMeasure] g) :
    ⟪x, y⟫_ℂ = waveGram f g := by
  rw [L2.inner_def, waveGram]
  apply integral_congr_ae
  filter_upwards [hf, hg] with k hfk hgk
  rw [hfk, hgk, RCLike.inner_apply']

private theorem guideShift_memLp (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)
    (u : t.Port) (q : ℝ) {f : Wave} (hf : f ∈ guideList L u q) :
    MemLp f 2 guideShiftMeasure := by
  unfold guideList at hf
  induction hf using Submodule.span_induction with
  | mem g hmem =>
    obtain ⟨n, _, rfl⟩ := hmem
    have hb := detuned_positiveBand L hR hgap u q n
    exact ((hb.1 0).continuous.memLp_of_hasCompactSupport (μ := volume) hb.2.1).restrict _
  | zero => exact MemLp.zero
  | add g g' _ _ hg hg' => exact hg.add hg'
  | smul c g _ hg => exact hg.const_smul c

private theorem guideShift_momentum (D₀ : Receiver t L P) (hR : 0 < R)
    (u : t.Port) (q k : ℝ) (hk : D₀.G u 0 q k ≠ 0) :
    |k - price t u| ≤ 1 / guideWidth d R := by
  have hw : 0 < guideWidth d R := Real.rpow_pos_of_pos hR _
  have hg : L.g (guideWidth d R * (k - price t u)) ≠ 0 := by
    intro hz
    apply hk
    rw [(D₀.basis u q).2.2]
    simp [detuned, hz]
  have hband := L.guide.2.2.2 (subset_closure
    (show guideWidth d R * (k - price t u) ∈ Function.support L.g from hg))
  have habs : |guideWidth d R * (k - price t u)| < 1 := abs_lt.mpr hband
  rw [abs_mul, abs_of_pos hw] at habs
  exact (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using habs.le)

private theorem guideShift_cis_sub_le (a : ℝ) : ‖cis a - 1‖ ≤ |a| :=
  Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem guideShift_cis_symmetric_le (a : ℝ) : ‖cis a + cis (-a) - 2‖ ≤ |a| ^ 2 := by
  have hprod : cis a * cis (-a) = 1 := by
    simp only [cis, ← Complex.exp_add, Complex.ofReal_neg, mul_neg, add_neg_cancel,
      Complex.exp_zero]
  have hfactor : cis a + cis (-a) - 2 = -((cis a - 1) * (cis (-a) - 1)) := by
    linear_combination hprod
  rw [hfactor, norm_neg, norm_mul, pow_two]
  exact mul_le_mul (guideShift_cis_sub_le a)
    (by simpa only [abs_neg] using guideShift_cis_sub_le (-a)) (norm_nonneg _) (abs_nonneg _)

private abbrev GuideCoefficients (R : ℝ) := EuclideanSpace ℂ (Mode R)

private def guideRawCoefficients (D₀ : Receiver t L P) (u : t.Port) (ρ : ℝ) :
    GuideCoefficients R :=
  WithLp.toLp 2 (coefficient D₀ u ρ)

private def guideUnitCoefficients (D₀ : Receiver t L P) (u : t.Port) (ρ : ℝ) :
    GuideCoefficients R :=
  WithLp.toLp 2 (unitCoefficient D₀ u ρ)

private def guideZeroCoefficient (R : ℝ) : GuideCoefficients R :=
  EuclideanSpace.single 0 1

private theorem guide_raw_shift (D₀ : Receiver t L P) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) (u : t.Port) (ρ : ℝ) :
    let a := guideRawCoefficients D₀ u
    let e₀ := guideZeroCoefficient R
    let s := fun σ : ℝ => |σ| / guideWidth d R
    (∀ σ, ‖a σ‖ ≤ 1 ∧ 1 - ‖a σ‖ ^ 2 ≤ s σ ^ 2 ∧ ‖a σ - e₀‖ ≤ s σ) ∧
      ‖a ρ + a (-ρ) - 2 • e₀‖ ≤ s ρ ^ 2 := by
  let q := L.recv u
  let s (σ : ℝ) := |σ| / guideWidth d R
  have hmem (q' : ℝ) (m : Mode R) : MemLp (D₀.G u m q') 2 guideShiftMeasure := by
    apply guideShift_memLp hR hgap u q'
    rw [← (D₀.basis u q').1]
    exact Submodule.subset_span ⟨m, rfl⟩
  let basisAt (q' : ℝ) (m : Mode R) : GuideShiftL2 := (hmem q' m).toLp (D₀.G u m q')
  let B := basisAt q
  let X (σ : ℝ) := basisAt (q + σ) 0
  have hb (q' : ℝ) (m : Mode R) : ⇑(basisAt q' m) =ᵐ[guideShiftMeasure] D₀.G u m q' :=
    (hmem q' m).coeFn_toLp
  have hx (σ : ℝ) : ⇑(X σ) =ᵐ[guideShiftMeasure] tilted D₀ u q σ := by
    rw [tilted_eq]
    exact hb (q + σ) 0
  have horth (q' : ℝ) : Orthonormal ℂ (basisAt q') := by
    rw [orthonormal_iff_ite]
    intro m n
    exact (guideShift_inner (hb q' m) (hb q' n)).trans ((D₀.basis u q').2.1 m n)
  let C : GuideShiftL2 →ₗ[ℂ] GuideCoefficients R :=
    (WithLp.linearEquiv 2 ℂ (Mode R → ℂ)).symm.toLinearMap.comp
      (LinearMap.pi fun m => (innerSL ℂ (B m)).toLinearMap)
  have hC (v : GuideShiftL2) (m : Mode R) : C v m = ⟪B m, v⟫_ℂ := rfl
  have hCX (σ : ℝ) : C (X σ) = guideRawCoefficients D₀ u σ := by
    apply PiLp.ext
    intro m
    exact guideShift_inner (hb q m) (hx σ)
  have hC0 : C (B 0) = guideZeroCoefficient R := by
    apply PiLp.ext
    intro m
    rw [hC, orthonormal_iff_ite.mp (horth q)]
    change (if m = 0 then 1 else 0) = (Pi.single (0 : Mode R) 1 : Mode R → ℂ) m
    simp [Pi.single_apply]
  have hCn (v : GuideShiftL2) : ‖C v‖ ≤ ‖v‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hC]
    exact (horth q).sum_inner_products_le v
  have hunit (σ : ℝ) : ‖X σ‖ = 1 := (horth (q + σ)).norm_eq_one 0
  have hBunit : ‖B 0‖ = 1 := (horth q).norm_eq_one 0
  have harg (σ k : ℝ) (hk : D₀.G u 0 q k ≠ 0) : |-(k - price t u) * σ| ≤ s σ := by
    calc
      |-(k - price t u) * σ| = |k - price t u| * |σ| := by rw [abs_mul, abs_neg]
      _ ≤ (1 / guideWidth d R) * |σ| :=
        mul_le_mul_of_nonneg_right (guideShift_momentum D₀ hR u q k hk) (abs_nonneg _)
      _ = s σ := by simp only [s, div_eq_mul_inv, one_mul, mul_comm]
  have hdiff (σ : ℝ) : ‖X σ - B 0‖ ≤ s σ := by
    have hAE := (Lp.coeFn_sub (X σ) (B 0)).trans ((hx σ).sub (hb q 0))
    have hbnd : ‖X σ - B 0‖ ≤ s σ * ‖B 0‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hAE, hb q 0] with k hk hk₀
      rw [hk, hk₀]
      change ‖cis (-(k - price t u) * σ) * D₀.G u 0 q k - D₀.G u 0 q k‖ ≤
        s σ * ‖D₀.G u 0 q k‖
      rw [show cis (-(k - price t u) * σ) * D₀.G u 0 q k - D₀.G u 0 q k =
        (cis (-(k - price t u) * σ) - 1) * D₀.G u 0 q k by rw [sub_mul, one_mul], norm_mul]
      by_cases hzero : D₀.G u 0 q k = 0
      · simp [hzero]
      · exact mul_le_mul_of_nonneg_right
          ((guideShift_cis_sub_le _).trans (harg σ k hzero)) (norm_nonneg _)
    simpa only [hBunit, mul_one] using hbnd
  have hsym : ‖X ρ + X (-ρ) - (B 0 + B 0)‖ ≤ s ρ ^ 2 := by
    have h₁ := (Lp.coeFn_add (X ρ) (X (-ρ))).trans ((hx ρ).add (hx (-ρ)))
    have h₂ := (Lp.coeFn_add (B 0) (B 0)).trans ((hb q 0).add (hb q 0))
    have hAE := (Lp.coeFn_sub (X ρ + X (-ρ)) (B 0 + B 0)).trans (h₁.sub h₂)
    have hbnd : ‖X ρ + X (-ρ) - (B 0 + B 0)‖ ≤ s ρ ^ 2 * ‖B 0‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hAE, hb q 0] with k hk hk₀
      rw [hk, hk₀]
      let g := D₀.G u 0 q k
      let p := -(k - price t u) * ρ
      change ‖cis p * g + cis (-(k - price t u) * (-ρ)) * g - (g + g)‖ ≤
        s ρ ^ 2 * ‖g‖
      rw [show -(k - price t u) * (-ρ) = -p by simp only [p, mul_neg]]
      rw [show cis p * g + cis (-p) * g - (g + g) = (cis p + cis (-p) - 2) * g by ring,
        norm_mul]
      by_cases hzero : g = 0
      · simp [hzero]
      · exact mul_le_mul_of_nonneg_right ((guideShift_cis_symmetric_le p).trans
          (pow_le_pow_left₀ (abs_nonneg _) (harg ρ k hzero) 2)) (norm_nonneg _)
    simpa only [hBunit, mul_one] using hbnd
  have hresidual (σ : ℝ) : 1 - ‖C (X σ)‖ ^ 2 ≤ s σ ^ 2 := by
    let coeff (m : Mode R) := ⟪B m, X σ⟫_ℂ
    let proj := ∑ m, coeff m • B m
    let res := X σ - proj
    have hortho (m : Mode R) : ⟪B m, res⟫_ℂ = 0 := by
      change ⟪B m, X σ - proj⟫_ℂ = 0
      rw [inner_sub_right, (horth q).inner_right_fintype coeff m]
      exact sub_self _
    have hnormProj : ‖proj‖ ^ 2 = ‖C (X σ)‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) proj, EuclideanSpace.norm_sq_eq]
      rw [show ⟪proj, proj⟫_ℂ = ∑ m, conj (coeff m) * coeff m from
        (horth q).inner_sum coeff coeff _]
      simp only [map_sum, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
        Complex.ofReal_re, hC, coeff]
    have hp : ⟪proj, res⟫_ℂ = 0 := by
      simp only [proj, sum_inner, inner_smul_left, hortho, mul_zero, Finset.sum_const_zero]
    have hsum : proj + res = X σ := by dsimp only [res]; abel
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero proj res hp
    rw [hsum, ← pow_two, ← pow_two, ← pow_two, hunit, one_pow, hnormProj] at hpyth
    have hp₀ : ⟪proj - B 0, res⟫_ℂ = 0 := by rw [inner_sub_left, hp, hortho, sub_zero]
    have hsum₀ : proj - B 0 + res = X σ - B 0 := by dsimp only [res]; abel
    have hpyth₀ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (proj - B 0) res hp₀
    rw [hsum₀, ← pow_two, ← pow_two, ← pow_two] at hpyth₀
    have hd := pow_le_pow_left₀ (norm_nonneg _) (hdiff σ) 2
    linarith [sq_nonneg ‖proj - B 0‖]
  refine ⟨fun σ => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hCX, ← hunit σ]
    exact hCn _
  · rw [← hCX]
    exact hresidual σ
  · rw [← hCX, ← hC0, ← map_sub]
    exact (hCn _).trans (hdiff σ)
  · rw [← hCX, ← hCX, ← hC0, two_nsmul, ← map_add, ← map_add, ← map_sub]
    exact (hCn _).trans hsym

private theorem guide_normalization_defect (D₀ : Receiver t L P) (u : t.Port) (ρ : ℝ)
    (hpositive : 0 < QG.Canonical.GuideOffset.weight D₀ u ρ)
    (hn : ‖guideRawCoefficients D₀ u ρ‖ ≤ 1) :
    ‖guideUnitCoefficients D₀ u ρ - guideRawCoefficients D₀ u ρ‖ =
      1 - ‖guideRawCoefficients D₀ u ρ‖ := by
  let a := guideRawCoefficients D₀ u ρ
  have ha : ‖a‖ = Real.sqrt (QG.Canonical.GuideOffset.weight D₀ u ρ) := EuclideanSpace.norm_eq a
  have ha0 : 0 < ‖a‖ := ha.symm ▸ Real.sqrt_pos.2 hpositive
  have hn₀ : ‖a‖ ≤ 1 := hn
  have hscalar : guideUnitCoefficients D₀ u ρ = ((‖a‖⁻¹ : ℝ) : ℂ) • a := by
    apply PiLp.ext
    intro m
    change coefficient D₀ u ρ m / (Real.sqrt (QG.Canonical.GuideOffset.weight D₀ u ρ) : ℂ) =
      ((‖a‖⁻¹ : ℝ) : ℂ) * coefficient D₀ u ρ m
    rw [← ha, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  have hsub : ((‖a‖⁻¹ : ℝ) : ℂ) • a - a = (((‖a‖⁻¹ : ℝ) : ℂ) - 1) • a := by
    rw [sub_smul, one_smul]
  change ‖guideUnitCoefficients D₀ u ρ - a‖ = 1 - ‖a‖
  rw [hscalar, hsub, norm_smul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ ha0).mpr hn₀)),
    sub_mul, inv_mul_cancel₀ ha0.ne', one_mul]

/-- At opposite offsets in the clock window, the normalized guide coefficients
are Lipschitz from the zeroth mode and have a quadratic symmetric difference. -/
theorem unitCoefficient_shift_bounds (D₀ : Receiver t L P)
    (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)
    {ε ρ : ℝ} (W : Window D₀ ε) (hρ : ρ ∈ Icc (-width R) (width R)) (u : t.Port) :
    let v := fun σ => (WithLp.toLp 2 (unitCoefficient D₀ u σ) : EuclideanSpace ℂ (Mode R))
    let e₀ := EuclideanSpace.single (0 : Mode R) (1 : ℂ)
    ‖v ρ - e₀‖ ≤ 2 * (|ρ| / guideWidth d R) ∧
      ‖v (-ρ) - e₀‖ ≤ 2 * (|ρ| / guideWidth d R) ∧
      ‖v ρ + v (-ρ) - 2 • e₀‖ ≤ 3 * (ρ / guideWidth d R) ^ 2 := by
  let a := guideRawCoefficients D₀ u
  let v := guideUnitCoefficients D₀ u
  let e₀ := guideZeroCoefficient R
  let s (σ : ℝ) := |σ| / guideWidth d R
  change ‖v ρ - e₀‖ ≤ 2 * s ρ ∧ ‖v (-ρ) - e₀‖ ≤ 2 * s ρ ∧
    ‖v ρ + v (-ρ) - 2 • e₀‖ ≤ 3 * (ρ / guideWidth d R) ^ 2
  obtain ⟨hraw, hsym⟩ := guide_raw_shift D₀ hR hgap u ρ
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, guideZeroCoefficient]
  have hneg : -ρ ∈ Icc (-width R) (width R) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hsneg : s (-ρ) = s ρ := by simp only [s, abs_neg]
  have hdefect (σ : ℝ) (hσ : σ ∈ Icc (-width R) (width R)) :
      ‖v σ - a σ‖ = 1 - ‖a σ‖ :=
    guide_normalization_defect D₀ u σ (W σ hσ u).1 (hraw σ).1
  have hlin (σ : ℝ) (hσ : σ ∈ Icc (-width R) (width R)) : ‖v σ - e₀‖ ≤ 2 * s σ := by
    have hdist : 1 - ‖a σ‖ ≤ ‖a σ - e₀‖ := by
      simpa only [he₀, norm_sub_rev] using norm_sub_norm_le e₀ (a σ)
    rw [show v σ - e₀ = (v σ - a σ) + (a σ - e₀) by abel]
    calc
      _ ≤ ‖v σ - a σ‖ + ‖a σ - e₀‖ := norm_add_le _ _
      _ ≤ 2 * s σ := by linarith [hdefect σ hσ, (hraw σ).2.2]
  have hquad (σ : ℝ) (hσ : σ ∈ Icc (-width R) (width R)) : ‖v σ - a σ‖ ≤ s σ ^ 2 := by
    rw [hdefect σ hσ]
    have hn : ‖a σ‖ ≤ 1 := (hraw σ).1
    have hnn := norm_nonneg (a σ)
    nlinarith [(hraw σ).2.1, mul_nonneg hnn (sub_nonneg.mpr hn)]
  refine ⟨hlin ρ hρ, (hlin (-ρ) hneg).trans_eq (congrArg (2 * ·) hsneg), ?_⟩
  have hdecomp : v ρ + v (-ρ) - 2 • e₀ =
      (a ρ + a (-ρ) - 2 • e₀) + ((v ρ - a ρ) + (v (-ρ) - a (-ρ))) := by abel
  rw [hdecomp]
  calc
    _ ≤ ‖a ρ + a (-ρ) - 2 • e₀‖ + (‖v ρ - a ρ‖ + ‖v (-ρ) - a (-ρ)‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ 3 * s ρ ^ 2 := by
      have h₁ := hquad ρ hρ
      have h₂ := hquad (-ρ) hneg
      rw [hsneg] at h₂
      linarith
    _ = 3 * (ρ / guideWidth d R) ^ 2 := by
      change 3 * (|ρ| / guideWidth d R) ^ 2 = _
      rw [div_pow, div_pow, sq_abs]


end QG.Scalar.Records
