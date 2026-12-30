import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

/-! Reflected overlap for the common terminal radial array of `sp:V:det`. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate InnerProductSpace
open QG.ScalarModel (cis)
open QG.ScalarModel.BH (Wave)
open QG.ScalarModel.BH.Driven (Bplus)

namespace QG.Scalar.Evaporation.TerminalReflectedOverlap

open TerminalRadialWindow TerminalRadialPacketTail
open private kernel kernel_memLp conj_cis_eq from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow
open private Bplus_continuous from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

/-- Complex conjugation on the same physical radial Lebesgue `L²` space. -/
def conjugate : Radial →L[ℝ] Radial :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 volume

theorem conjugate_ae (v : Radial) : conjugate v =ᵐ[volume] fun k => conj (v k) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL v

theorem conjugate_smul (z : ℂ) (v : Radial) :
    conjugate (z • v) = conj z • conjugate v := by
  apply Lp.ext
  filter_upwards [conjugate_ae (z • v), Lp.coeFn_smul z v, Lp.coeFn_smul (conj z) (conjugate v),
    conjugate_ae v] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  change conj (z * v k) = conj z * conjugate v k
  rw [map_mul, h₄]

theorem conjugate_plane (T : Taper) (d : ℝ) : conjugate (plane T d) = plane T (-d) := by
  apply Lp.ext
  filter_upwards [conjugate_ae (plane T d), (kernel_memLp T d).coeFn_toLp,
    (kernel_memLp T (-d)).coeFn_toLp] with k h₁ h₂ h₃
  rw [h₁, show plane T d k = kernel T d k from h₂, show plane T (-d) k = kernel T (-d) k from h₃]
  simp [kernel, conj_cis_eq]

/-- The unmodulated frequency profile in the reflected overlap. -/
def taperSquare (T : Taper) : Wave := fun k => (T.χ k : ℂ) ^ 2

private theorem taperSquare_smooth {T : Taper} (hT : ContDiff ℝ ∞ T.χ) :
    ContDiff ℝ ∞ (taperSquare T) := by
  exact (Complex.ofRealCLM.contDiff.comp hT).pow 2

private theorem taperSquare_compact (T : Taper) : HasCompactSupport (taperSquare T) :=
  T.support.mono' fun k hk => by
    by_contra hOutside
    exact hk (by simp [taperSquare, image_eq_zero_of_notMem_tsupport hOutside])

/-- Taking the inner product with the conjugate plane adds their distances in
the positive-sign phase, with one normalization factor from each plane. -/
theorem plane_inner_conjugate (T : Taper) (d e : ℝ) :
    ⟪plane T d, conjugate (plane T e)⟫_ℂ =
      Bplus (taperSquare T) (d + e) / Real.sqrt (2 * Real.pi) := by
  rw [L2.inner_def, Bplus, ← integral_div, ← integral_div]
  apply integral_congr_ae
  filter_upwards [(kernel_memLp T d).coeFn_toLp, (kernel_memLp T e).coeFn_toLp,
    conjugate_ae (plane T e)] with k hd he hconj
  rw [hconj, show plane T d k = kernel T d k from hd,
    show plane T e k = kernel T e k from he, RCLike.inner_apply']
  have hphase : cis (k * d) * cis (k * e) = cis ((d + e) * k) := by
    rw [cis, cis, cis, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      show k * d + k * e = (d + e) * k by ring]
  simp only [kernel, map_div₀, map_mul, Complex.conj_ofReal, conj_cis_eq, neg_mul, neg_neg,
    taperSquare]
  rw [← hphase]
  ring

theorem plane_continuous (T : Taper) : Continuous (plane T) := by
  let N := (∫ k, (T.χ k) ^ 2) / (2 * Real.pi)
  have hT : Continuous (taperSquare T) := (Complex.continuous_ofReal.comp T.continuous).pow 2
  have hB := Bplus_continuous (hT.integrable_of_hasCompactSupport (taperSquare_compact T))
  refine continuous_iff_continuousAt.mpr fun d => ?_
  have hformula (x : ℝ) : ‖plane T x - plane T d‖ = Real.sqrt (N - 2 *
      (Bplus (taperSquare T) (x - d) / Real.sqrt (2 * Real.pi)).re + N) := by
    have hinner : ⟪plane T x, plane T d⟫_ℂ =
        Bplus (taperSquare T) (x - d) / Real.sqrt (2 * Real.pi) := by
      simpa only [conjugate_plane, neg_neg, sub_eq_add_neg] using plane_inner_conjugate T x (-d)
    rw [← Real.sqrt_sq (norm_nonneg (plane T x - plane T d)), norm_sub_sq (𝕜 := ℂ),
      plane_norm_sq T x, plane_norm_sq T d, hinner]
    rfl
  have hRe : Continuous (fun x : ℝ => (Bplus (taperSquare T) (x - d) /
      Real.sqrt (2 * Real.pi)).re) :=
    Complex.continuous_re.comp ((hB.comp (continuous_id.sub continuous_const)).div_const _)
  have hcont : Continuous (fun x => ‖plane T x - plane T d‖) := by
    simp_rw [hformula]
    exact Real.continuous_sqrt.comp ((continuous_const.sub (continuous_const.mul hRe)).add
      continuous_const)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [ContinuousAt, sub_self, norm_zero] using hcont.continuousAt (x := d)

/-- The `L¹` derivative budget of the square of the actual taper controls the
reflected matrix entry at the full sum of the distances. -/
theorem plane_inner_conjugate_weight_le {T : Taper} (hT : ContDiff ℝ ∞ T.χ)
    (n : ℕ) (d e : ℝ) :
    |d + e| ^ n * ‖⟪plane T d, conjugate (plane T e)⟫_ℂ‖ ≤
      derivativeL1 (taperSquare T) n / (2 * Real.pi) := by
  rw [plane_inner_conjugate, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← mul_div_assoc]
  refine (div_le_div_of_nonneg_right
    (Bplus_weight_norm_le (taperSquare_smooth hT) (taperSquare_compact T) n (d + e))
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [div_div, ← pow_two, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]

/-- The common window makes the sum at least `R^(5/2)`. The order `n`
frequency derivative envelope therefore gives a uniform `R^(K-n)` bound. -/
theorem detector_overlap_le {T : Taper} (hT : ContDiff ℝ ∞ T.χ)
    (n : ℕ) {C R d e K D : ℝ} (hR : 1 ≤ R)
    (hd : d ∈ detectorInterval C R) (he : e ∈ detectorInterval C R)
    (hbudget : derivativeL1 (taperSquare T) n ≤ D * R ^ (K + 3 * (n : ℝ) / 2)) :
    ‖⟪plane T d, conjugate (plane T e)⟫_ℂ‖ ≤ (D / (2 * Real.pi)) * R ^ (K - (n : ℝ)) := by
  have hR₀ := zero_lt_one.trans_le hR
  have hsum : R ^ (5 / 2 : ℝ) ≤ d + e := by
    have hd₀ : R ^ (5 / 2 : ℝ) / 2 ≤ d := hd.1
    have he₀ : R ^ (5 / 2 : ℝ) / 2 ≤ e := he.1
    linarith
  have hx : 0 < R ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hR₀ _
  let s := (5 / 2 : ℝ) * (n : ℝ)
  have hp : R ^ s ≤ |d + e| ^ n := by
    rw [Real.rpow_mul hR₀.le, Real.rpow_natCast, abs_of_pos (hx.trans_le hsum)]
    exact pow_le_pow_left₀ hx.le hsum n
  calc
    _ ≤ (D * R ^ (K + 3 * (n : ℝ) / 2) / (2 * Real.pi)) / R ^ s := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hR₀ _)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
        ((plane_inner_conjugate_weight_le hT n d e).trans
          (div_le_div_of_nonneg_right hbudget (by positivity)))
    _ = (D / (2 * Real.pi)) * (R ^ (K + 3 * (n : ℝ) / 2) / R ^ s) := by ring
    _ = _ := by
      rw [← Real.rpow_sub hR₀, show K + 3 * (n : ℝ) / 2 - s = K - (n : ℝ) by
        dsimp only [s]
        ring]

/-- Uniform rapid decay of the reflected entry wherever both dates belong to
the common window and the installed squared-taper derivative budgets hold. -/
theorem detector_overlap_rapid (T : ℝ → Taper) (C K : ℝ)
    (hsmooth : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (T R).χ)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ D ≥ 0, ∀ R, 1 ≤ R →
      derivativeL1 (taperSquare (T R)) n ≤ D * R ^ (K + 3 * (n : ℝ) / 2)) (L : ℝ) :
    ∃ A ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R, ∀ e ∈ detectorInterval C R,
      ‖⟪plane (T R) d, conjugate (plane (T R) e)⟫_ℂ‖ ≤ A * R ^ (-L) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (K + L))
  have hn₀ : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hexp : K - (n : ℝ) ≤ -L := by linarith [(le_max_right 0 (K + L)).trans_lt hn]
  obtain ⟨D, hD, hb⟩ := hbudget n hn₀
  have hA : 0 ≤ D / (2 * Real.pi) := by positivity
  refine ⟨D / (2 * Real.pi), hA, fun R hR d hd e he => ?_⟩
  exact (detector_overlap_le (hsmooth R hR) n hR hd he (hb R hR)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hexp) hA)

private theorem integrable_coefficient_plane {μ : Measure ℝ} [IsFiniteMeasure μ]
    (T : Taper) {a : Wave} (ha : MemLp a 2 μ) : Integrable (fun d => a d • plane T d) μ := by
  let M := Real.sqrt ((∫ k, (T.χ k) ^ 2) / (2 * Real.pi))
  have hM (d : ℝ) : ‖plane T d‖ = M := by
    dsimp only [M]
    rw [← plane_norm_sq T d, Real.sqrt_sq (norm_nonneg _)]
  refine ((ha.integrable (by norm_num)).norm.mul_const M).mono'
    (ha.aestronglyMeasurable.smul (plane_continuous T).aestronglyMeasurable) (.of_forall fun d => ?_)
  rw [norm_smul, hM]

private theorem integral_norm_le_sqrt {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a : Wave} (ha : MemLp a 2 μ) :
    (∫ d, ‖a d‖ ∂μ) ≤ Real.sqrt (μ.real univ) * Real.sqrt (∫ d, ‖a d‖ ^ 2 ∂μ) := by
  have ha' : MemLp a (ENNReal.ofReal 2) μ := by simpa using ha
  have hOne : MemLp (fun _ : ℝ => (1 : ℂ)) (ENNReal.ofReal 2) μ := memLp_const 1
  simpa only [norm_one, one_mul, Real.one_rpow, Real.rpow_two, ← Real.sqrt_eq_rpow,
    integral_const, smul_eq_mul, one_pow, mul_one] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hOne ha'

/-- A uniform entry bound controls the genuine reflected inner product of two
Bochner superpositions, at a cost of the length of the distance set and the
product of the coefficient `L²` norms. -/
theorem coefficient_overlap_le (T : Taper) {s : Set ℝ} (hs : MeasurableSet s)
    (hfinite : (volume : Measure ℝ) s < ⊤) {a b : Wave}
    (ha : MemLp a 2 (volume.restrict s)) (hb : MemLp b 2 (volume.restrict s))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hentry : ∀ d ∈ s, ∀ e ∈ s, ‖⟪plane T d, conjugate (plane T e)⟫_ℂ‖ ≤ δ) :
    ‖⟪∫ d in s, a d • plane T d, conjugate (∫ e in s, b e • plane T e)⟫_ℂ‖ ≤
      δ * (volume : Measure ℝ).real s *
        Real.sqrt (∫ d in s, ‖a d‖ ^ 2) * Real.sqrt (∫ e in s, ‖b e‖ ^ 2) := by
  let μ := (volume : Measure ℝ).restrict s
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hfinite⟩
  have haInt := integrable_coefficient_plane T ha
  have hbInt := integrable_coefficient_plane T hb
  have haNorm : Integrable (fun d => ‖a d‖) μ := (ha.integrable (by norm_num)).norm
  have hbNorm : Integrable (fun e => ‖b e‖) μ := (hb.integrable (by norm_num)).norm
  let v := conjugate (∫ e, b e • plane T e ∂μ)
  have hinner (d : ℝ) (hd : d ∈ s) : ‖⟪plane T d, v⟫_ℂ‖ ≤ δ * (∫ e, ‖b e‖ ∂μ) := by
    dsimp only [v]
    rw [← conjugate.integral_comp_comm hbInt, ← integral_const_mul]
    change ‖(innerSL ℂ (plane T d)) (∫ e, conjugate (b e • plane T e) ∂μ)‖ ≤ _
    rw [← (innerSL ℂ (plane T d)).integral_comp_comm (conjugate.integrable_comp hbInt)]
    refine norm_integral_le_of_norm_le (hbNorm.const_mul δ) ?_
    filter_upwards [ae_restrict_mem hs] with e he
    change ‖⟪plane T d, conjugate (b e • plane T e)⟫_ℂ‖ ≤ _
    rw [conjugate_smul, inner_smul_right, norm_mul, Complex.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_right (hentry d hd e he) (norm_nonneg _)
  have hL1 : ‖⟪∫ d, a d • plane T d ∂μ, v⟫_ℂ‖ ≤
      (δ * (∫ e, ‖b e‖ ∂μ)) * (∫ d, ‖a d‖ ∂μ) := by
    rw [norm_inner_symm, ← integral_const_mul]
    change ‖(innerSL ℂ v) (∫ d, a d • plane T d ∂μ)‖ ≤ _
    rw [← (innerSL ℂ v).integral_comp_comm haInt]
    refine norm_integral_le_of_norm_le (haNorm.const_mul _) ?_
    filter_upwards [ae_restrict_mem hs] with d hd
    change ‖⟪v, a d • plane T d⟫_ℂ‖ ≤ _
    rw [inner_smul_right, norm_mul, norm_inner_symm v (plane T d), mul_comm]
    exact mul_le_mul_of_nonneg_right (hinner d hd) (norm_nonneg _)
  have hvol : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have haCS := integral_norm_le_sqrt (μ := μ) ha
  have hbCS := integral_norm_le_sqrt (μ := μ) hb
  refine hL1.trans ?_
  calc
    _ = δ * ((∫ d, ‖a d‖ ∂μ) * (∫ e, ‖b e‖ ∂μ)) := by ring
    _ ≤ δ * ((Real.sqrt (μ.real univ) * Real.sqrt (∫ d, ‖a d‖ ^ 2 ∂μ)) *
        (Real.sqrt (μ.real univ) * Real.sqrt (∫ e, ‖b e‖ ^ 2 ∂μ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul haCS hbCS
        (integral_nonneg fun _ => norm_nonneg _) (by positivity)) hδ
    _ = _ := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hvol, measureReal_restrict_apply_univ]
      ring

/-- For the common detector interval, its cubic length is absorbed by
requesting three additional powers of decay in the pointwise estimate. -/
theorem detector_coefficient_overlap_rapid (T : ℝ → Taper) (C K : ℝ)
    (hsmooth : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (T R).χ)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ D ≥ 0, ∀ R, 1 ≤ R →
      derivativeL1 (taperSquare (T R)) n ≤ D * R ^ (K + 3 * (n : ℝ) / 2)) (L : ℝ) :
    ∃ A ≥ 0, ∀ R, 1 ≤ R → ∀ {a b : Wave},
      MemLp a 2 (volume.restrict (detectorInterval C R)) →
      MemLp b 2 (volume.restrict (detectorInterval C R)) →
      ‖⟪∫ d in detectorInterval C R, a d • plane (T R) d,
        conjugate (∫ e in detectorInterval C R, b e • plane (T R) e)⟫_ℂ‖ ≤
        A * R ^ (-L) * Real.sqrt (∫ d in detectorInterval C R, ‖a d‖ ^ 2) *
          Real.sqrt (∫ e in detectorInterval C R, ‖b e‖ ^ 2) := by
  obtain ⟨A, hA, hentry⟩ := detector_overlap_rapid T C K hsmooth hbudget (L + 3)
  let M := max (C + 1) 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨A * M, mul_nonneg hA hM, fun R hR a b ha hb => ?_⟩
  let s := detectorInterval C R
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hs : MeasurableSet s := measurableSet_Icc
  have hfinite : (volume : Measure ℝ) s < ⊤ := by
    dsimp only [s, detectorInterval]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hvol : (volume : Measure ℝ).real s ≤ M * R ^ 3 := by
    dsimp only [s, detectorInterval]
    rw [Measure.real, Real.volume_Icc]
    have hlength : (C + 1) * R ^ 3 - R ^ (5 / 2 : ℝ) / 2 ≤ M * R ^ 3 :=
      (sub_le_self _ (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hlength)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hδ : 0 ≤ A * R ^ (-(L + 3)) := by positivity
  have hdecay : A * R ^ (-(L + 3)) * (volume : Measure ℝ).real s ≤ (A * M) * R ^ (-L) := by
    calc
      _ ≤ (A * R ^ (-(L + 3))) * (M * R ^ 3) := mul_le_mul_of_nonneg_left hvol hδ
      _ = (A * M) * (R ^ (-(L + 3)) * R ^ (3 : ℝ)) := by
        rw [show R ^ (3 : ℝ) = R ^ (3 : ℕ) by simp]
        ring
      _ = _ := by rw [← Real.rpow_add hR₀, show -(L + 3) + 3 = -L by ring]
  exact (coefficient_overlap_le (T R) hs hfinite ha hb hδ (hentry R hR)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdecay (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))

end QG.Scalar.Evaporation.TerminalReflectedOverlap
