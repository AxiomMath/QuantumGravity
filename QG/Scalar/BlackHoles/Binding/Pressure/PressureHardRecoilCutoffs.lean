import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardSmoothProduct
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardGeometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! The physical selected-leg cutoffs for the recoil comparison. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ContDiff Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges
open QG.Scalar.Binding.PressureHardSmoothProduct
open QG.Scalar.Binding.PressureExteriorReference (hardBand taper taper_smooth taper_support taper_one_on_band)

namespace QG.Scalar.Binding.PressureHardRecoilCutoffs

private theorem iteratedDeriv_along {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (n : ℕ) (hf : ContDiff ℝ n f)
    (a v : E) : iteratedDeriv n (fun t : ℝ => f (a + t • v)) 0 =
      iteratedFDeriv ℝ n f a (fun _ => v) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  let shift (x : E) := f (a + x)
  have hShift : ContDiff ℝ n shift := hf.comp (contDiff_const.add contDiff_id)
  have hLine : (fun t : ℝ => f (a + t • v)) = shift ∘ L := rfl
  rw [hLine, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hShift 0 le_rfl]
  change iteratedFDeriv ℝ n (fun x => f (a + x)) (L 0) (fun _ => L 1) = _
  rw [iteratedFDeriv_comp_add_left n a (L 0)]
  simp [L]

private theorem norm_multiplierDerivative_le (f : Space3 → ℂ) (i : Axis) (n : ℕ) (k : Space3)
    (hf : ContDiff ℝ n f) : ‖multiplierDerivative f i n k‖ ≤ ‖iteratedFDeriv ℝ n f k‖ := by
  rw [multiplierDerivative, iteratedDeriv_along n hf]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by simp [axis])

variable {X : Type} [MeasurableSpace X] {m : Measure X}

private theorem family_profile {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] {R θ : ℝ} (hR : 1 ≤ R) (hθ : θ ≤ 1 / 2)
    (G : P × Space3 → ℂ) (hG : ContDiff ℝ ∞ G) (par : X → P) (hp : Measurable par)
    (K : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n)
    (hBound : ∀ s n k, ‖iteratedFDeriv ℝ n (fun k => G (par s, k)) k‖ ≤ K n * R ^ ((n : ℝ) * θ)) :
    CutoffProfile m R (fun s k => G (par s, k)) K := by
  have hSmooth (s : X) : ContDiff ℝ ∞ (fun k : Space3 => G (par s, k)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  refine CutoffProfile.of_rate hR hθ hK ?_ ?_ ?_
  · intro s
    exact ⟨hSmooth s, fun n => ⟨0, K n * R ^ ((n : ℝ) * θ), fun k => by simpa using hBound s n k⟩⟩
  · intro i n
    have hE : (fun z : X × Space3 => multiplierDerivative (fun k => G (par z.1, k)) i n z.2) =
        fun z => iteratedFDeriv ℝ n G (par z.1, z.2) (fun _ => (0, axis i)) := by
      funext z
      simpa only [multiplierDerivative, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using
        (iteratedDeriv_along n (hG.of_le (by exact_mod_cast le_top)) (par z.1, z.2) (0, axis i))
    rw [hE]
    have hc : Continuous (fun p : P × Space3 => iteratedFDeriv ℝ n G p (fun _ => (0, axis i))) :=
      (continuous_eval_const _).comp (hG.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    exact (hc.measurable.comp ((hp.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  · exact fun i n z => (norm_multiplierDerivative_le _ i n _
      ((hSmooth z.1).of_le (by exact_mod_cast le_top))).trans (hBound z.1 n z.2)

private def halfBump (E : Type*) [Zero E] : ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def bumpComplex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (x : E) : ℂ := ((halfBump E x : ℝ) : ℂ)

private theorem bumpComplex_smooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] : ContDiff ℝ ∞ (bumpComplex E) :=
  Complex.ofRealCLM.contDiff.comp (halfBump E).contDiff

private theorem bumpComplex_compact (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [FiniteDimensional ℝ E] : HasCompactSupport (bumpComplex E) :=
  (halfBump E).hasCompactSupport.comp_left rfl

private theorem bumpComplex_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {x : E} (h : ‖x‖ ≤ 1 / 2) : bumpComplex E x = 1 := by
  unfold bumpComplex
  rw [(halfBump E).one_of_mem_closedBall (by simpa only [halfBump, Metric.mem_closedBall, dist_zero_right] using h)]
  norm_cast

private theorem bumpComplex_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {x : E} (h : 1 ≤ ‖x‖) : bumpComplex E x = 0 := by
  unfold bumpComplex
  rw [(halfBump E).zero_of_le_dist (by simpa [halfBump, dist_zero_right])]
  norm_cast

/-- Write the physical hard energy by freezing all but the selected leg. -/
theorem physical_energy_insert (c : Constants) {n : ℕ} (i : Fin (n + 1)) (s : Shell n) (k : Space3) :
    Body.energy c (fun j => c.length⁻¹ • (i.insertNth k s : Shell (n + 1)) j) = (∑ j, ‖s j‖) + ‖k‖ := by
  have h := QG.Scalar.Binding.PressureHardReference.nativeMomentum_energy c (R := 1) (by norm_num) i s k
  change Body.energy c (QG.Scalar.Binding.PressureHardReference.nativeMomentum c 1 (i.insertNth k s)) = _ at h
  have hn : QG.Scalar.Binding.PressureHardReference.nativeMomentum c 1 (i.insertNth k s) =
      (fun j => c.length⁻¹ • (i.insertNth k s : Shell (n + 1)) j) := by
    funext j
    change (c.length * 1)⁻¹ • (i.insertNth k s : Shell (n + 1)) j = _
    rw [mul_one]
  rw [hn] at h
  simpa only [QG.Scalar.Binding.PressureHardReference.frozenEnergy, div_one] using h

/-- In physical units the hard total depends affinely on the selected leg. -/
theorem physical_momentum_insert (c : Constants) {n : ℕ} (i : Fin (n + 1)) (s : Shell n) (k : Space3) :
    Body.momentum c (fun j => c.length⁻¹ • (i.insertNth k s : Shell (n + 1)) j) = (∑ j, s j) + k := by
  have hl : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  rw [Body.momentum, ← Finset.smul_sum, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, i.sum_univ_succAbove]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, add_comm]

/-- The restored recoil momentum collar is a smooth bump of `P = p_h + p_+`.
`offset` includes the other hard momenta and the added digit and marker total. -/
def momentumCollar (offset : X → Space3) (scale : X → ℝ) (s : X) (k : Space3) : ℂ :=
  bumpComplex Space3 (scale s • (offset s + k))

omit [MeasurableSpace X] in
/-- No division by the total momentum occurs at coincidence. -/
theorem momentumCollar_one_at_zero (offset : X → Space3) (scale : X → ℝ) (s : X) {k : Space3}
    (hk : offset s + k = 0) : momentumCollar offset scale s k = 1 := by
  apply bumpComplex_one
  rw [hk, smul_zero, norm_zero]
  norm_num

omit [MeasurableSpace X] in
theorem momentumCollar_zero (offset : X → Space3) (scale : X → ℝ) (s : X) {k : Space3}
    (hk : 1 ≤ |scale s| * ‖offset s + k‖) : momentumCollar offset scale s k = 0 := by
  apply bumpComplex_zero
  rw [norm_smul, Real.norm_eq_abs]
  exact hk

private theorem rpow_natPower {R θ : ℝ} (hR : 0 < R) (n : ℕ) :
    (R ^ θ) ^ n = R ^ ((n : ℝ) * θ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_comm]

private theorem affineCutoff_profile (f : Space3 → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfCompact : HasCompactSupport f) {θ A : ℝ} (hθ : θ ≤ 1 / 2) (hA : 0 ≤ A) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (offset : X → Space3) (scale : X → ℝ), Measurable offset → Measurable scale →
        (∀ s, |scale s| ≤ A * R ^ θ) → CutoffProfile m R (fun s k => f (scale s • (offset s + k))) K := by
  choose C hC hDeriv using hfCompact.exists_bound_iteratedFDeriv hf
  let K (n : ℕ) := C n * A ^ n
  have hK (n : ℕ) : 0 ≤ K n := mul_nonneg (hC n) (pow_nonneg hA n)
  refine ⟨K, hK, fun {R} hR offset scale ho hs hb => ?_⟩
  let G (z : (Space3 × ℝ) × Space3) := f (z.1.2 • (z.1.1 + z.2))
  have hG : ContDiff ℝ ∞ G := hf.comp
    ((contDiff_snd.comp contDiff_fst).smul ((contDiff_fst.comp contDiff_fst).add contDiff_snd))
  apply family_profile hR hθ G hG (fun s => (offset s, scale s)) (ho.prodMk hs) K hK
  intro s n k
  let g (x : Space3) := f (scale s • x)
  change ‖iteratedFDeriv ℝ n (fun x => g (offset s + x)) k‖ ≤ _
  rw [iteratedFDeriv_comp_add_left (f := g) n (offset s) k]
  have hScale : iteratedFDeriv ℝ n g (offset s + k) =
      scale s ^ n • iteratedFDeriv ℝ n f (scale s • (offset s + k)) :=
    congrFun (iteratedFDeriv_comp_const_smul (scale s) (hf.of_le (by exact_mod_cast le_top))) _
  rw [hScale, norm_smul, norm_pow, Real.norm_eq_abs]
  calc
    _ ≤ (A * R ^ θ) ^ n * C n := by
      gcongr
      · exact hb s
      · exact hDeriv n n le_rfl _
    _ = _ := by rw [mul_pow, rpow_natPower (zero_lt_one.trans_le hR) n]; unfold K; ring

/-- The physical momentum collar has an all-order profile. On any collar
of fixed positive width or wider one can take `θ = 0`. -/
theorem momentumCollar_profile {θ A : ℝ} (hθ : θ ≤ 1 / 2) (hA : 0 ≤ A) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (offset : X → Space3) (scale : X → ℝ), Measurable offset → Measurable scale →
        (∀ s, |scale s| ≤ A * R ^ θ) → CutoffProfile m R (momentumCollar offset scale) K :=
  affineCutoff_profile (bumpComplex Space3) (bumpComplex_smooth Space3) (bumpComplex_compact Space3) hθ hA

/-- The norm used in the physical leg is left unchanged on the hard band.
Multiplication by the wider taper gives a smooth extension at zero. -/
def radialExtension (k : Space3) : ℝ := taper 1 k * ‖k‖

private theorem radialExtension_smooth : ContDiff ℝ ∞ radialExtension := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Space3 => (0 : ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Space3) (by norm_num : (0 : ℝ) < 0.06)] with y hy
    have hn : ‖y‖ < 0.06 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    have ht : taper 1 y = 0 := by
      by_contra h
      have hSupp : y ∈ tsupport (taper 1) := subset_closure h
      have hl := (taper_support (R := 1) (by norm_num) hSupp).1
      simp only [one_pow, mul_one] at hl
      exact (not_le_of_gt hn) hl
    simp [radialExtension, ht]
  · exact ((taper_smooth 1 ⊤).contDiffAt).mul (contDiffAt_norm ℝ hk)

private theorem radialExtension_compact : HasCompactSupport radialExtension := by
  have ht : HasCompactSupport (taper 1) := by
    apply (isCompact_closedBall (0 : Space3) (0.20 : ℝ)).of_isClosed_subset (isClosed_tsupport (taper 1))
    intro k hk
    simpa [Metric.mem_closedBall, dist_zero_right] using (taper_support (R := 1) (by norm_num) hk).2
  exact ht.mul_right

/-- The regularized selected physical energy at radius `R`. -/
def physicalRadialExtension (R : ℝ) (k : Space3) : ℝ := R * radialExtension (R⁻¹ • k)

theorem physicalRadialExtension_eq {R : ℝ} (hR : 0 < R) (k : Space3)
    (h₁ : 0.08 * R ≤ ‖k‖) (h₂ : ‖k‖ ≤ 0.17 * R) : physicalRadialExtension R k = ‖k‖ := by
  have hband : R⁻¹ • k ∈ hardBand 1 := by
    change 0.08 * 1 ^ 2 ≤ ‖R⁻¹ • k‖ ∧ ‖R⁻¹ • k‖ ≤ 0.17 * 1 ^ 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
    simp only [one_pow, mul_one]
    exact ⟨(le_div_iff₀ hR).mpr h₁, (div_le_iff₀ hR).mpr h₂⟩
  rw [physicalRadialExtension, radialExtension, taper_one_on_band (by norm_num) hband, one_mul,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

private theorem physicalRadialExtension_smooth (R : ℝ) : ContDiff ℝ ∞ (physicalRadialExtension R) := by
  have hs : ContDiff ℝ ∞ (fun k : Space3 => R⁻¹ • k) := contDiff_id.const_smul R⁻¹
  exact contDiff_const.mul (radialExtension_smooth.comp hs)

private theorem norm_iteratedFDeriv_physicalRadialExtension_le {R : ℝ} (hR : 1 ≤ R)
    {C : ℝ} {j : ℕ} (hj : 1 ≤ j) (hBound : ∀ k, ‖iteratedFDeriv ℝ j radialExtension k‖ ≤ C)
    (k : Space3) : ‖iteratedFDeriv ℝ j (physicalRadialExtension R) k‖ ≤ C := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let f (x : Space3) := radialExtension (R⁻¹ • x)
  have hs : ContDiff ℝ j (fun x : Space3 => R⁻¹ • x) := contDiff_id.const_smul R⁻¹
  have hRadial : ContDiff ℝ j radialExtension := radialExtension_smooth.of_le (by exact_mod_cast le_top)
  have hf : ContDiff ℝ j f := hRadial.comp hs
  have hInner : iteratedFDeriv ℝ j f k = R⁻¹ ^ j • iteratedFDeriv ℝ j radialExtension (R⁻¹ • k) :=
    congrFun (iteratedFDeriv_comp_const_smul (R⁻¹) hRadial) k
  change ‖iteratedFDeriv ℝ j (R • f) k‖ ≤ C
  rw [iteratedFDeriv_const_smul_apply hf.contDiffAt, hInner,
    norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg hR₀.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le)]
  have hp : R⁻¹ ^ j ≤ R⁻¹ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr hR₀.le)
      (inv_le_one_of_one_le₀ hR) hj
  calc
    _ = (R * R⁻¹ ^ j) * ‖iteratedFDeriv ℝ j radialExtension (R⁻¹ • k)‖ := by ring
    _ ≤ (R * R⁻¹) * ‖iteratedFDeriv ℝ j radialExtension (R⁻¹ • k)‖ := by gcongr
    _ ≤ _ := by simpa only [mul_inv_cancel₀ hR₀.ne', one_mul] using hBound (R⁻¹ • k)

/-- The shell cutoff uses residual `d - target` and inverse width `scale`.
Use `d` minus the bare mean or minus the frozen price `η`. -/
def energyCollar (R : ℝ) (offset scale : X → ℝ) (s : X) (k : Space3) : ℂ :=
  bumpComplex ℝ (scale s * (offset s + physicalRadialExtension R k))

omit [MeasurableSpace X] in
theorem energyCollar_on_hardBand {R : ℝ} (hR : 0 < R) (offset scale : X → ℝ) (s : X)
    (k : Space3) (h₁ : 0.08 * R ≤ ‖k‖) (h₂ : ‖k‖ ≤ 0.17 * R) :
    energyCollar R offset scale s k = bumpComplex ℝ (scale s * (offset s + ‖k‖)) := by
  rw [energyCollar, physicalRadialExtension_eq hR k h₁ h₂]

private theorem argument_derivative_norm (R a b : ℝ) {j : ℕ} (hj : 1 ≤ j) (k : Space3) :
    ‖iteratedFDeriv ℝ j (fun x => b * (a + physicalRadialExtension R x)) k‖ =
      |b| * ‖iteratedFDeriv ℝ j (physicalRadialExtension R) k‖ := by
  let f : Space3 → ℝ := (fun _ => a) + physicalRadialExtension R
  change ‖iteratedFDeriv ℝ j (b • f) k‖ = _
  have hRadial : ContDiff ℝ j (physicalRadialExtension R) :=
    (physicalRadialExtension_smooth R).of_le (by exact_mod_cast le_top)
  have hf : ContDiff ℝ j f := contDiff_const.add hRadial
  have hInner : iteratedFDeriv ℝ j f k = iteratedFDeriv ℝ j (fun _ : Space3 => a) k +
      iteratedFDeriv ℝ j (physicalRadialExtension R) k :=
    iteratedFDeriv_add_apply contDiffAt_const hRadial.contDiffAt
  rw [iteratedFDeriv_const_smul_apply hf.contDiffAt, hInner, norm_smul, Real.norm_eq_abs]
  cases j with
  | zero => omega
  | succ j => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, zero_add]

set_option maxHeartbeats 1000000 in
/-- Uniform all-order physical cutoff profiles for the relative shell and the
`d - η` window. A bound on the inverse width is the only scale input. -/
theorem energyCollar_profile {θ A : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hA : 0 ≤ A) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (offset scale : X → ℝ), Measurable offset → Measurable scale →
        (∀ s, |scale s| ≤ A * R ^ θ) → CutoffProfile m R (energyCollar R offset scale) K := by
  choose C hC hBump using (bumpComplex_compact ℝ).exists_bound_iteratedFDeriv (bumpComplex_smooth ℝ)
  choose B hB hRadial using radialExtension_compact.exists_bound_iteratedFDeriv radialExtension_smooth
  let K (n : ℕ) := (n.factorial : ℝ) * C n * (1 + A * B n) ^ n
  have hK (n : ℕ) : 0 ≤ K n := by
    have := hC n
    have := hB n
    dsimp [K]
    positivity
  refine ⟨K, hK, fun {R} hR offset scale ho hs hb => ?_⟩
  let G (z : (ℝ × ℝ) × Space3) := bumpComplex ℝ (z.1.2 * (z.1.1 + physicalRadialExtension R z.2))
  have hG : ContDiff ℝ ∞ G := (bumpComplex_smooth ℝ).comp
    ((contDiff_snd.comp contDiff_fst).mul ((contDiff_fst.comp contDiff_fst).add
      ((physicalRadialExtension_smooth R).comp contDiff_snd)))
  apply family_profile hR hθ G hG (fun s => (offset s, scale s)) (ho.prodMk hs) K hK
  intro s n k
  let g (x : Space3) := scale s * (offset s + physicalRadialExtension R x)
  let D := (1 + A * B n) * R ^ θ
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (contDiff_const.add (physicalRadialExtension_smooth R))
  have hD₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (mul_nonneg hA (hB n))) (Real.one_le_rpow hR hθ₀)
  have hD (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ n) : ‖iteratedFDeriv ℝ j g k‖ ≤ D ^ j := by
    unfold g
    rw [argument_derivative_norm R _ _ hj₁]
    calc
      _ ≤ (A * R ^ θ) * B n := mul_le_mul (hb s)
        (norm_iteratedFDeriv_physicalRadialExtension_le hR hj₁ (hRadial n j hj₂) k)
        (norm_nonneg _) (mul_nonneg hA (Real.rpow_nonneg (zero_lt_one.trans_le hR).le _))
      _ = (A * B n) * R ^ θ := by ring
      _ ≤ D := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (Real.rpow_nonneg (zero_lt_one.trans_le hR).le _)
      _ ≤ D ^ j := by simpa only [pow_one] using pow_le_pow_right₀ hD₁ hj₁
  change ‖iteratedFDeriv ℝ n (bumpComplex ℝ ∘ g) k‖ ≤ _
  calc
    _ ≤ (n.factorial : ℝ) * C n * D ^ n :=
      norm_iteratedFDeriv_comp_le (bumpComplex_smooth ℝ) hg (by exact_mod_cast le_top) k
        (fun j hj => hBump n j hj _) hD
    _ = _ := by
      dsimp only [K, D]
      rw [mul_pow, rpow_natPower (zero_lt_one.trans_le hR) n]
      ring

private def innerLegBump : ContDiffBump (0 : Space3) := ⟨0.08, 0.09, by norm_num, by norm_num⟩

private def outerLegBump : ContDiffBump (0 : Space3) := ⟨0.16, 0.17, by norm_num, by norm_num⟩

private def legGuard (k : Space3) : ℂ := (1 - (innerLegBump k : ℂ)) * (outerLegBump k : ℂ)

private theorem legGuard_smooth : ContDiff ℝ ∞ legGuard := by
  have hi : ContDiff ℝ ∞ (fun k => (innerLegBump k : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp innerLegBump.contDiff
  have ho : ContDiff ℝ ∞ (fun k => (outerLegBump k : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp outerLegBump.contDiff
  exact (contDiff_const.sub hi).mul ho

private theorem legGuard_compact : HasCompactSupport legGuard := by
  have ho : HasCompactSupport (fun k => (outerLegBump k : ℂ)) :=
    (outerLegBump.hasCompactSupport : HasCompactSupport (fun k : Space3 => outerLegBump k)).comp_left
      (g := Complex.ofReal) rfl
  exact ho.mul_left

/-- The selected-leg annulus, in physical momentum units. -/
def selectedLegGuard (R : ℝ) (k : Space3) : ℂ := legGuard (R⁻¹ • k)

private theorem scaledLeg_norm {R : ℝ} (hR : 0 < R) (k : Space3) : ‖R⁻¹ • k‖ = ‖k‖ / R := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]

theorem selectedLegGuard_one {R : ℝ} (hR : 0 < R) (k : Space3)
    (hi : 0.09 * R ≤ ‖k‖) (ho : ‖k‖ ≤ 0.16 * R) : selectedLegGuard R k = 1 := by
  have hi' : innerLegBump (R⁻¹ • k) = 0 := innerLegBump.zero_of_le_dist (by
    change 0.09 ≤ dist (R⁻¹ • k) 0
    rw [dist_zero_right, scaledLeg_norm hR k]
    exact (le_div_iff₀ hR).2 hi)
  have ho' : outerLegBump (R⁻¹ • k) = 1 := outerLegBump.one_of_mem_closedBall (by
    change dist (R⁻¹ • k) 0 ≤ 0.16
    rw [dist_zero_right, scaledLeg_norm hR k]
    exact (div_le_iff₀ hR).2 ho)
  simp [selectedLegGuard, legGuard, hi', ho']

/-- The selected-leg guard is one on the near-equal one-percent fibre when
the hard energy lies in the displayed interval about the reference radius. -/
theorem selectedLegGuard_one_of_hardGeometry {n : ℕ} (hn : n = 8 ∨ n = 9) (c : Constants)
    (k : Shell n) (hshape : shape k ∈ vacancyNearEqual n)
    (hcone : ‖Body.momentum c k‖ < Body.energy c k / 100) {R : ℝ} (hR : 0 < R)
    (hlo : 0.9 * R ≤ Body.energy c k) (hhi : Body.energy c k ≤ (16 / 15 : ℝ) * R)
    (i : Fin n) : selectedLegGuard R (c.length • k i) = 1 := by
  have hEnergy : 0 < Body.energy c k := by linarith only [hlo, mul_pos (by norm_num : (0 : ℝ) < 0.9) hR]
  obtain ⟨hi, ho⟩ := MovingHardGeometry.hardLeg hn c k hshape hcone i
  have hi' := (lt_div_iff₀ hEnergy).1 hi
  have ho' := (div_lt_iff₀ hEnergy).1 ho
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  apply selectedLegGuard_one hR
  · rw [norm_smul, Real.norm_of_nonneg hLength.le, ← frequency]
    linarith only [hlo, hi']
  · rw [norm_smul, Real.norm_of_nonneg hLength.le, ← frequency]
    linarith only [hhi, ho']

theorem selectedLegGuard_support {R : ℝ} (hR : 0 < R) :
    tsupport (selectedLegGuard R) ⊆ {k | 0.08 * R ≤ ‖k‖ ∧ ‖k‖ ≤ 0.17 * R} := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro k hk
  change selectedLegGuard R k ≠ 0 at hk
  change 0.08 * R ≤ ‖k‖ ∧ ‖k‖ ≤ 0.17 * R
  constructor
  · by_contra! hi
    have hi' : innerLegBump (R⁻¹ • k) = 1 := innerLegBump.one_of_mem_closedBall (by
      change dist (R⁻¹ • k) 0 ≤ 0.08
      rw [dist_zero_right, scaledLeg_norm hR k]
      exact (div_le_iff₀ hR).2 hi.le)
    exact hk (by simp [selectedLegGuard, legGuard, hi'])
  · by_contra! ho
    have ho' : outerLegBump (R⁻¹ • k) = 0 := outerLegBump.zero_of_le_dist (by
      change 0.17 ≤ dist (R⁻¹ • k) 0
      rw [dist_zero_right, scaledLeg_norm hR k]
      exact (le_div_iff₀ hR).2 ho.le)
    exact hk (by simp [selectedLegGuard, legGuard, ho'])

theorem selectedLegGuard_profile : ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
    ∀ {R : ℝ}, 1 ≤ R → CutoffProfile m R (fun _ => selectedLegGuard R) K := by
  obtain ⟨K, hK, h⟩ := affineCutoff_profile (m := m) legGuard legGuard_smooth legGuard_compact
    (θ := 0) (A := 1) (by norm_num) zero_le_one
  refine ⟨K, hK, fun {R} hR => ?_⟩
  have hs : |R⁻¹| ≤ 1 * R ^ (0 : ℝ) := by
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hR)), Real.rpow_zero, mul_one]
    exact inv_le_one_of_one_le₀ hR
  change CutoffProfile m R (fun _ k => legGuard (R⁻¹ • k)) K
  simpa only [zero_add] using
    h hR (fun _ => 0) (fun _ => R⁻¹) measurable_const measurable_const (fun _ => hs)

omit [MeasurableSpace X] in
/-- The half-width plateau holds for the true physical energy on the selected band. -/
theorem energyCollar_one_on_hardBand {R : ℝ} (hR : 0 < R) (offset width : X → ℝ)
    (s : X) (k : Space3) (hw : 0 < width s)
    (hi : 0.08 * R ≤ ‖k‖) (ho : ‖k‖ ≤ 0.17 * R)
    (he : |offset s + ‖k‖| ≤ width s / 2) :
    energyCollar R offset (fun t => (width t)⁻¹) s k = 1 := by
  rw [energyCollar_on_hardBand hR _ _ _ _ hi ho]
  apply bumpComplex_one
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hw.le), ← div_eq_inv_mul]
  exact (div_le_iff₀ hw).2 (by linarith only [he])

omit [MeasurableSpace X] in
/-- The guarded cutoff restricts the literal physical energy and selected momentum. -/
theorem guardedEnergyCollar_support {R : ℝ} (hR : 0 < R) (offset width : X → ℝ)
    (s : X) (hw : 0 < width s) :
    tsupport (fun k => selectedLegGuard R k * energyCollar R offset (fun t => (width t)⁻¹) s k) ⊆
      {k | (0.08 * R ≤ ‖k‖ ∧ ‖k‖ ≤ 0.17 * R) ∧ |offset s + ‖k‖| ≤ width s} := by
  have hEnergy : Continuous (fun k : Space3 => |offset s + ‖k‖|) :=
    (continuous_const.add continuous_norm).abs
  apply closure_minimal _ (((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).inter (isClosed_le hEnergy continuous_const))
  intro k hk
  change selectedLegGuard R k * energyCollar R offset (fun t => (width t)⁻¹) s k ≠ 0 at hk
  have hg : k ∈ tsupport (selectedLegGuard R) := subset_closure (left_ne_zero_of_mul hk)
  have hband := selectedLegGuard_support hR hg
  refine ⟨hband, ?_⟩
  change |offset s + ‖k‖| ≤ width s
  by_contra! he
  apply right_ne_zero_of_mul hk
  rw [energyCollar_on_hardBand hR _ _ _ _ hband.1 hband.2]
  apply bumpComplex_zero
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hw.le), ← div_eq_inv_mul]
  exact (le_div_iff₀ hw).2 (by simpa only [one_mul] using he.le)

/-- The relative bare-energy cutoff may be taken with sublinear full width
`R ^ (1/2 + δ)` for any fixed `0 ≤ δ < 1/2`. -/
theorem relativeEnergyCollar_profile {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ offset : X → ℝ, Measurable offset →
        CutoffProfile m R (energyCollar R offset (fun _ => (R ^ ((1 / 2 : ℝ) + δ))⁻¹)) K := by
  obtain ⟨K, hK, h⟩ := energyCollar_profile (m := m) (θ := 0) (A := 1) le_rfl (by norm_num) zero_le_one
  refine ⟨K, hK, fun {R} hR offset ho => h hR offset _ ho measurable_const (fun _ => ?_)⟩
  rw [Real.rpow_zero, mul_one, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans hR) _))]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hR (by linarith only [hδ]))

theorem relativeEnergyWidth_tendsto {δ : ℝ} (hδ : δ < 1 / 2) :
    Tendsto (fun R : ℝ => R ^ ((1 / 2 : ℝ) + δ) / R) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (show 0 < (1 / 2 : ℝ) - δ by linarith)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h : -((1 / 2 : ℝ) - δ) = 1 / 2 + δ - 1 := by ring
  rw [h, Real.rpow_sub hR, Real.rpow_one]

/-- The `d - η` window has inverse width `r^(1/4)` on bounded recoil scales. -/
theorem priceEnergyCollar_profile {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (offset r : X → ℝ), Measurable offset → Measurable r → (∀ s, 0 < r s) →
        (∀ s, r s ≤ D * R) → CutoffProfile m R (energyCollar R offset (fun s => r s ^ (1 / 4 : ℝ))) K := by
  obtain ⟨K, hK, h⟩ := energyCollar_profile (m := m) (θ := 1 / 4) (A := D ^ (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (Real.rpow_nonneg hD _)
  refine ⟨K, hK, fun {R} hR offset r ho hr hp hb => h hR offset _ ho
    ((Real.continuous_rpow_const (by norm_num)).measurable.comp hr) (fun s => ?_)⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (hp s).le _), ← Real.mul_rpow hD (zero_le_one.trans hR)]
  exact Real.rpow_le_rpow (hp s).le (hb s) (by norm_num)

omit [MeasurableSpace X] in
/-- The selected-leg guard and the three restored physical multipliers. -/
def restoredCutoff (R δ : ℝ) (meanOffset priceOffset radius : X → ℝ)
    (momentumOffset : X → Space3) (momentumScale : X → ℝ) (s : X) (k : Space3) : ℂ :=
  selectedLegGuard R k *
    (energyCollar R meanOffset (fun _ => (R ^ ((1 / 2 : ℝ) + δ))⁻¹) s k *
      (energyCollar R priceOffset (fun t => radius t ^ (1 / 4 : ℝ)) s k *
        momentumCollar momentumOffset momentumScale s k))

/-- A single profile for the product consumed by the Cartesian Leibniz estimate. -/
theorem restoredCutoff_profile {δ D θ A : ℝ} (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hθ : θ ≤ 1 / 2) (hA : 0 ≤ A) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (meanOffset priceOffset radius : X → ℝ)
      (momentumOffset : X → Space3) (momentumScale : X → ℝ),
      Measurable meanOffset → Measurable priceOffset → Measurable radius →
      Measurable momentumOffset → Measurable momentumScale →
      (∀ s, 0 < radius s) → (∀ s, radius s ≤ D * R) → (∀ s, |momentumScale s| ≤ A * R ^ θ) →
      CutoffProfile m R (restoredCutoff R δ meanOffset priceOffset radius momentumOffset momentumScale) K := by
  obtain ⟨KGuard, hKGuard, hGuard⟩ := selectedLegGuard_profile (m := m)
  obtain ⟨KMean, hKMean, hMean⟩ := relativeEnergyCollar_profile (m := m) hδ
  obtain ⟨KPrice, hKPrice, hPrice⟩ := priceEnergyCollar_profile (m := m) hD
  obtain ⟨KMomentum, hKMomentum, hMomentum⟩ := momentumCollar_profile (m := m) hθ hA
  let combine (K L : ℕ → ℝ) (n : ℕ) :=
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * K j * L (n - j)
  have combine_nonneg {K L : ℕ → ℝ} (hK : ∀ j, 0 ≤ K j) (hL : ∀ j, 0 ≤ L j) (n : ℕ) :
      0 ≤ combine K L n :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK j)) (hL _)
  refine ⟨combine KGuard (combine KMean (combine KPrice KMomentum)),
    combine_nonneg hKGuard (combine_nonneg hKMean (combine_nonneg hKPrice hKMomentum)), ?_⟩
  intro R hR meanOffset priceOffset radius momentumOffset momentumScale hm hp hr ho hs hpos hb hscale
  have hR₀ := zero_lt_one.trans_le hR
  exact (hGuard hR).mul hR₀ ((hMean hR meanOffset hm).mul hR₀
    ((hPrice hR priceOffset radius hp hr hpos hb).mul hR₀
      (hMomentum hR momentumOffset momentumScale ho hs hscale) hKPrice) hKMean) hKGuard

/-- The transported hard legs depend smoothly on physical total momentum,
radius and centred shape, including at zero total momentum. -/
theorem vacancyMoved_smooth (c : Constants) (n : ℕ) :
    ContDiff ℝ ∞ (fun v : (Space3 × ℝ) × Shell (n + 1) => vacancyMoved c v.1.1 v.1.2 v.2) := by
  have hp : ContDiff ℝ ∞ (fun v : (Space3 × ℝ) × Shell (n + 1) => v.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hr : ContDiff ℝ ∞ (fun v : (Space3 × ℝ) × Shell (n + 1) => v.1.2) :=
    contDiff_snd.comp contDiff_fst
  apply contDiff_pi.2
  intro i
  have hy : ContDiff ℝ ∞ (fun v : (Space3 × ℝ) × Shell (n + 1) => v.2 i) :=
    (contDiff_apply ℝ Space3 i).comp contDiff_snd
  exact (hp.const_smul (((n + 1 : ℕ) : ℝ) * c.length)⁻¹).add (hr.smul hy)

/-- The physical moving energy is smooth wherever every transported leg is nonzero. -/
theorem vacancyMovingEnergy_smoothAt (c : Constants) {n : ℕ}
    (v : (Space3 × ℝ) × Shell (n + 1))
    (hlegs : ∀ i, vacancyMoved c v.1.1 v.1.2 v.2 i ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : (Space3 × ℝ) × Shell (n + 1) => vacancyMovingEnergy c q.1.1 q.2 q.1.2) v := by
  have h (i : Fin (n + 1)) : ContDiffAt ℝ ∞
      (fun q : (Space3 × ℝ) × Shell (n + 1) => vacancyMoved c q.1.1 q.1.2 q.2 i) v :=
    (contDiff_pi.1 (vacancyMoved_smooth c n) i).contDiffAt
  simpa only [vacancyMovingEnergy, Body.energy, frequency, Finset.mul_sum] using
    (contDiffAt_const (c := c.length)).mul (ContDiffAt.sum fun i _ => (h i).norm ℝ (hlegs i))

set_option maxHeartbeats 1000000 in
/-- The installed inverse radius is locally smooth in the timelike totals at
a fixed regular shape. The point may have zero hard recoil. -/
theorem vacancyMovingRadius_smoothAt (c : Constants) {n : ℕ} (u : VacancyDirection n)
    (z : ℝ × Space3) (hz : ‖z.2‖ < z.1)
    (hlegs : ∀ i, vacancyMoved c z.2 (vacancyMovingRadius c z u) (vacancyRestClose u.val) i ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Space3 => vacancyMovingRadius c q u) z := by
  let r := vacancyMovingRadius c z u
  let y := vacancyRestClose u.val
  obtain ⟨hr, he⟩ := vacancyMovingRadius_spec c hz u
  let F (q : (ℝ × Space3) × ℝ) := vacancyMovingEnergy c q.1.2 y q.2 - q.1.1
  let E (q : (Space3 × ℝ) × Shell (n + 1)) := vacancyMovingEnergy c q.1.1 q.2 q.1.2
  have hE : ContDiffAt ℝ ∞ E ((z.2, r), y) := vacancyMovingEnergy_smoothAt c ((z.2, r), y) hlegs
  have hArg : ContDiff ℝ ∞ (fun q : (ℝ × Space3) × ℝ => ((q.1.2, q.2), y)) :=
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).prodMk contDiff_const
  have hMoving := hE.comp (z, r) hArg.contDiffAt
  have hTarget : ContDiffAt ℝ ∞ (fun q : (ℝ × Space3) × ℝ => q.1.1) (z, r) :=
    contDiffAt_fst.comp (z, r) contDiffAt_fst
  have hF : ContDiffAt ℝ ∞ F (z, r) :=
    hMoving.sub hTarget
  have hDeriv : 0 < deriv (vacancyMovingEnergy c z.2 y) r :=
    (div_pos (sub_pos.mpr (he ▸ hz)) hr).trans_le (vacancyMovingEnergy_deriv_ge c z.2 y hr hlegs)
  let right : ℝ →L[ℝ] (ℝ × Space3) × ℝ := ContinuousLinearMap.inr ℝ (ℝ × Space3) ℝ
  have hLine : HasFDerivAt (fun t : ℝ => (z, t)) right r :=
    (hasFDerivAt_const z r).prodMk (hasFDerivAt_id r)
  have hPart : HasFDerivAt (fun t : ℝ => vacancyMovingEnergy c z.2 y t - z.1)
      (fderiv ℝ F (z, r) ∘L right) r :=
    (hF.differentiableAt (by simp)).hasFDerivAt.comp r hLine
  have hd : HasDerivAt (vacancyMovingEnergy c z.2 y) (deriv (vacancyMovingEnergy c z.2 y) r) r := by
    have hRestore := hPart.hasDerivAt.add_const z.1
    simp only [sub_add_cancel] at hRestore
    exact hRestore.deriv.symm ▸ hRestore
  have hEq := (hd.sub_const z.1).hasFDerivAt_equiv hDeriv.ne'
  have hi : (fderiv ℝ F (z, r) ∘L right).IsInvertible := by
    rw [← hPart.fderiv, hEq.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  let ψ := hF.implicitFunction (by simp) hi
  have hψ : ContDiffAt ℝ ∞ ψ z := hF.contDiffAt_implicitFunction (by simp) hi
  have hψz : ψ z = r := hF.implicitFunction_apply_self (by simp) hi
  have hψpos : ∀ᶠ q in 𝓝 z, 0 < ψ q := hψ.continuousAt (Ioi_mem_nhds (hψz ▸ hr))
  have ht : ∀ᶠ q : ℝ × Space3 in 𝓝 z, ‖q.2‖ < q.1 :=
    (isOpen_lt continuous_snd.norm continuous_fst).mem_nhds hz
  have hLevel := hF.eventually_apply_implicitFunction (by simp) hi
  apply hψ.congr_of_eventuallyEq
  filter_upwards [hψpos, ht, hLevel] with q hq hqt hqe
  have hzero : F (z, r) = 0 := by change vacancyMovingEnergy c z.2 y r - z.1 = 0; rw [he, sub_self]
  have hEnergy : vacancyMovingEnergy c q.2 y (ψ q) = q.1 := by
    change F (q, ψ q) = F (z, r) at hqe
    exact sub_eq_zero.mp (hqe.trans hzero)
  obtain ⟨t, _, hUnique⟩ := vacancyMovingRadius_exists c q.2 y (vacancyRestRate_pos c u) hqt
  exact (hUnique _ (vacancyMovingRadius_spec c hqt u)).trans (hUnique _ ⟨hq, hEnergy⟩).symm

end QG.Scalar.Binding.PressureHardRecoilCutoffs
