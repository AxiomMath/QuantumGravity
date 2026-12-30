import QG.Scalar.Measurements.Area.Modular.AreaInverse
import QG.Scalar.Fields.Peierls.WaitIntegralSmooth

/-! Smooth extension of the regular free scalar radial Cauchy pair. -/

noncomputable section
open Filter MeasureTheory Set Asymptotics
open scoped ContDiff Topology Interval InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null QG.Boson

private theorem contDiff_deriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (hf.of_le (by simp))

private def regularDiv (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, deriv f (s*r)

private theorem regularDiv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (regularDiv f) := by
  rw [← contDiffOn_univ]
  exact Fields.smooth_wait_integral isOpen_univ isOpen_univ (subset_univ _)
    ((contDiff_deriv_top hf).comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * p.1))).contDiffOn

private theorem mul_regularDiv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    r * regularDiv f r = f r - f 0 := by
  by_cases hr : r = 0
  · simp [hr]
  rw [regularDiv, intervalIntegral.integral_comp_mul_right (deriv f) hr, zero_mul, one_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable (by simp) x)
      ((contDiff_deriv_top hf).continuous.intervalIntegrable 0 r), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]

private theorem regularDiv_zero (f : ℝ → ℝ) : regularDiv f 0 = deriv f 0 := by
  simp [regularDiv]

private theorem regularDiv_even {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hOdd : Function.Odd f) :
    Function.Even (regularDiv f) := by
  have h0 : f 0 = 0 := by have h := hOdd 0; simp only [neg_zero] at h; linarith
  intro r
  by_cases hr : r = 0
  · simp [hr]
  have hL := mul_regularDiv hf (-r)
  have hR := mul_regularDiv hf r
  rw [hOdd, h0, sub_zero] at hL
  rw [h0, sub_zero] at hR
  apply mul_left_cancel₀ hr
  linarith

private theorem even_deriv_odd {f : ℝ → ℝ} (hEven : Function.Even f) :
    Function.Odd (deriv f) := by
  intro r
  have he : (fun x => f (-x)) = f := funext hEven
  have h := (deriv_comp_neg f r)
  rw [he] at h
  linarith

private theorem radial_even_hasFDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (heven : Function.Even f) (p : Space3) :
    HasFDerivAt (fun x : Space3 => f ‖x‖) (regularDiv (deriv f) ‖p‖ • innerSL ℝ p) p := by
  have hOdd := even_deriv_odd heven
  have hD0 : deriv f 0 = 0 := by have h := hOdd 0; simp only [neg_zero] at h; linarith
  by_cases hp : p = 0
  · subst p
    simp only [norm_zero, map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO]
    simp only [zero_apply, sub_zero, norm_zero]
    rw [isLittleO_iff]
    intro c hc
    have hQ : ContinuousAt (fun x : Space3 => regularDiv f ‖x‖) 0 :=
      ((regularDiv_smooth hf).continuous.comp continuous_norm).continuousAt
    have hVal : regularDiv f ‖(0 : Space3)‖ = 0 := by simp [regularDiv_zero, hD0]
    rw [ContinuousAt, hVal] at hQ
    filter_upwards [hQ.eventually (Metric.ball_mem_nhds 0 hc)] with x hx
    have hx' : dist (regularDiv f ‖x‖) 0 < c := hx
    have hb : ‖regularDiv f ‖x‖‖ ≤ c := by simpa only [dist_zero_right] using hx'.le
    rw [← mul_regularDiv hf ‖x‖, norm_mul, Real.norm_of_nonneg (norm_nonneg x), mul_comm]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg x)
  · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hNorm : HasFDerivAt (fun x : Space3 => ‖x‖) (‖p‖⁻¹ • innerSL ℝ p) p := by
      have h := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hn)).comp_hasFDerivAt p
        (hasStrictFDerivAt_norm_sq p).hasFDerivAt
      have hId : Real.sqrt ∘ (fun x : Space3 => ‖x‖^2) = fun x => ‖x‖ :=
        funext fun x => Real.sqrt_sq (norm_nonneg x)
      rw [hId] at h
      apply h.congr_fderiv
      ext v
      simp only [Real.sqrt_sq (norm_nonneg p), smul_apply, smul_eq_mul]
      field_simp [hn, two_smul]
      ring
    have h := ((hf.differentiable (by simp) ‖p‖).hasDerivAt).comp_hasFDerivAt p hNorm
    rw [smul_smul] at h
    have he := mul_regularDiv (contDiff_deriv_top hf) ‖p‖
    rw [hD0, sub_zero] at he
    apply h.congr_fderiv
    rw [← he]
    congr 1
    field_simp

/-- Smooth even radial data extend as smooth Cartesian data through the
origin. This applies to the regular quotient of both signed quadratures. -/
theorem flatCone_even_radial_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (heven : Function.Even f) :
    ContDiff ℝ ∞ (fun p : Space3 => f ‖p‖) := by
  apply contDiff_infty.mpr
  have h (n : ℕ) : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Function.Even f →
      ContDiff ℝ n (fun p : Space3 => f ‖p‖) := by
    induction n with
    | zero =>
      intro f hf _
      exact contDiff_zero.mpr (hf.continuous.comp continuous_norm)
    | succ n ih =>
      intro f hf hev
      have hd (p : Space3) := radial_even_hasFDerivAt hf hev p
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun p => (hd p).differentiableAt, by simp, ?_⟩
      rw [funext fun p => (hd p).fderiv]
      exact (ih _ (regularDiv_smooth (contDiff_deriv_top hf))
        (regularDiv_even (contDiff_deriv_top hf) (even_deriv_odd hev))).smul
        (innerSL ℝ (E := Space3)).contDiff
  exact fun n => h n f hf heven

private def signedMonopoleMark (I : Band) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  g (I.center+r/2) - g (I.center-r/2)

private theorem signedMonopoleMark_odd (I : Band) (g : ℝ → ℝ) :
    Function.Odd (signedMonopoleMark I g) := by
  intro r
  rw [signedMonopoleMark, neg_div, ← sub_eq_add_neg, sub_neg_eq_add, signedMonopoleMark, neg_sub]

private theorem signedMonopoleMark_smooth (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (signedMonopoleMark I g) :=
  (hg.comp (contDiff_const.add (contDiff_id.div_const 2))).sub
    (hg.comp (contDiff_const.sub (contDiff_id.div_const 2)))

private def regularMonopoleMark (I : Band) (g : ℝ → ℝ) (p : Space3) : ℝ :=
  regularDiv (signedMonopoleMark I g) ‖p‖

private theorem regularMonopoleMark_eq (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {p : Space3} (hp : p ≠ 0) :
    regularMonopoleMark I g p = signedMonopoleMark I g ‖p‖ / ‖p‖ := by
  apply (eq_div_iff (norm_ne_zero_iff.mpr hp)).mpr
  rw [mul_comm]
  simpa only [regularMonopoleMark, signedMonopoleMark, zero_div, add_zero, sub_zero, sub_self] using
    mul_regularDiv (signedMonopoleMark_smooth I hg) ‖p‖

private theorem regularMonopoleMark_smooth (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (regularMonopoleMark I g) :=
  flatCone_even_radial_smooth (regularDiv_smooth (signedMonopoleMark_smooth I hg))
    (regularDiv_even (signedMonopoleMark_smooth I hg) (signedMonopoleMark_odd I g))

private theorem regularMonopoleMark_compact (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) : HasCompactSupport (regularMonopoleMark I g) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space3) (2*I.width))
  intro p hp
  have hr : 2*I.width < ‖p‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hpos : 0 < ‖p‖ := (show 0 < 2*I.width by have h := I.inside.1; positivity).trans hr
  rw [regularMonopoleMark_eq I hg (norm_ne_zero_iff.mp hpos.ne'), signedMonopoleMark]
  have h₁ : g (I.center+‖p‖/2) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have hh := (hs h).2
    unfold Band.B at hh
    linarith
  have h₂ : g (I.center-‖p‖/2) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have hh := (hs h).1
    unfold Band.A at hh
    linarith
  rw [h₁, h₂, sub_self, zero_div]

private def regularMonopoleTest (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) : Test :=
  (regularMonopoleMark_compact I hg hs).toSchwartzMap (regularMonopoleMark_smooth I hg)

/-- The physical marked label for a general smooth monopole supported in
the open band, including the case where the trace crosses the mark radius. -/
def scalarMonopoleFullBandLabel (H : Harmonics) (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) : Label :=
  let A := H.atMode scalarMonopoleMode 0
  ((0, A • regularMonopoleTest I hg hs),
    (0, (-A / 2) • regularMonopoleTest I (contDiff_deriv_top hg) (tsupport_deriv_subset.trans hs)))

/-- Both signed radial quadratures of the same compact Schwartz label, and
all its smooth-energy orders, at the physical Cauchy mark. -/
theorem scalarMonopoleFullBandLabel_data (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    let z := scalarMonopoleFullBandLabel H I hg hs
    let y := energyData c z
    let A := H.atMode scalarMonopoleMode 0
    Amplitude (amplitude c.hbar z) ∧ SmoothEnergy y ∧
      ∀ p : Space3, p ≠ 0 →
        position y sc p = A * ((g (I.center+‖p‖/2) - g (I.center-‖p‖/2)) / ‖p‖) ∧
        velocity y sc p = (-A / 2) *
          ((deriv g (I.center+‖p‖/2) - deriv g (I.center-‖p‖/2)) / ‖p‖) := by
  dsimp only
  refine ⟨amplitude_valid c.quantum _, Canonical.CarrierLabels.smoothLabels c _, ?_⟩
  intro p hp
  obtain ⟨hq, hv⟩ := Canonical.CarrierLabels.readLabel c (scalarMonopoleFullBandLabel H I hg hs) sc
  rw [hq, hv]
  change _ * regularMonopoleMark I g p = _ ∧ _ * regularMonopoleMark I (deriv g) p = _
  rw [regularMonopoleMark_eq I hg hp, regularMonopoleMark_eq I (contDiff_deriv_top hg) hp]
  exact ⟨rfl, rfl⟩

end QG.Scalar.Laboratory
