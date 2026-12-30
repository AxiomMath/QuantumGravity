import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAmplitude
import QG.Scalar.Measurements.Area.Multipoles.DipolePairing

/-! The quadrupole inverse pairing on the original marked annular tests. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate InnerProductSpace Interval

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

open private plane phaseSlope phaseSlope_le plane_norm phaseTime phaseTime_norm
  phaseTime_continuous annularScalar annularScalar_cutoff continuous_spatial_slice
  integrable_of_support_ball free_scalar_position fourierFactor dipole_mark_characteristic_eq
  from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private positive_fourier_integral conj_cis dipole_density_constant dipole_fourier_constant
  from QG.Scalar.Measurements.Area.Multipoles.DipolePairing

private def angularWeight (H : Harmonics) (i : Fin 5) : C(Angle, ℂ) :=
  ⟨fun n => (H.atMode (scalarQuadrupoleMode i) n.val : ℂ),
    Complex.continuous_ofReal.comp ((H.smooth 2 i 0).continuous.comp continuous_subtype_val)⟩

private theorem angularWeight_apply (H : Harmonics) (i : Fin 5) (n : Angle) :
    angularWeight H i n = (H.atMode (scalarQuadrupoleMode i) n.val : ℂ) := rfl

private theorem angularWeight_continuous (H : Harmonics) (i : Fin 5) :
    Continuous (angularWeight H i) := (angularWeight H i).continuous

private def angularWeightBound (H : Harmonics) (i : Fin 5) : ℝ := ‖angularWeight H i‖

private theorem angularWeight_le (H : Harmonics) (i : Fin 5) (n : Angle) :
    ‖angularWeight H i n‖ ≤ angularWeightBound H i := ContinuousMap.norm_coe_le_norm _ _

private def quadrupoleConeKernel (H : Harmonics) (i : Fin 5) (k : Space3) (T r : ℝ) : ℂ :=
  phaseTime k (T-r) * ((r : ℂ) * scalarQuadrupolePlane H i k r)

private def angularMoment (H : Harmonics) (i : Fin 5) (m : ℕ) (k : Space3) (r : ℝ) : ℂ :=
  ∫ n : Angle, angularWeight H i n * (phaseSlope k n ^ m * plane k (r • n.val)) ∂solid

private theorem angularMoment_zero (H : Harmonics) (i : Fin 5) (k : Space3) (r : ℝ) :
    angularMoment H i 0 k r = scalarQuadrupolePlane H i k r := by
  simp only [angularMoment, scalarQuadrupolePlane, angularWeight_apply, pow_zero, one_mul]

private theorem angularMoment_integrand_le (H : Harmonics) (i : Fin 5) (m : ℕ)
    (k : Space3) (r : ℝ) (n : Angle) :
    ‖angularWeight H i n * (phaseSlope k n ^ m * plane k (r • n.val))‖ ≤
      angularWeightBound H i * ‖k‖ ^ m := by
  simp only [norm_mul, norm_pow, plane_norm, mul_one]
  exact mul_le_mul (angularWeight_le H i n)
    (pow_le_pow_left₀ (norm_nonneg _) (phaseSlope_le k n) m) (by positivity) (by
      unfold angularWeightBound; positivity)

private theorem angularMoment_le (H : Harmonics) (i : Fin 5) (m : ℕ)
    (k : Space3) (r : ℝ) :
    ‖angularMoment H i m k r‖ ≤ angularWeightBound H i * ‖k‖ ^ m * solid.real univ := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  exact norm_integral_le_of_norm_le_const (ae_of_all _ (angularMoment_integrand_le H i m k r))

private theorem continuous_angularMoment (H : Harmonics) (i : Fin 5) (m : ℕ) :
    Continuous (fun p : Space3 × ℝ => angularMoment H i m p.1 p.2) := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let F (p : Space3 × ℝ) (n : Angle) :=
    angularWeight H i n * (phaseSlope p.1 n ^ m * plane p.1 (p.2 • n.val))
  have pc (p : Space3 × ℝ) : Continuous (F p) := by
    unfold F phaseSlope plane cis
    exact (angularWeight_continuous H i).mul (by fun_prop)
  have nc (n : Angle) : Continuous (fun p => F p n) := by unfold F phaseSlope plane cis; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => angularWeightBound H i * (‖p.1‖ + 1) ^ m)
    (Eventually.of_forall fun q => (pc q).aestronglyMeasurable) _ (integrable_const _)
    (ae_of_all _ fun n => (nc n).continuousAt)
  have hc : Continuous (fun p : Space3 × ℝ => ‖p.1‖) := continuous_fst.norm
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (lt_add_one ‖p.1‖)] with q hq
  exact ae_of_all _ fun n => (angularMoment_integrand_le H i m q.1 q.2 n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq.le m) (norm_nonneg _))

set_option maxHeartbeats 500000 in
private theorem angularMoment_hasDeriv (H : Harmonics) (i : Fin 5) (m : ℕ)
    (k : Space3) (r : ℝ) :
    HasDerivAt (angularMoment H i m k) (angularMoment H i (m+1) k r) r := by
  let F (u : ℝ) (n : Angle) := angularWeight H i n * (phaseSlope k n ^ m * plane k (u • n.val))
  let D (u : ℝ) (n : Angle) := angularWeight H i n * (phaseSlope k n ^ (m+1) * plane k (u • n.val))
  have hf (u : ℝ) : Continuous (F u) := by
    unfold F phaseSlope plane cis
    exact (angularWeight_continuous H i).mul (by fun_prop)
  have hd (u : ℝ) : Continuous (D u) := by
    unfold D phaseSlope plane cis
    exact (angularWeight_continuous H i).mul (by fun_prop)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (μ := solid)
    (F := F) (F' := D) (bound := fun _ => angularWeightBound H i * ‖k‖ ^ (m+1))
    (univ_mem) (Eventually.of_forall fun u => (hf u).aestronglyMeasurable)
    ((hf r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hd r).aestronglyMeasurable
    (ae_of_all _ fun n t _ => angularMoment_integrand_le H i (m+1) k t n)
    (integrable_const _) (ae_of_all _ fun n t _ => by
      have h := ((QG.Scalar.Barriers.hasDerivAt_cis ⟪k,n.val⟫_ℝ t).const_mul
        (phaseSlope k n ^ m)).const_mul (angularWeight H i n)
      simpa only [F, D, plane, phaseSlope, inner_smul_right, RCLike.ofReal_real_eq_id,
        id_eq, mul_comm, pow_succ, mul_assoc, mul_left_comm] using h)).2

private def quadrupoleConeKernelD (H : Harmonics) (i : Fin 5) (k : Space3) (T r : ℝ) : ℂ :=
  phaseTime k (T-r) * (angularMoment H i 0 k r + (r : ℂ) *
    (angularMoment H i 1 k r + (Complex.I * (‖k‖ : ℂ)) * angularMoment H i 0 k r))

private theorem quadrupoleConeKernel_hasDeriv_direct (H : Harmonics) (i : Fin 5)
    (k : Space3) (T r : ℝ) :
    HasDerivAt (quadrupoleConeKernel H i k T) (quadrupoleConeKernelD H i k T r) r := by
  have ha : HasDerivAt (fun t : ℝ => T-t) (-1) r := by
    simpa only [Pi.sub_apply] using ((hasDerivAt_id' r).const_sub T)
  have hp := (QG.Scalar.Barriers.hasDerivAt_cis (-‖k‖) (T-r)).scomp r ha
  have hs := (hasDerivAt_id' r).ofReal_comp.mul (angularMoment_hasDeriv H i 0 k r)
  have h := hp.mul hs
  have he : quadrupoleConeKernel H i k T =
      fun t => cis (-‖k‖ * (T-t)) * ((t : ℂ) * angularMoment H i 0 k t) := by
    funext t
    rw [quadrupoleConeKernel, angularMoment_zero, phaseTime]
  rw [he]
  apply h.congr_deriv
  simp only [quadrupoleConeKernelD, phaseTime, Function.comp_apply, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_one, Nat.zero_add, Pi.mul_apply]
  ring

private theorem continuous_quadrupoleConeKernel (H : Harmonics) (i : Fin 5) (T : ℝ) :
    Continuous (fun p : Space3 × ℝ => quadrupoleConeKernel H i p.1 T p.2) := by
  have hp : Continuous (fun p : Space3 × ℝ => phaseTime p.1 (T-p.2)) :=
    phaseTime_continuous.comp (by fun_prop : Continuous (fun p : Space3 × ℝ => (p.1, T-p.2)))
  simp only [quadrupoleConeKernel, ← angularMoment_zero]
  change Continuous ((fun p : Space3 × ℝ => phaseTime p.1 (T-p.2)) *
    ((Complex.ofReal ∘ Prod.snd) * fun p => angularMoment H i 0 p.1 p.2))
  exact hp.mul ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_angularMoment H i 0))

private theorem continuous_quadrupoleConeKernelD (H : Harmonics) (i : Fin 5) (T : ℝ) :
    Continuous (fun p : Space3 × ℝ => quadrupoleConeKernelD H i p.1 T p.2) := by
  have hp : Continuous (fun p : Space3 × ℝ => phaseTime p.1 (T-p.2)) :=
    phaseTime_continuous.comp (by fun_prop : Continuous (fun p : Space3 × ℝ => (p.1, T-p.2)))
  have hi : Continuous (fun p : Space3 × ℝ => Complex.I * (‖p.1‖ : ℂ)) := by fun_prop
  exact hp.mul ((continuous_angularMoment H i 0).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul
      ((continuous_angularMoment H i 1).add (hi.mul (continuous_angularMoment H i 0)))))

private theorem quadrupoleConeKernelD_le (H : Harmonics) (i : Fin 5) (k : Space3)
    (T r R : ℝ) (hr : |r| ≤ R) :
    ‖quadrupoleConeKernelD H i k T r‖ ≤
      (1 + 2 * R * ‖k‖) * angularWeightBound H i * solid.real univ := by
  have hM : 0 ≤ angularWeightBound H i := norm_nonneg _
  have hs : 0 ≤ solid.real univ := measureReal_nonneg
  have h0 : ‖angularMoment H i 0 k r‖ ≤ angularWeightBound H i * solid.real univ := by
    simpa using angularMoment_le H i 0 k r
  have h1 : ‖angularMoment H i 1 k r‖ ≤ angularWeightBound H i * ‖k‖ * solid.real univ := by
    simpa using angularMoment_le H i 1 k r
  unfold quadrupoleConeKernelD
  rw [norm_mul, phaseTime_norm, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hN : ‖Complex.I * (‖k‖ : ℂ) * angularMoment H i 0 k r‖ ≤
      ‖k‖ * (angularWeightBound H i * solid.real univ) := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg k)]
    exact mul_le_mul_of_nonneg_left h0 (norm_nonneg k)
  calc
    _ ≤ angularWeightBound H i * solid.real univ +
        R * (angularWeightBound H i * ‖k‖ * solid.real univ +
          ‖k‖ * (angularWeightBound H i * solid.real univ)) := by
      exact add_le_add h0 (mul_le_mul hr ((norm_add_le _ _).trans (add_le_add h1 hN))
        (norm_nonneg _) ((abs_nonneg r).trans hr))
    _ = _ := by ring

private theorem inverseReal_quadrupole_integral (H : Harmonics) (i : Fin 5)
    {u : Space3 → ℂ} (hu : Integrable u) (r : ℝ) :
    r * (∫ n : Angle, inverseReal u (r • n.val) * H.atMode (scalarQuadrupoleMode i) n.val ∂solid) =
      (2 * Real.pi) ^ (-3/2 : ℝ) *
        (∫ k, ((r : ℂ) * scalarQuadrupolePlane H i k r) * u k ∂(volume : Measure Space3)).re := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let K (k : Space3) (n : Angle) := (angularWeight H i n * plane k (r • n.val)) * u k
  have hk : Continuous (fun p : Space3 × Angle => angularWeight H i p.2 * plane p.1 (r • p.2.val)) := by
    unfold plane cis
    exact ((angularWeight_continuous H i).comp continuous_snd).mul (by fun_prop)
  have hK : Integrable (Function.uncurry K) ((volume : Measure Space3).prod solid) := by
    apply (hu.norm.mul_prod (integrable_const (angularWeightBound H i) (μ := solid))).mono'
      (hk.aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_fst)
    exact ae_of_all _ fun p => by
      change ‖(angularWeight H i p.2 * plane p.1 (r • p.2.val)) * u p.1‖ ≤ _
      simp only [norm_mul, plane_norm, mul_one]
      rw [mul_comm ‖u p.1‖]
      exact mul_le_mul_of_nonneg_right (angularWeight_le H i p.2) (norm_nonneg _)
  have hpt (n : Angle) :
      inverseReal u (r • n.val) * H.atMode (scalarQuadrupoleMode i) n.val =
        (2 * Real.pi) ^ (-3/2 : ℝ) * (∫ k, K k n ∂(volume : Measure Space3)).re := by
    unfold inverseReal
    change _ * (∫ k, plane k (r • n.val) * u k ∂(volume : Measure Space3)).re * _ = _
    simp only [K, mul_assoc, integral_const_mul, angularWeight_apply, Complex.re_ofReal_mul]
    ring
  have hRe : (∫ n : Angle, (∫ k, K k n).re ∂solid) =
      (∫ n : Angle, ∫ k, K k n ∂volume ∂solid).re := by
    simpa only [RCLike.re_eq_complex_re, Function.uncurry] using
      (integral_re (𝕜 := ℂ) hK.integral_prod_right)
  have hinner (k : Space3) :
      (r : ℂ) * (∫ n : Angle, K k n ∂solid) = ((r : ℂ) * scalarQuadrupolePlane H i k r) * u k := by
    simp only [K, ← mul_assoc, integral_mul_const, scalarQuadrupolePlane, angularWeight_apply]
  simp_rw [hpt]
  rw [integral_const_mul, hRe, ← integral_integral_swap hK, ← mul_left_comm,
    ← Complex.re_ofReal_mul, ← integral_const_mul]
  simp_rw [hinner]

/-- Exact oscillatory superposition of the fixed-mark quadrupole trace. -/
private theorem flatScalarQuadrupole_annular_eq (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) {z : Amp} (hz : Annular z) (r : ℝ) :
    flatScalarModeTrace c H I z (scalarQuadrupoleMode i) r =
      fourierFactor * (∫ k, quadrupoleConeKernel H i k (2*I.center) r *
        annularScalar c z k ∂(volume : Measure Space3)).re := by
  let s := 2 * I.center - r
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  have hp : Continuous (fun k : Space3 => phaseTime k s) :=
    continuous_spatial_slice (F := fun p => phaseTime p.1 p.2) phaseTime_continuous s
  let f (k : Space3) := phaseTime k s * annularScalar c z k
  have hi : Integrable f := integrable_of_support_ball (b := b) (hp.mul hc)
    (fun k hk => by simp only [f, hb k hk, mul_zero])
  unfold flatScalarModeTrace readScalar
  simp_rw [free_scalar_position c hz]
  have he :
      (∫ n : Angle, (2 * inverseReal f (r • n.val)) * H.atMode (scalarQuadrupoleMode i) n.val ∂solid) =
        2 * ∫ n : Angle, inverseReal f (r • n.val) * H.atMode (scalarQuadrupoleMode i) n.val ∂solid := by
    simp only [mul_assoc, integral_const_mul]
  change r * (∫ n : Angle, (2 * inverseReal f (r • n.val)) *
    H.atMode (scalarQuadrupoleMode i) n.val ∂solid) = _
  rw [he, mul_left_comm, inverseReal_quadrupole_integral H i hi, fourierFactor, mul_assoc]
  congr 2
  apply congrArg Complex.re
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    unfold quadrupoleConeKernel f phaseTime s
    ring

private theorem flatScalarQuadrupole_annular_hasDeriv (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) {z : Amp} (hz : Annular z) (r : ℝ) :
    HasDerivAt (flatScalarModeTrace c H I z (scalarQuadrupoleMode i))
      (fourierFactor * (∫ k, quadrupoleConeKernelD H i k (2*I.center) r *
        annularScalar c z k ∂(volume : Measure Space3)).re) r := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  let T := 2 * I.center
  let R := |r| + 1
  let F (t : ℝ) (k : Space3) := quadrupoleConeKernel H i k T t * annularScalar c z k
  let D (t : ℝ) (k : Space3) := quadrupoleConeKernelD H i k T t * annularScalar c z k
  let C (k : Space3) := (1 + 2 * R * ‖k‖) * angularWeightBound H i * solid.real univ *
    ‖annularScalar c z k‖
  have hf (t : ℝ) : Continuous (F t) :=
    (continuous_spatial_slice (continuous_quadrupoleConeKernel H i T) t).mul hc
  have hd (t : ℝ) : Continuous (D t) :=
    (continuous_spatial_slice (continuous_quadrupoleConeKernelD H i T) t).mul hc
  have hC : Integrable C := by
    have h : Continuous C := by
      unfold C
      exact ((by fun_prop : Continuous (fun k : Space3 =>
        (1 + 2 * R * ‖k‖) * angularWeightBound H i * solid.real univ))).mul hc.norm
    exact h.integrable_of_hasCompactSupport <| HasCompactSupport.intro
      (isCompact_closedBall (0 : Space3) b) fun k hk => by
        have hk' : b < ‖k‖ := by simpa using hk
        simp [C, hb k hk']
  have hbound : ∀ᵐ k ∂(volume : Measure Space3), ∀ t ∈ Metric.ball r 1, ‖D t k‖ ≤ C k :=
    ae_of_all _ fun k t ht => by
      have htr : |t-r| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
      have htR : |t| ≤ R := by
        rw [show t = r + (t-r) by ring]
        exact (abs_add_le _ _).trans (add_le_add (le_refl _) htr.le)
      change ‖quadrupoleConeKernelD H i k T t * annularScalar c z k‖ ≤ C k
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (quadrupoleConeKernelD_le H i k T t R htR) (norm_nonneg _)
  have hi : Integrable (F r) := integrable_of_support_ball (b := b) (hf r)
    (fun k hk => by simp only [F, hb k hk, mul_zero])
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := D) (bound := C) (Metric.ball_mem_nhds r zero_lt_one)
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) hi
    (hd r).aestronglyMeasurable hbound hC
    (ae_of_all _ fun k t _ => (quadrupoleConeKernel_hasDeriv_direct H i k T t).mul_const
      (annularScalar c z k))).2
  have he : flatScalarModeTrace c H I z (scalarQuadrupoleMode i) =
      fun t => fourierFactor * (∫ k, F t k ∂(volume : Measure Space3)).re :=
    funext fun t => flatScalarQuadrupole_annular_eq c H I i hz t
  rw [he]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h).const_mul fourierFactor


private def quadrupoleBandKernel (H : Harmonics) (i : Fin 5) (k : Space3)
    (I : Band) (g : ℝ → ℝ) : ℂ :=
  (solid.real univ : ℂ) * (H.atMode (scalarQuadrupoleMode i) (‖k‖⁻¹ • k) : ℂ) *
    cis (-(‖k‖ * (2*I.center))) * (Real.sqrt (2*Real.pi) : ℂ) *
      conj (transform1 (scalarQuadrupoleLine I g) (2*‖k‖))

private theorem quadrupoleConeKernel_flux (H : Harmonics) (i : Fin 5) {k : Space3}
    (hk : k ≠ 0) (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) :
    (∫ r in Ioi (0 : ℝ), deriv (quadrupoleConeKernel H i k (2*I.center)) r * (g r : ℂ)) =
      quadrupoleBandKernel H i k I g := by
  have hT : 0 ≤ 2 * I.center := by linarith [I.inside.1, I.inside.2]
  have hf := positive_fourier_integral (scalarQuadrupoleLine_integrable I hg hs) ‖k‖
  have hline : (∫ r, cis (2 * ‖k‖ * r) * (scalarQuadrupoleLine I g r : ℂ)) =
      ∫ r in 0..(2*I.center), cis (‖k‖ * (2*r)) *
        (scalarQuadrupoleRadialProfile (2*I.center) g r : ℂ) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      by_cases hr : r ∈ Ioc (0 : ℝ) (2*I.center)
      · simp only [scalarQuadrupoleLine, indicator_of_mem hr]
        congr 2
        ring
      · simp [scalarQuadrupoleLine, indicator_of_notMem hr]
  rw [hline] at hf
  change (∫ r in Ioi (0 : ℝ), deriv
    (fun t => cis (-‖k‖ * (2*I.center-t)) * ((t : ℂ) * scalarQuadrupolePlane H i k t)) r *
      (g r : ℂ)) = _
  rw [scalarQuadrupoleCanonicalPlane_flux H i hk I hg.continuous hs, hf, dipole_mark_characteristic_eq]
  unfold quadrupoleBandKernel
  rw [mul_neg]
  ring

private theorem flatScalarQuadrupole_annular_flux (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) {z : Amp} (hz : Annular z) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) :
    let f := fun r => deriv (flatScalarModeTrace c H I z
      (scalarQuadrupoleMode i)) r * g r
    IntegrableOn f (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), f r) =
        fourierFactor * (∫ k, quadrupoleBandKernel H i k I g *
          annularScalar c z k ∂(volume : Measure Space3)).re := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  let T := 2 * I.center
  let μ := (volume : Measure Space3)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (k : Space3) (r : ℝ) := (quadrupoleConeKernelD H i k T r * annularScalar c z k) * (g r : ℂ)
  have hFc : Continuous (Function.uncurry F) :=
    ((continuous_quadrupoleConeKernelD H i T).mul (hc.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (hg.continuous.comp continuous_snd))
  have hP : Integrable (Function.uncurry F) (μ.prod (volume : Measure ℝ)) := by
    apply hFc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro ((isCompact_closedBall (0 : Space3) b).prod isCompact_Icc)
    intro p hp
    change ¬(p.1 ∈ Metric.closedBall (0 : Space3) b ∧ p.2 ∈ Icc I.A I.B) at hp
    by_cases hk : b < ‖p.1‖
    · simp [F, Function.uncurry, hb p.1 hk]
    · have hr : p.2 ∉ Icc I.A I.B := fun h => hp ⟨by simpa using le_of_not_gt hk, h⟩
      have h0 : g p.2 = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hr (Ioo_subset_Icc_self (hs h)))
      simp [F, Function.uncurry, h0]
  have hPn : Integrable (Function.uncurry F) (μ.prod ν) :=
    hP.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hi : Integrable (fun r => ∫ k, F k r ∂μ) ν := hPn.integral_prod_right
  have hRe : Integrable (fun r => fourierFactor * (∫ k, F k r ∂μ).re) ν :=
    (Complex.reCLM.integrable_comp hi).const_mul _
  have htime (r : ℝ) :
      deriv (flatScalarModeTrace c H I z (scalarQuadrupoleMode i)) r * g r =
        fourierFactor * (∫ k, F k r ∂μ).re := by
    rw [(flatScalarQuadrupole_annular_hasDeriv c H I i hz r).deriv]
    simp only [F, μ, integral_mul_const]
    rw [mul_comm _ (g r : ℂ), Complex.re_ofReal_mul]
    ring
  have hspace (k : Space3) :
      (∫ r, F k r ∂ν) = quadrupoleBandKernel H i k I g *
        annularScalar c z k := by
    by_cases hk : k = 0
    · subst k
      simp [F, annularScalar]
    · have hF : F k = fun r => (deriv (quadrupoleConeKernel H i k T) r * (g r : ℂ)) *
          annularScalar c z k := by
        funext r
        rw [(quadrupoleConeKernel_hasDeriv_direct H i k T r).deriv]
        unfold F
        ring
      rw [hF, integral_mul_const]
      exact congrArg (· * annularScalar c z k) (quadrupoleConeKernel_flux H i hk I hg hs)
  constructor
  · change Integrable _ ν
    simpa only [htime] using hRe
  · simp_rw [htime]
    change (∫ r, fourierFactor * (∫ k, F k r ∂μ).re ∂ν) =
      fourierFactor * (∫ k, quadrupoleBandKernel H i k I g *
        annularScalar c z k ∂μ).re
    have hI := integral_re (𝕜 := ℂ) hi
    simp only [RCLike.re_eq_complex_re] at hI
    rw [integral_const_mul, hI, ← integral_integral_swap hPn]
    simp_rw [hspace]


private theorem quadrupole_integrands (c : Constants) (H : Harmonics) (I : Band) (i : Fin 5)
    (z : Amp) (g : ℝ → ℝ) (k : Space3) :
    (fourierFactor : ℂ) * (quadrupoleBandKernel H i k I g *
       annularScalar c z k) =
      (c.hbar : ℂ) * Complex.I * conj (conj (z k sc) * scalarQuadrupoleAmplitude c H I i g k sc) := by
  by_cases hk : k = 0
  · subst k
    rw [scalarQuadrupoleAmplitude_scalar]
    simp [annularScalar]
  · have hq : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hA : annularScalar c z k =
        ((c.hbar : ℂ) / (Real.sqrt (2*c.hbar*‖k‖) : ℂ)) * z k sc := by
      have h := congrArg Complex.ofReal (dipole_density_constant c ‖k‖ hq)
      push_cast at h
      rw [annularScalar, toEnergy, weightedAmp, Pi.smul_apply,
        Complex.real_smul, Complex.ofReal_mul, mul_div_right_comm, h]
    have hC := congrArg Complex.ofReal dipole_fourier_constant
    push_cast at hC
    rw [quadrupoleBandKernel, hA, scalarQuadrupoleAmplitude_scalar]
    simp only [map_mul, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal, map_ofNat,
      Complex.conj_I, conj_cis]
    calc
      _ = ((fourierFactor : ℂ) * (solid.real univ : ℂ) * (Real.sqrt (2*Real.pi) : ℂ)) *
          ((c.hbar : ℂ) / (Real.sqrt (2*c.hbar*‖k‖) : ℂ)) * z k sc *
          (H.atMode (scalarQuadrupoleMode i) (‖k‖⁻¹ • k) : ℂ) *
          cis (-(‖k‖ * (2*I.center))) * conj (transform1 (scalarQuadrupoleLine I g) (2*‖k‖)) := by ring
      _ = _ := by
        rw [hC]
        ring_nf
        simp only [Complex.I_sq]
        ring

/-- Evaluation of the signed-band integral as the physical symplectic pairing
with the reconstructed scalar dipole. This identity uses the original test
amplitude and includes the fixed-mark endpoint. -/
private theorem quadrupoleBand_pairing (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) (z : Amp) (g : ℝ → ℝ) :
    fourierFactor * (∫ k, quadrupoleBandKernel H i k I g *
      annularScalar c z k ∂(volume : Measure Space3)).re =
      c.hbar * (pairAmp z (scalarQuadrupoleAmplitude c H I i g)).im := by
  have hp : pairAmp z (scalarQuadrupoleAmplitude c H I i g) =
      ∫ k, conj (z k sc) * scalarQuadrupoleAmplitude c H I i g k sc := by
    unfold pairAmp
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      apply Finset.sum_eq_single_of_mem sc (Finset.mem_univ sc)
      intro a _ ha
      rcases a with ⟨u,v⟩ | a
      · change conj (z k (tt u v)) * scalarQuadrupoleAmplitude c H I i g k (tt u v) = 0
        simp only [scalarQuadrupoleAmplitude_tensor, mul_zero]
      · exact False.elim (ha (by cases a; rfl))
  rw [← Complex.re_ofReal_mul, ← integral_const_mul]
  simp_rw [quadrupole_integrands c H I i z g]
  rw [integral_const_mul, integral_conj, ← hp, mul_assoc]
  simp [Complex.mul_re]

/-- Full positive-ray flux for each degree-two scalar entry of a matched
annular cone variation at the original mark. -/
theorem scalarQuadrupoleAmplitude_modeFlux (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) :
    let f := fun r => deriv (Canonical.FlatCone.profile c H z U (scalarQuadrupoleMode i)) r * g r
    IntegrableOn f (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), f r) =
        c.hbar * (pairAmp z (scalarQuadrupoleAmplitude c H I i g)).im := by
  have hlocal (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      deriv (Canonical.FlatCone.profile c H z U (scalarQuadrupoleMode i)) r =
        deriv (flatScalarModeTrace c H I z (scalarQuadrupoleMode i)) r := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact flatScalarModeTrace_eq_profile hz hU rfl ht
  obtain ⟨ha, hb⟩ := flatScalarQuadrupole_annular_flux c H I i hz hg hs
  exact ⟨ha.congr_fun (fun r hr => by rw [hlocal r hr]) measurableSet_Ioi,
    ((setIntegral_congr_fun measurableSet_Ioi (fun r hr => by rw [hlocal r hr])).trans hb).trans
      (quadrupoleBand_pairing c H I i z g)⟩

end QG.Scalar.Laboratory
