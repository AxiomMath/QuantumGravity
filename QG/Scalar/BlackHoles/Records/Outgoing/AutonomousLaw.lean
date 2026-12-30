import QG.Canonical.BlackHoles.PoweredRequest
import QG.Scalar.BlackHoles.Records.Memory.Flagged

/-! Exact energy-law conservation and positivity for the actual autonomous engine. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate ComplexOrder ENNReal

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- The total spectral law on the initial column is constant throughout the clock test. -/
theorem autonomous_clock_law (Y : Engine E) (U : Iso Letters x.H) (u : Letters.E) :
    ∀ t ∈ Set.Icc (0 : ℝ) Y.stop,
      Y.total.law (Y.atTime t (U u)) = Y.total.law (Y.atTime 0 (U u)) :=
  fun t _ => Canonical.BH.Driven.poweredAtTimeLaw Y (U u) t 0

theorem dial_phase_difference (a b q : ℝ) :
    conj (cis (a * q)) * cis (b * q) = cis ((b - a) * q) := by
  rw [cis, cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- The compressed control reads the nonnegative schedule form on the full
finite Fourier sum. The positive phase on the ket gives the signed difference
`modePrice j - modePrice i` in the compressed matrix entry. -/
theorem autonomous_control_form (Y : Engine E)
    (u : Fin (dimension R Y.dial.T) → E.kit.H.E) :
    let v := ∑ i, Y.parts.pair (u i) (ket i)
    let f := fun q : ℝ => ∑ i : Fin (dimension R Y.dial.T),
      cis (modePrice Y.dial.T i.val * q) • u i
    ev v Y.control = Y.dial.T⁻¹ • (∫ q in (0 : ℝ)..Y.dial.T, ev (f q) (Y.schedule q)) := by
  let T := Y.dial.T
  let f (q : ℝ) := ∑ i : Fin (dimension R T), cis (modePrice T i.val * q) • u i
  let g (i j : Fin (dimension R T)) (q : ℝ) :=
    cis ((modePrice T j.val - modePrice T i.val) * q) • Y.schedule q (u j)
  let h (i j : Fin (dimension R T)) (q : ℝ) := ⟪u i, g i j q⟫_ℂ
  have hs := Y.positive.2.1
  have hgc (i j : Fin (dimension R T)) : Continuous (g i j) := by
    dsimp only [g, cis]
    fun_prop
  have hhc (i j : Fin (dimension R T)) : Continuous (h i j) :=
    continuous_const.inner (𝕜 := ℂ) (hgc i j)
  have hterm (i j : Fin (dimension R T)) :
      ⟪u i, cutoff Y.schedule T i.val j.val (u j)⟫_ℂ =
        T⁻¹ • (∫ q in (0 : ℝ)..T, h i j q) := by
    change ⟪u i, T⁻¹ • (∫ q in (0 : ℝ)..T, g i j q)⟫_ℂ = _
    rw [← Complex.coe_smul, inner_smul_right]
    have hgi : IntervalIntegrable (g i j) volume 0 T := (hgc i j).intervalIntegrable 0 T
    have he := (innerSL ℂ (u i)).intervalIntegral_comp_comm hgi
    change (∫ q in (0 : ℝ)..T, h i j q) = ⟪u i, ∫ q in (0 : ℝ)..T, g i j q⟫_ℂ at he
    rw [he, ← Complex.coe_smul, smul_eq_mul]
  have hf (q : ℝ) : ev (f q) (Y.schedule q) = ∑ i, ∑ j, h i j q := by
    simp only [f, ev, map_sum, sum_inner, inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [h, g, map_smul, inner_smul_left, inner_smul_right]
    rw [mul_left_comm, ← mul_assoc, dial_phase_difference]
  dsimp only
  change ev (∑ i, Y.parts.pair (u i) (ket i)) Y.control = T⁻¹ • (∫ q in (0 : ℝ)..T, ev (f q) (Y.schedule q))
  calc
    _ = ∑ i, ∑ j, ⟪u i, cutoff Y.schedule T i.val j.val (u j)⟫_ℂ := by
      simp only [ev, map_sum, sum_inner, inner_sum, Y.compressed]
      rw [Finset.sum_comm]
    _ = T⁻¹ • (∑ i, ∑ j, ∫ q in (0 : ℝ)..T, h i j q) := by
      simp only [hterm, Finset.smul_sum]
      rfl
    _ = _ := by
      have hsum : (∫ q in (0 : ℝ)..T, ∑ i, ∑ j, h i j q) =
          ∑ i, ∑ j, ∫ q in (0 : ℝ)..T, h i j q := by
        rw [intervalIntegral.integral_finsetSum (fun i _ =>
          (continuous_finsetSum _ fun j _ => hhc i j).intervalIntegrable 0 T)]
        exact Finset.sum_congr rfl fun i _ =>
          intervalIntegral.integral_finsetSum (fun j _ => (hhc i j).intervalIntegrable 0 T)
      simp_rw [hf, hsum]

theorem autonomous_control_quadratic_nonneg (Y : Engine E) (v : Y.H.E) :
    0 ≤ (ev v Y.control).re := by
  let b := EuclideanSpace.basisFun (Fin (dimension R Y.dial.T)) ℂ
  let u (i : Fin (dimension R Y.dial.T)) := schmidtSlice (swapLegs Y.parts) v (ket i)
  let f (q : ℝ) := ∑ i : Fin (dimension R Y.dial.T),
    cis (modePrice Y.dial.T i.val * q) • u i
  have hv : v = ∑ i, Y.parts.pair (u i) (ket i) := schmidtSlice_reconstruct (swapLegs Y.parts) b v
  have hf : Continuous f := by
    dsimp only [f, cis]
    fun_prop
  have hs := Y.positive.2.1
  have hg : Continuous (fun q => ev (f q) (Y.schedule q)) := by
    unfold ev
    fun_prop
  have hform := autonomous_control_form Y u
  change ev (∑ i, Y.parts.pair (u i) (ket i)) Y.control = Y.dial.T⁻¹ • (∫ q in (0 : ℝ)..Y.dial.T,
    ev (f q) (Y.schedule q)) at hform
  rw [← hv] at hform
  have hgi : IntervalIntegrable (fun q => ev (f q) (Y.schedule q)) volume 0 Y.dial.T :=
    hg.intervalIntegrable 0 Y.dial.T
  have hre := Complex.reCLM.intervalIntegral_comp_comm hgi
  simp only [Complex.reCLM_apply] at hre
  rw [hform, ← Complex.coe_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← hre]
  refine mul_nonneg (inv_nonneg.mpr Y.dial.pos.le) (intervalIntegral.integral_nonneg_of_forall Y.dial.pos.le ?_)
  intro q
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (Y.positive.1 q)).re_inner_nonneg_right (f q)

theorem autonomous_tick_quadratic_nonneg (Y : Engine E) (v : Y.H.E) :
    0 ≤ (ev v (Y.parts.right.pull (tick Y.dial))).re := by
  have hterm (j : Fin (dimension R Y.dial.T)) :
      0 ≤ (ev v (Y.parts.right.pull (modePrice Y.dial.T j.val • diag j))).re := by
    have hp : IsStarProjection ((swapLegs Y.parts).left.pull (diag j)) :=
      split_left_projection (swapLegs Y.parts)
        (InnerProductSpace.isStarProjection_rankOne_self ((EuclideanSpace.basisFun _ ℂ).norm_eq_one j))
    change IsStarProjection (Y.parts.right.pull (diag j)) at hp
    rw [← Complex.coe_smul, map_smul, ev, smul_apply, inner_smul_right, ← ev, projectionEv hp,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    have hT := Y.dial.pos
    unfold modePrice
    positivity
  rw [tick, map_sum]
  simp only [ev, sum_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => hterm j

/-- On a field, equipment and dial product vector the base spectral law is
the scaled convolution of the field and equipment laws, with the dial norm
squared as its mass factor. -/
private theorem autonomous_base_pair_law (Y : Engine E) (v : x.H.E)
    (w : E.kit.equipment.E) (a : Y.dial.H.E) :
    Y.base.law (Y.parts.pair (E.kit.split.pair v w) a) =
      ENNReal.ofReal (‖a‖ ^ 2) •
        Measure.map (fun z : ℝ × ℝ => (c.length / c.hbar) * (z.1 + z.2))
          ((x.D.energy.law v).prod (E.kit.A.law w)) := by
  let k (z : ℝ × ℝ) := (c.length / c.hbar) * (z.1 + z.2)
  let μ := (x.D.energy.law v).prod (E.kit.A.law w)
  let := x.D.energy.finite v
  let := E.kit.A.finite w
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure ((x.D.energy.law v).prod (E.kit.A.law w)))
  let : IsFiniteMeasure (μ.map k) := μ.isFiniteMeasure_map k
  let : IsFiniteMeasure (ENNReal.ofReal (‖a‖ ^ 2) • μ.map k) :=
    (μ.map k).smul_finite ENNReal.ofReal_ne_top
  let := Y.base.finite (Y.parts.pair (E.kit.split.pair v w) a)
  change Y.base.law (Y.parts.pair (E.kit.split.pair v w) a) = ENNReal.ofReal (‖a‖ ^ 2) • μ.map k
  apply forwardDetermines (show (0 : ℝ) < 1 by exact zero_lt_one)
  intro t
  have hk : Measurable k := by dsimp only [k]; fun_prop
  have hphase (z : ℝ × ℝ) : forward 1 t (k z) =
      forward c.hbar (c.length * t) z.1 * forward c.hbar (c.length * t) z.2 := by
    simp only [k, forward, div_one, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [← boundedDiag Y.base (forwardBB 1 t), Y.sum, E.kit.action, Realized.wait, x.D.wait,
    Y.parts.inner, E.kit.split.inner, boundedDiag x.D.energy (forwardBB _ _),
    boundedDiag E.kit.A (forwardBB _ _), integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
    integral_map_of_stronglyMeasurable hk (forwardBB 1 t).1.stronglyMeasurable]
  simp_rw [hphase]
  rw [integral_prod_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.coe_smul, smul_eq_mul, mul_comm]

/-- The free base has no negative spectral projection. -/
theorem autonomous_base_nonnegative (Y : Engine E) : Y.base.nonnegative := by
  have hpair (v : x.H.E) (w : E.kit.equipment.E) (a : Y.dial.H.E) :
      Y.base.P (Set.Iio 0) (Y.parts.pair (E.kit.split.pair v w) a) = 0 := by
    apply (lawZero Y.base measurableSet_Iio _).mp
    rw [autonomous_base_pair_law Y]
    let k (z : ℝ × ℝ) := (c.length / c.hbar) * (z.1 + z.2)
    let μ := (x.D.energy.law v).prod (E.kit.A.law w)
    let := x.D.energy.finite v
    let := E.kit.A.finite w
    have hk : Measurable k := by dsimp only [k]; fun_prop
    have hkSet : MeasurableSet {z | 0 ≤ k z} := measurableSet_le measurable_const hk
    have hpos : ∀ᵐ z ∂μ, 0 ≤ k z := by
      apply (Measure.ae_prod_iff_ae_ae hkSet).mpr
      filter_upwards [positiveAE x.D.positive v] with e₁ he₁
      filter_upwards [positiveAE E.kit.nonnegative w] with e₂ he₂
      exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) c.quantum.le) (add_nonneg he₁ he₂)
    have hmap : ∀ᵐ e ∂μ.map k, 0 ≤ e :=
      (ae_map_iff hk.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr hpos
    have hmass := Measure.ae_smul_measure hmap (ENNReal.ofReal (‖a‖ ^ 2))
    simp only [ae_iff, not_le] at hmass
    exact hmass
  change Y.base.P (Set.Iio 0) = 0
  apply onTotal (pairTotal Y.parts)
  rintro ⟨u, a⟩
  have ha : (Y.base.P (Set.Iio 0)).comp (pairWith Y.parts a) = 0 := by
    apply onTotal (pairTotal E.kit.split)
    rintro ⟨v, w⟩
    exact hpair v w a
  exact DFunLike.congr_fun ha u

/-- Positivity of the actual unbounded total spectrum follows from the
nonnegative free base and both autonomous bounded form terms on its graph. -/
theorem autonomous_total_nonnegative (Y : Engine E) : Y.total.nonnegative := by
  apply (QG.Spectral.nonnegative_iff Y.total).mpr
  intro v w hw
  have hb := (QG.Spectral.nonnegative_iff Y.base).mp (autonomous_base_nonnegative Y) _ _ ((Y.aut v w).mp hw)
  have ht := autonomous_tick_quadratic_nonneg Y v
  have hc := autonomous_control_quadratic_nonneg Y v
  unfold ev at ht hc
  simp only [inner_sub_right, Complex.sub_re] at hb
  linarith only [hb, ht, hc]

end QG.Scalar.Records
