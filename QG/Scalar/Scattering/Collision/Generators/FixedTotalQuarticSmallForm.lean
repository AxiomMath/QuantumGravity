import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticLargeForm

/-! The same fixed active split supplies a small form bound before taking
the common-fibre limit. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private quarticSmallBlock measurable_quarticSmallBlock from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticActiveCut
open private ae_nonzero_quartic from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticLargeForm
open private measurable_trialPairBlock from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability

local notation "μ" n => fixedTotalSpectatorMeasure 0 0 n (1,0)
local notation "SectorHilbert" n => fixedTotalOccupation (0+n) (1,0) unitOccupationTotal_future

private theorem quarticCoeff_schur_bound (n : ℕ) {κ : SpectatorShells 0 0 n → ℂ}
    (hκ : Measurable κ) {J : Shell 2 × Shell 2 → ℂ} (hJ : Measurable J)
    (hdom : ∀ᵐ z ∂μ n, ‖κ z‖ₑ ≤ ‖J (spectatorActiveShell 0 n z.1,spectatorActiveShell 0 n z.2)‖ₑ)
    {C : ℝ} (hC : 0 ≤ C)
    (hin : ∀ Q : Four, Q.1 ≤ 1 → ∀ᵐ p ∂occupationFibreMeasure 0 Q,
      (∫⁻ q, ‖J (p,q)‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal C)
    (hout : ∀ Q : Four, Q.1 ≤ 1 → ∀ᵐ q ∂occupationFibreMeasure 0 Q,
      (∫⁻ p, ‖J (p,q)‖ₑ ∂occupationFibreMeasure 0 Q) ≤ ENNReal.ofReal C)
    (u v : SectorHilbert n) (l r : Spins (2+(0+n))) :
    let F (z : SpectatorShells 0 0 n) :=
      conj (fixedTotalOccupationWave v z.2 r) * κ z * fixedTotalOccupationWave u z.1 l
    Integrable F (μ n) ∧ ‖∫ z, F z ∂μ n‖ ≤ C * ‖u‖ * ‖v‖ := by
  intro F
  let f (z : SpectatorShells 0 0 n) :=
    conj (fixedTotalOccupationWave v z.2 r) *
      J (spectatorActiveShell 0 n z.1,spectatorActiveShell 0 n z.2) * fixedTotalOccupationWave u z.1 l
  have hmF : Measurable F := ((Complex.continuous_conj.measurable.comp
    ((measurable_fixedTotalOccupationWave v r).comp measurable_snd)).mul hκ).mul
    ((measurable_fixedTotalOccupationWave u l).comp measurable_fst)
  have hbound : (∫⁻ z, ‖F z‖ₑ ∂μ n) ≤ ENNReal.ofReal (C * ‖u‖ * ‖v‖) := by
    have hx : (∫⁻ z, ‖F z‖ₑ ∂μ n) ≤ ∫⁻ z, ‖f z‖ₑ ∂μ n := by
      apply lintegral_mono_ae
      filter_upwards [hdom] with z hz
      simp only [F, f, enorm_mul]
      exact mul_le_mul' (mul_le_mul' le_rfl hz) le_rfl
    refine hx.trans ?_
    have hschur := fixedTotalSpectator_schur 0 0 n (P := (1,0)) (E := 1) le_rfl
      hJ measurable_const measurable_const hin hout
      (measurable_fixedTotalOccupationWave u l) (measurable_fixedTotalOccupationWave v r)
    simp only [lintegral_const_mul _ ((measurable_fixedTotalOccupationWave u l).enorm.pow_const 2),
      lintegral_const_mul _ ((measurable_fixedTotalOccupationWave v r).enorm.pow_const 2)] at hschur
    refine hschur.trans ?_
    have hpow (z : ℝ) (hz : 0 ≤ z) :
        (ENNReal.ofReal C * ENNReal.ofReal (z ^ 2)) ^ (1/2 : ℝ) =
          ENNReal.ofReal (Real.sqrt C * z) := by
      rw [← ENNReal.ofReal_mul hC, ← Real.sq_sqrt hC, ← mul_pow,
        ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) hz),
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    calc
      _ ≤ (ENNReal.ofReal C * ENNReal.ofReal (‖u‖ ^ 2)) ^ (1/2 : ℝ) *
          (ENNReal.ofReal C * ENNReal.ofReal (‖v‖ ^ 2)) ^ (1/2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl
          (fixedTotalOccupationWave_component_norm_le u l)) (by norm_num))
          (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl
            (fixedTotalOccupationWave_component_norm_le v r)) (by norm_num))
      _ = _ := by
        rw [hpow _ (norm_nonneg _), hpow _ (norm_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
        congr 1
        rw [show Real.sqrt C * ‖u‖ * (Real.sqrt C * ‖v‖) = (Real.sqrt C)^2 * ‖u‖ * ‖v‖ by ring,
          Real.sq_sqrt hC]
  refine ⟨⟨hmF.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
    (hbound.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  apply ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)) |>.mp
  rw [ofReal_norm]
  exact (enorm_integral_le_lintegral_enorm _).trans hbound

/-- The complement of the fixed positive rest active cut. -/
def fixedTotalQuarticSmallCoeff (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (n : ℕ)
    (i j : Spins 2) (k : Spins n) (l r : Spins (2+(0+n))) (ε : ℝ)
    (P : Four) (z : SpectatorShells 0 0 n) : ℂ :=
  if quarticActiveScale c (spectatorActiveShell 0 n z.1) ≤ ε then
    fixedTotalQuarticCoeff A c β n i j k l r P z else 0

set_option maxHeartbeats 500000 in
/-- Removing active shape scale at most ε costs at most D√(Uε) times the
product of sector norms at every full invariant mass squared at most U. -/
theorem fixedTotalQuarticSmallCoeff_form_bound (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B) (i j : Spins 2) :
    ∃ D ≥ (0 : ℝ), ∀ (U ε : ℝ), 0 < ε → U*ε ∈ Ioc (0 : ℝ) 1 →
      ∀ {P : Four} (_hP : P ∈ futureCone), invariantMass P ^ 2 ≤ U → ∀ (n : ℕ) (k : Spins n)
        (l r : Spins (2+(0+n))) (u v : SectorHilbert n),
      let F (z : SpectatorShells 0 0 n) := conj (fixedTotalOccupationWave v z.2 r) *
        fixedTotalQuarticSmallCoeff A c β n i j k l r ε P z * fixedTotalOccupationWave u z.1 l
      Integrable F (μ n) ∧ ‖∫ z, F z ∂μ n‖ ≤ D * Real.sqrt (U*ε) * ‖u‖ * ‖v‖ := by
  obtain ⟨D, hD, hrow⟩ := quarticSmallBlock_rows_shellAt A c β hβ hB i j
  refine ⟨D, hD, ?_⟩
  intro U ε hε hUε P hP hm n k l r u v
  let e (p : Shell 2) := shellAt p (invariantMass P) P
  let J (z : Shell 2 × Shell 2) := quarticSmallBlock A c β (U*ε) (e z.1) (e z.2) i j
  have he := (measurePreserving_quartic_shellAt (1,0) hP).measurable
  have hmap : Measurable (fun z : Shell 2 × Shell 2 => (e z.1,e z.2)) :=
    (he.comp measurable_fst).prodMk (he.comp measurable_snd)
  have hJ : Measurable J := by
    simpa only [J, Function.comp_def] using (measurable_quarticSmallBlock A c β hβ (U*ε) i j).comp hmap
  have hκ : Measurable (fixedTotalQuarticSmallCoeff A c β n i j k l r ε P) :=
    Measurable.ite (measurableSet_le ((measurable_quarticActiveScale c).comp
      ((measurable_spectatorActiveShell 0 n).comp measurable_fst)) measurable_const)
      (measurable_fixedTotalQuarticCoeff A c β hβ n i j k l r hP) measurable_const
  have hrows (R : Four) :
      (∀ᵐ p ∂occupationFibreMeasure 0 R, (∫⁻ q, ‖J (p,q)‖ₑ ∂occupationFibreMeasure 0 R) ≤
        ENNReal.ofReal (D * Real.sqrt (U*ε))) ∧
      (∀ᵐ q ∂occupationFibreMeasure 0 R, (∫⁻ p, ‖J (p,q)‖ₑ ∂occupationFibreMeasure 0 R) ≤
        ENNReal.ofReal (D * Real.sqrt (U*ε))) := by
    simpa only [J, quarticSmallBlock, apply_ite (fun z : ℂ => ‖z‖ₑ), enorm_zero, e,
      quarticActiveScale_shellAt _ _ hP] using hrow (U*ε) hUε R hP
  refine quarticCoeff_schur_bound n hκ hJ ?_ (mul_nonneg hD (Real.sqrt_nonneg _))
    (fun R _ => (hrows R).1) (fun R _ => (hrows R).2) u v l r
  filter_upwards [ae_nonzero_quartic n] with z hlegs
  by_cases hs : quarticActiveScale c (spectatorActiveShell 0 n z.1) ≤ ε
  · have hscale : quarticActiveScale c (e (spectatorActiveShell 0 n z.1)) ≤ U*ε := by
      dsimp only [e]
      rw [quarticActiveScale_shellAt _ _ hP]
      exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hm hε.le)
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    simp only [fixedTotalQuarticSmallCoeff, ite_eq_left hs, fixedTotalQuarticCoeff, J, quarticSmallBlock,
      ite_eq_left hscale, norm_mul, RCLike.norm_conj]
    have hin := norm_fixedTotalSpinCoeff_le_one hP hlegs.1 l (appendSpins 0 n i k)
    have hout := norm_fixedTotalSpinCoeff_le_one hP hlegs.2 r (appendSpins 0 n j k)
    let w := trialPrescribedBlock A c β 2 2 (e (spectatorActiveShell 0 n z.1))
      (e (spectatorActiveShell 0 n z.2)) i j
    change ‖fixedTotalSpinCoeff P z.2 r _‖ * ‖w‖ * ‖fixedTotalSpinCoeff P z.1 l _‖ ≤ ‖w‖
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg w)) hin).trans
      (mul_le_of_le_one_left (norm_nonneg w) hout)
  · simp only [fixedTotalQuarticSmallCoeff, ite_eq_right hs, enorm_zero, zero_le]

end QG.Scalar.Scattering
