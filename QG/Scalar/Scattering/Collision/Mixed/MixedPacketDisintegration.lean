import QG.Scalar.Scattering.Collision.Mixed.MixedPacketSection
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalCanonicalCount

/-! Change of total momentum to the common mass-velocity base. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame Canonical.LogMass

open private lintegral_futureCone from QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure
open private momentumAt_velocity from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityDisintegration
open private temporal temporal_pos from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCoordinates
open private fixedTotalLifted_eq_zero_of_incoming
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationPairing

local instance velocityMeasureSFinite : SFinite velocityMeasure := by
  unfold velocityMeasure
  infer_instance

/-- Reconstruct the total four-momentum from log mass and spatial velocity. -/
def massVelocityTotal (ϑ : Cutoff) (t : VelocityMassBase) : Four :=
  massAt ϑ t.1 • velocityFour t.2

theorem massVelocityTotal_future (ϑ : Cutoff) (t : VelocityMassBase) :
    massVelocityTotal ϑ t ∈ futureCone := by
  rw [massVelocityTotal, ← momentumAt_velocity]
  exact momentumAt_future ϑ _ _

private theorem measurable_massVelocityTotal (ϑ : Cutoff) : Measurable (massVelocityTotal ϑ) := by
  unfold massVelocityTotal massAt velocityFour
  fun_prop

private theorem measurable_massVelocityDensity (ϑ : Cutoff) :
    Measurable (fun t : VelocityMassBase => ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2)) :=
  ENNReal.measurable_ofReal.comp (((measurable_velocityMassScale ϑ 0).comp measurable_fst).pow_const 2)

/-- The squared occupation-zero section scale carries the base measure to the
normalized Lebesgue measure on future timelike totals. -/
theorem measurePreserving_massVelocityTotal (ϑ : Cutoff) :
    MeasurePreserving (massVelocityTotal ϑ)
      (velocityMassBaseMeasure.withDensity (fun t => ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2)))
      (conservingNormalization • volume.restrict futureCone) := by
  refine ⟨measurable_massVelocityTotal ϑ, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  let G (v : Space3) (y : ℝ) :=
    ENNReal.ofReal (massAt ϑ y ^ 2 / (momentumAt ϑ v y).1) * F (momentumAt ϑ v y)
  have hJ : Measurable (fun z : Space3 × ℝ => momentumAt ϑ z.1 z.2) := by
    unfold momentumAt massAt
    fun_prop
  have hmAt : Measurable (massAt ϑ) := by unfold massAt; fun_prop
  have hG : Measurable (uncurry G) :=
    (ENNReal.measurable_ofReal.comp (((hmAt.comp measurable_snd).pow_const 2).div hJ.fst)).mul
      (hF.comp hJ)
  have hFP : Measurable (fun t => F (massVelocityTotal ϑ t)) :=
    hF.comp (measurable_massVelocityTotal ϑ)
  have hW : Measurable (fun t : VelocityMassBase =>
      ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2) * F (massVelocityTotal ϑ t)) :=
    (measurable_massVelocityDensity ϑ).mul hFP
  rw [lintegral_map hF (measurable_massVelocityTotal ϑ),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_massVelocityDensity ϑ) hFP]
  simp only [Pi.mul_apply]
  rw [velocityMassBaseMeasure, lintegral_prod _ hW.aemeasurable,
    lintegral_smul_measure, smul_eq_mul, lintegral_futureCone hF]
  have he : (∫⁻ v : Space3, ∫⁻ E in Set.Ioi ‖v‖, F (E, v)) =
      (∫⁻ v : Space3, ∫⁻ y : ℝ, G v y) :=
    lintegral_congr fun v => lintegral_momentumAt_energy ϑ v (fun E => F (E, v))
  have hNormFinite : conservingNormalization ≠ ∞ := ENNReal.ofReal_ne_top
  symm
  calc
    _ = conservingNormalization * (∫⁻ v : Space3, ∫⁻ y : ℝ, G v y) :=
      congrArg (conservingNormalization * ·) he
    _ = conservingNormalization * (∫⁻ y : ℝ, ∫⁻ v : Space3, G v y) :=
      congrArg (conservingNormalization * ·) (lintegral_lintegral_swap
        (μ := (volume : Measure Space3)) (ν := (volume : Measure ℝ)) (f := G) hG.aemeasurable)
    _ = ∫⁻ y : ℝ, conservingNormalization * (∫⁻ v : Space3, G v y) :=
      (lintegral_const_mul' _ _ hNormFinite).symm
    _ = _ := lintegral_congr ?_
  intro y
  let m := massAt ϑ y
  have hm : 0 < m := massAt_pos ϑ y
  have hg := hG.of_uncurry_right (y := y)
  calc
    _ = conservingNormalization *
        (∫⁻ u : Space3, ENNReal.ofReal (m ^ 3 * temporal u) * G (m • u) y ∂velocityMeasure) :=
      congrArg (conservingNormalization * ·) (lintegral_velocity_scale hm hg)
    _ = ∫⁻ u : Space3, conservingNormalization *
        (ENNReal.ofReal (m ^ 3 * temporal u) * G (m • u) y) ∂velocityMeasure :=
      (lintegral_const_mul' _ _ hNormFinite).symm
    _ = _ := lintegral_congr ?_
  intro u
  simp only [G, massVelocityTotal, conservingNormalization]
  rw [show momentumAt ϑ (m • u) y = m • velocityFour u from momentumAt_velocity ϑ y u]
  symm
  change ENNReal.ofReal (velocityMassScale ϑ 0 y ^ 2) * F (m • velocityFour u) =
    ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) *
      (ENNReal.ofReal (m ^ 3 * temporal u) *
        (ENNReal.ofReal (m ^ 2 / (m * temporal u)) * F (m • velocityFour u)))
  have htime := temporal_pos u
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hNorm : 0 ≤ (((2 * Real.pi)^4)⁻¹ : ℝ) := by positivity
  have hVel : 0 ≤ m ^ 3 * temporal u := mul_nonneg (pow_nonneg hm.le _) htime.le
  have hJac : (m ^ 2 / (2 * Real.pi) ^ 2) ^ 2 =
      ((2 * Real.pi)^4)⁻¹ * (m ^ 3 * temporal u) * (m ^ 2 / (m * temporal u)) := by
    field_simp [hm.ne', htime.ne', hpi]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hNorm,
    ← ENNReal.ofReal_mul (mul_nonneg hNorm hVel)]
  exact congrArg (fun r : ℝ => ENNReal.ofReal r * F (m • velocityFour u)) hJac

/-- Fixed-total Wick pairing of the two transported mass-cut sections. -/
def massCutRestSectionIntegrand {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) (M : BlockLaw) (N : ℕ)
    (u v : massCutFock x massFloor) (t : VelocityMassBase) : ℂ :=
  let P := massVelocityTotal ϑ t
  let T := fixedTotalOccupationSumUnitary P (massVelocityTotal_future ϑ t)
  fixedTotalLiftElement M P N
    (fixedTotalOccupationSumWave (T (massCutRestSections x ϑ hFloor u t)))
    (fixedTotalOccupationSumWave (T (massCutRestSections x ϑ hFloor v t)))

private theorem fixedTotalLiftElement_scale_real (M : BlockLaw) (P : Four) (N : ℕ) (s : ℝ)
    (u v : ∀ n, Sector (2+n)) :
    fixedTotalLiftElement M P N (fun n => (s : ℂ) • u n) (fun n => (s : ℂ) • v n) =
      s ^ 2 • fixedTotalLiftElement M P N u v := by
  have he (a b n : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (z : SpectatorShells a b n) :
      fixedTotalEntry M a b n (fun k => (s : ℂ) • u k) (fun k => (s : ℂ) • v k) i j z =
        ((s ^ 2 : ℝ) : ℂ) * fixedTotalEntry M a b n u v i j z := by
    simp only [fixedTotalEntry, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  simp only [fixedTotalLiftElement, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold fixedTotalLifted
  simp_rw [he, integral_const_mul, ← Finset.mul_sum]
  ac_rfl

private theorem ae_massCutRestSectionIntegrand {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {massFloor : ℝ} (hFloor : 0 < massFloor) (M : BlockLaw) (N : ℕ)
    (u v : massCutFock x massFloor) :
    massCutRestSectionIntegrand x ϑ hFloor M N u v =ᵐ[velocityMassBaseMeasure] fun t =>
      velocityMassScale ϑ 0 t.1 ^ 2 • fixedTotalLiftElement M (massVelocityTotal ϑ t) N
        (fun n => invariant c (x.F.wave (2+n) u.val))
        (fun n => invariant c (x.F.wave (2+n) v.val)) := by
  filter_upwards [ae_massCutRestSections_invariant x ϑ hFloor u,
    ae_massCutRestSections_invariant x ϑ hFloor v] with t hu hv
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, hv⟩ := hv
  let P := massVelocityTotal ϑ t
  let T := fixedTotalOccupationSumUnitary P (massVelocityTotal_future ϑ t)
  let U := fixedTotalOccupationSumWave (T (massCutRestSections x ϑ hFloor u t))
  let V := fixedTotalOccupationSumWave (T (massCutRestSections x ϑ hFloor v t))
  let s := velocityMassScale ϑ 0 t.1
  let U' (n : ℕ) := (s : ℂ) • invariant c (x.F.wave (2+n) u.val)
  let V' (n : ℕ) := (s : ℂ) • invariant c (x.F.wave (2+n) v.val)
  have hU (n : ℕ) : U n =ᵐ[occupationFibreMeasure n P] U' n :=
    (hu n).mono fun _ h => funext h
  have hV (n : ℕ) : V n =ᵐ[occupationFibreMeasure n P] V' n :=
    (hv n).mono fun _ h => funext h
  change fixedTotalLiftElement M P N U V = _
  rw [← fixedTotalLiftElement_scale_real M P N s]
  unfold fixedTotalLiftElement
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => fixedTotalLifted_congr_ae M a b n P (hU _) (hV _)

private theorem fixedTotalLiftElement_eq_zero_outside (M : BlockLaw) (P : Four)
    (hP : P ∉ futureCone) (N : ℕ) (u v : ∀ n, Sector (2+n)) :
    fixedTotalLiftElement M P N u v = 0 := by
  have hz (n : ℕ) : occupationFibreMeasure n P = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [← lintegral_one, lintegral_occupationFibreMeasure n P measurable_const,
      occupationFibreIntegral_eq_zero_outside n hP]
  have he (a b n : ℕ) : fixedTotalLifted M P a b n u v = 0 :=
    fixedTotalLifted_eq_zero_of_incoming M a b n P u v (by
      rw [hz, ae_zero]
      exact eventually_bot)
  simp [fixedTotalLiftElement, he]

/-- The canonical finite-count lift is the integral of the two mass-cut
sections paired on their common physical fibre. -/
theorem liftElement_eq_integral_massCutRestSectionIntegrand {c : Constants} {x : Realized c}
    (p : Packets x) (ϑ : Cutoff) {massFloor : ℝ} (hFloor : 0 < massFloor)
    (M : BlockLaw) (N : ℕ) (u v : massCutFock x massFloor)
    (hM : ∀ a b i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (hu : ∀ m i, Measurable (fun z => x.F.wave (2+m) u.val z i))
    (hv : ∀ m j, Measurable (fun z => x.F.wave (2+m) v.val z j))
    (hC : ∀ a b n, a+n ≤ N → b+n ≤ N → ∀ i j l,
      Integrable (cartesianSpectatorEntry x M a b n u.val v.val i j l)
        ((p.measure (2+a) (2+b)).prod volume))
    (hI : ∀ a b n, a+n ≤ N → b+n ≤ N → Integrable (fun P : Four => fixedTotalLifted M P a b n
        (fun m => invariant c (x.F.wave (2+m) u.val)) (fun m => invariant c (x.F.wave (2+m) v.val)))) :
    liftElement p M (N+2) u.val v.val =
        (∫ t, massCutRestSectionIntegrand x ϑ hFloor M N u v t ∂velocityMassBaseMeasure) ∧
      Integrable (massCutRestSectionIntegrand x ϑ hFloor M N u v) velocityMassBaseMeasure := by
  let U (n : ℕ) := invariant c (x.F.wave (2+n) u.val)
  let V (n : ℕ) := invariant c (x.F.wave (2+n) v.val)
  let F (P : Four) := fixedTotalLiftElement M P N U V
  have hF : Integrable F volume := by
    unfold F fixedTotalLiftElement
    refine integrable_finsetSum _ fun n hn => integrable_finsetSum _ fun a ha =>
      integrable_finsetSum _ fun b hb => hI a b n ?_ ?_
    · simp only [Finset.mem_range] at hn ha
      omega
    · simp only [Finset.mem_range] at hn hb
      omega
  have hFnorm : Integrable F (conservingNormalization • volume.restrict futureCone) :=
    hF.restrict.smul_measure (by unfold conservingNormalization; exact ENNReal.ofReal_ne_top)
  have hmap := measurePreserving_massVelocityTotal ϑ
  have hPull := hmap.integrable_comp_of_integrable hFnorm
  have hTop : ∀ᵐ t : VelocityMassBase ∂velocityMassBaseMeasure,
      ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hAE := ae_massCutRestSectionIntegrand x ϑ hFloor M N u v
  have hInt := (integrable_withDensity_iff_integrable_smul₀'
    (measurable_massVelocityDensity ϑ).aemeasurable hTop).mp hPull
  have hScale : ∀ t : VelocityMassBase,
      (ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2)).toReal = velocityMassScale ϑ 0 t.1 ^ 2 :=
    fun _ => ENNReal.toReal_ofReal (sq_nonneg _)
  refine ⟨?_, (hInt.congr (by simpa only [hScale, Function.comp_def, F, U, V] using hAE.symm))⟩
  calc
    _ = (conservingNormalization.toReal : ℂ) * ∫ P, F P :=
      liftElement_eq_integral_fixedTotalLiftElement p M N u.val v.val hM hu hv hC hI
    _ = ∫ P, F P ∂conservingNormalization • volume.restrict futureCone := by
      rw [integral_smul_measure, Complex.real_smul,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun P hP => fixedTotalLiftElement_eq_zero_outside M P hP N U V)]
    _ = ∫ t, F (massVelocityTotal ϑ t) ∂velocityMassBaseMeasure.withDensity
          (fun t => ENNReal.ofReal (velocityMassScale ϑ 0 t.1 ^ 2)) := by
      rw [← hmap.map_eq]
      exact integral_map hmap.measurable.aemeasurable (hmap.map_eq ▸ hFnorm.aestronglyMeasurable)
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul (measurable_massVelocityDensity ϑ) hTop]
      exact integral_congr_ae (by simpa only [hScale, F, U, V] using hAE.symm)

end QG.Scalar.Scattering.AnnularFrame
