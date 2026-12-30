import QG.Scalar.Scattering.Shifts.HardShiftMarkedScreen
import QG.Scalar.Scattering.Radial.Injections
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp

/-! Cartesian normalization and the domain of the canonical symmetric
raising section. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private spectralNormalization lintegral_occupationSpectralMeasure_cartesian
  from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

theorem volume_ac_occupationSpectralMeasure (n : ℕ) :
    (volume : Measure (Shell (2+n))) ≪ occupationSpectralMeasure n := by
  unfold occupationSpectralMeasure
  apply withDensity_absolutelyContinuous'
  · exact (show Measurable (fun p : Shell (2+n) => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p)) by
        unfold onShell legMeasure
        fun_prop).aemeasurable
  · filter_upwards [ae_shell_leg_ne_zero (2+n)] with p hp
    apply (ENNReal.ofReal_pos.mpr _).ne'
    have h : 0 < onShell p := Finset.prod_pos fun j _ => by
      unfold legMeasure
      positivity [norm_pos_iff.mpr (hp j)]
    positivity

private theorem measurable_hardShiftCartesian (c : Constants) {n : ℕ} {u : Sector n}
    {a : Spins n} (ha : Measurable (fun k => u k a)) :
    Measurable (fun p => cartesian c u p a) := by
  have hscale : Measurable (fun p : Shell n => c.hbar • p) := measurable_const_smul _
  have hj : Measurable (fun p : Shell n => (jac c p : ℂ)) := by
    unfold jac
    fun_prop
  exact (ha.comp hscale).div (hj.comp hscale)

theorem lintegral_hardShiftCartesian_sq (c : Constants) (n : ℕ) {u : Sector (2+n)}
    {a : Spins (2+n)} (ha : Measurable (fun p => u p a)) :
    (∫⁻ p, ENNReal.ofReal (‖u p a‖^2) ∂occupationSpectralMeasure n) =
      spectralNormalization * ∫⁻ k, ENNReal.ofReal (‖cartesian c u k a‖^2) := by
  let F (k : Shell (2+n)) := ENNReal.ofReal (‖cartesian c u k a‖^2)
  have hF : Measurable F := ((measurable_hardShiftCartesian c ha).norm.pow_const 2).ennreal_ofReal
  rw [← lintegral_occupationSpectralMeasure_cartesian c n hF]
  apply lintegral_congr_ae
  have hlegs : ∀ᵐ p ∂occupationSpectralMeasure n, ∀ j, p j ≠ 0 :=
    (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
      (fun p => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p))).ae_le (ae_shell_leg_ne_zero (2+n))
  filter_upwards [hlegs] with p hp
  have hj := jac_pos_of_legs c hp
  have hjc : (jac c p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj.ne'
  have he : (jac c p : ℂ) * cartesian c u (c.hbar⁻¹ • p) a = u p a := by
    rw [cartesian, smul_inv_smul₀ c.quantum.ne', mul_div_cancel₀ _ hjc]
  conv_lhs => rw [← he]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hj.le, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

theorem hardShiftFreeMarked_cartesian_ordered (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    (hfin : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤) (t : ℝ) :
    Ordered (cartesian c (hardShiftFreeMarked c B D t u)) := by
  refine ⟨fun a => ?_, ?_⟩
  · have h := hardShiftFreeMarked_memLp c hB hsmall hD hDc hu hs hfin a t
    have hm := measurable_hardShiftFreeMarked c B D t hu a
    have hI := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp h
    have hL := hI.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hL
    simp only [Real.enorm_eq_ofReal (sq_nonneg _)] at hL
    rw [lintegral_hardShiftCartesian_sq c 1 hm] at hL
    have hnorm : spectralNormalization ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2 * Real.pi)^4)).ne'
    have hm' := measurable_hardShiftCartesian c hm
    apply (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mpr
    refine ⟨(hm'.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp only [Real.enorm_eq_ofReal (sq_nonneg _)]
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.mul_top hnorm] at hL
    exact (lt_irrefl _) hL
  · have h := (volume_ac_occupationSpectralMeasure 1).ae_le
      (ae_hardShiftRowSquare_lt_top c hB hsmall hD hDc hu hfin)
    have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3)) c.quantum.ne'
    filter_upwards [hscale.ae h] with k hk a l
    have hSc := hardShiftFreeMarked_screen c hB hsmall t hu hs hk
    have hSc' := (spinScreened_smul_momenta_iff c.quantum.ne').mp hSc
    have h := spinScreened_const_mul ((jac c (c.hbar • k) : ℂ)⁻¹) hSc' l a
    simpa only [cartesian, div_eq_inv_mul] using h

theorem hardShift_cartesian_raise (c : Constants) {B : ℝ} (d : Canonical.HardShift.Data c B)
    (u : Sector 2) :
    cartesian c (raise d u) = (Real.sqrt 3 : ℂ) •
      symmetrize (cartesian c (Canonical.HardShift.marked d u)) := by
  ext k a
  have hj (σ : Equiv.Perm (Fin 3)) : jac c (c.hbar • (k ∘ σ)) = jac c (c.hbar • k) :=
    Equiv.prod_comp σ
      (fun j => Real.sqrt ((2 * Real.pi)^3 * 2 * ‖(c.hbar • k) j‖ / c.hbar^3))
  simp only [cartesian, Canonical.HardShift.raise, symmetrize, Pi.smul_apply, smul_eq_mul, hj, ← Finset.sum_div]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem hardShiftData_domain_of_measurable (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {u : Sector 2} (hu : ∀ j, Measurable (fun p => u p j))
    (hs : ∀ p, SpinScreened p (u p))
    (hfin : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤)
    (hvalid : SymmetricSector (cartesian c u)) : Domain (hardShiftData c hB hsmall) u := by
  have hc : 0 < c.mass := by linarith
  let d := hardShiftData c hB hsmall
  refine ⟨hvalid, ?_, ?_⟩
  · have h := (volume_ac_occupationSpectralMeasure 1).ae_le
      (ae_hardShiftRowSquare_lt_top c hB hsmall hc le_rfl hu hfin)
    have hv := (withDensity_absolutelyContinuous (volume : Measure (Shell 3))
      (fun p => ENNReal.ofReal (onShell p))).ae_le h
    filter_upwards [hv] with k hk hp hm i a
    change hardShiftMask c B (arguments k) ≠ 0 at hm
    have he : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell hp)
    have hwindow : arguments k ∈ positiveWindow := ⟨he,hp.2,norm_pos_iff.mpr (hp.1 2)⟩
    have houter := (hardShiftMask_support c hB ⟨subset_tsupport _ hm,hwindow⟩).1
    have hE : energy k ≤ c.mass := by change energy k < B/2 at houter; linarith
    have hI := (hardShiftFreeSample_pointwise c hB hsmall hp hm 0 i a hu hs).2 (hk hp hm hE i)
    simpa only [hardShiftFreePhase_zero, one_mul] using hI
  · have ho := hardShiftFreeMarked_cartesian_ordered c hB hsmall hc le_rfl hu hs hfin 0
    rw [hardShiftFreeMarked_zero_at_massCap c hB hsmall] at ho
    have H := ordered_symmetrize ho
    rw [hardShift_cartesian_raise]
    refine ⟨fun a => (H.1 a).const_mul _, fun σ => ?_, ?_⟩
    · filter_upwards [H.2.1 σ] with k hk a
      exact congrArg ((Real.sqrt 3 : ℂ) * ·) (hk a)
    · filter_upwards [H.2.2] with k hk a j
      exact Boson.screen_smul _ (hk a j)

end QG.Scalar.Scattering
