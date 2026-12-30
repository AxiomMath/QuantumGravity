import QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
import QG.Canonical.BlackHoles.AxialInput

/-! The Fourier Lebesgue Gram of the five prescribed odd quadrupoles for
one common smooth annular profile. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Geometry
open QG.Scalar.Barriers
open scoped Classical ComplexConjugate ContDiff Topology

namespace QG.Scalar.Binding.AxialAnnularHarmonic

open private odd_angular_continuous oddAngular_screen from QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister

/-- The designated degree-two odd harmonic, in the original Fourier coordinates. -/
abbrev wave (H : Harmonics) (f : ℝ → ℂ) (j : Fin 5) : Amp :=
  QG.Canonical.BH.AxialInput.harmonic H 2 j le_rfl f

private theorem wave_apply (H : Harmonics) (f : ℝ → ℂ) (j : Fin 5) (k : Space3)
    (s : Component) : wave H f j k s = f ‖k‖ * angularFiber H (angularIndex j) (‖k‖⁻¹ • k) s := by
  rcases s with s | s <;> simp [wave, QG.Canonical.BH.AxialInput.harmonic, angularFiber, angularIndex]

private theorem wave_zero (H : Harmonics) (f : ℝ → ℂ) (j : Fin 5) (k : Space3)
    (h : ‖k‖ ∉ tsupport f) : wave H f j k = 0 := by
  funext s
  rw [wave_apply, image_eq_zero_of_notMem_tsupport h, zero_mul]
  rfl

private theorem wave_continuous (H : Harmonics) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : tsupport f ⊆ Ioo (1 : ℝ) 2) (j : Fin 5) (s : Component) :
    Continuous (fun k => wave H f j k s) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    apply (continuousAt_const : ContinuousAt (fun _ : Space3 => (0 : ℂ)) 0).congr
    filter_upwards [Metric.ball_mem_nhds (0 : Space3) (by norm_num : (0 : ℝ) < 1)] with k hk
    have h : ‖k‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hk
    exact (congrFun (wave_zero H f j k (fun hm => (hs hm).1.not_gt h)) s).symm
  · have hk' := norm_ne_zero_iff.mpr hk
    have hDir : ContinuousAt (fun p : Space3 => ‖p‖⁻¹ • p) k :=
      (continuous_norm.continuousAt.inv₀ hk').smul continuousAt_id
    have hn : ‖k‖⁻¹ • k ∈ ({0} : Set Space3)ᶜ := smul_ne_zero (inv_ne_zero hk') hk
    have hAng := (odd_angular_continuous H j s).continuousAt (isOpen_compl_singleton.mem_nhds hn)
    simp_rw [wave_apply]
    exact (hf.comp continuous_norm).continuousAt.mul
      (Complex.continuous_ofReal.continuousAt.comp (hAng.comp_of_eq hDir rfl))

/-- Smooth profiles supported in the open annulus give square-integrable
screened amplitudes, with the same Cartesian Fourier Lebesgue measure. -/
theorem admissible (H : Harmonics) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : tsupport f ⊆ Ioo (1 : ℝ) 2) (j : Fin 5) : Amplitude (wave H f j) := by
  refine ⟨fun s => (wave_continuous H hf hs j s).memLp_of_hasCompactSupport ?_, ae_of_all _ ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall 0 2)
      (isCompact_closedBall _ _) (fun k hk => ?_)
    have hm : ‖k‖ ∈ tsupport f := by
      by_contra hn
      exact hk (congrFun (wave_zero H f j k hn) s)
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hs hm).2.le
  · intro k
    by_cases hk : k = 0
    · subst k
      rw [wave_zero H f j 0 (fun h => by have h₀ := (hs h).1; norm_num at h₀)]
      exact screen_zero _
    · have hr : 0 < ‖k‖ := norm_pos_iff.mpr hk
      let n : Angle := ⟨‖k‖⁻¹ • k, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'])⟩
      have hkn : ‖k‖ • n.val = k := by
        simp only [n, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hS := screen_smul (f ‖k‖) (oddAngular_screen H j n)
      have he : wave H f j k = f ‖k‖ • (fun s => (angularFiber H (angularIndex j) n.val s : ℂ)) :=
        funext (wave_apply H f j k)
      rw [he]
      refine ⟨hS.1, hS.2.1, fun l => ?_⟩
      calc
        _ = ∑ q, ((‖k‖ • n.val) q : ℂ) *
            (f ‖k‖ • (fun s => (angularFiber H (angularIndex j) n.val s : ℂ))) (tt q l) := by rw [hkn]
        _ = 0 := by
          simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
          change (‖k‖ : ℂ) * (∑ q, (n.val q : ℂ) * _) = 0
          rw [hS.2.2 l, mul_zero]

/-- The radial moment with the original three-dimensional volume factor. -/
def radialMass (f : ℝ → ℂ) : ℝ := ∫ r in Ioi (0 : ℝ), r^2 * ‖f r‖^2

private def angular (H : Harmonics) (j m : Fin 5) (n : Space3) : ℝ :=
  dot3 (tensorHarmonic H (angularIndex j) n) (tensorHarmonic H (angularIndex m) n)

private theorem angular_gram (H : Harmonics) (j m : Fin 5) :
    (∫ n : Angle, angular H j m n.val ∂solid) = if j = m then 1 else 0 := by
  simpa only [angular, angularIndex, true_and, Fin.val_fin_le, Fin.val_inj] using
    (tensorHarmonic_orthogonal H (angularIndex j) (angularIndex m)
      (by simp [angularIndex]) (by simp [angularIndex]))

private theorem point_gram (H : Harmonics) (f : ℝ → ℂ) (j m : Fin 5) (k : Space3) :
    (∑ s, conj (wave H f j k s) * wave H f m k s) =
      ((‖f ‖k‖‖^2 * angular H j m (‖k‖⁻¹ • k) : ℝ) : ℂ) := by
  let z := f ‖k‖
  have hz : conj z * z = ((‖z‖^2 : ℝ) : ℂ) := by rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [Fintype.sum_sum_type]
  change (∑ s : Axis × Axis,
      conj (z * (tensorHarmonic H (angularIndex j) (‖k‖⁻¹ • k) s.1 s.2 : ℂ)) *
        (z * (tensorHarmonic H (angularIndex m) (‖k‖⁻¹ • k) s.1 s.2 : ℂ))) +
      (∑ _ : Unit, conj (0 : ℂ) * 0) = _
  simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero, map_mul, Complex.conj_ofReal]
  rw [Fintype.sum_prod_type, angular, dot3]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro s _
  rw [← hz]
  ring

/-- The same radial mass multiplies all five angular modes. -/
theorem gram (H : Harmonics) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : tsupport f ⊆ Ioo (1 : ℝ) 2) (j m : Fin 5) :
    pairAmp (wave H f j) (wave H f m) = if j = m then (radialMass f : ℂ) else 0 := by
  let g (k : Space3) := ‖f ‖k‖‖^2 * angular H j m (‖k‖⁻¹ • k)
  have hg : Integrable g volume := by
    apply (amplitude_integrable (admissible H hf hs j) (admissible H hf hs m)).re.congr
    exact ae_of_all _ fun k => by
      change (∑ s, conj (wave H f j k s) * wave H f m k s).re = g k
      rw [point_gram, Complex.ofReal_re]
  have hpolar (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r^2 * (∫ n : Angle, g (r • n.val) ∂solid) =
        (r^2 * ‖f r‖^2) * (if j = m then 1 else 0) := by
    have hp : 0 < r := hr
    have hn (n : Angle) : ‖r • n.val‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hp.le, mem_sphere_zero_iff_norm.mp n.property, mul_one]
    simp_rw [g, hn, smul_smul, inv_mul_cancel₀ hp.ne', one_smul, integral_const_mul, angular_gram, mul_assoc]
  have hReal : (∫ k, g k) = if j = m then radialMass f else 0 := by
    rw [polar_integral hg]
    change (∫ r in Ioi (0 : ℝ), r^2 * ∫ n : Angle, g (r • n.val) ∂solid) = _
    rw [setIntegral_congr_fun measurableSet_Ioi hpolar, integral_mul_const]
    by_cases h : j = m <;> simp [h, radialMass]
  calc
    _ = ∫ k, Complex.ofReal (g k) := integral_congr_ae (ae_of_all _ (point_gram H f j m))
    _ = Complex.ofReal (∫ k, g k) := integral_complex_ofReal
    _ = _ := by rw [hReal]; split_ifs <;> simp

end QG.Scalar.Binding.AxialAnnularHarmonic
