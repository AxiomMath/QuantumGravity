import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFlightEnergy
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail
import QG.Canonical.BlackHoles.Capture

/-! Time moments of the transmitted arm's incident prompt, with the
physical angular-frequency normalization. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical FourierTransform SchwartzMap ContDiff
open QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Barriers
open QG.Canonical.OpticalFourier (synthesis synthesis_memLp synthesis_schwartz)

namespace QG.Scalar.Records

open private scale synthesis_kernel from QG.Canonical.BlackHoles.OpticalFourier
open private iteratedDeriv_integrable from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

private theorem smooth_compact_derivative {f : Wave} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) ∧ HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => exact ⟨by simpa using hf, by simpa using hc⟩
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ⟨(contDiff_infty_iff_deriv.mp ih.1).2,
      ih.2.of_isClosed_subset (isClosed_tsupport _) (tsupport_deriv_subset (f := iteratedDeriv n f))⟩

private theorem smooth_synthesis_eq {f : Wave} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    synthesis f =ᵐ[volume] fun t => (Real.sqrt scale)⁻¹ • 𝓕 f (t / scale) := by
  have h := synthesis_schwartz (hc.toSchwartzMap hf)
  filter_upwards [h] with t ht
  rw [synthesis_kernel]
  exact ht

/-- The exact even time moment is paid by the unscaled frequency
derivative. The identity is on the same Lebesgue line as the aperture. -/
theorem release_synthesis_evenMoment {f : Wave} (hf : positiveBand f) (n : ℕ) :
    Integrable (fun t : ℝ => |t| ^ (2*n) * ‖synthesis f t‖ ^ 2) ∧
      (∫ t : ℝ, |t| ^ (2*n) * ‖synthesis f t‖ ^ 2) =
        apertureWaveEnergy (iteratedDeriv n f) := by
  have h := contDiff_infty.mpr hf.1
  obtain ⟨hd, hc⟩ := smooth_compact_derivative h hf.2.1 n
  have hmem : MemLp (iteratedDeriv n f) 2 volume := (hc.toSchwartzMap hd).memLp 2 volume
  have hμ := synthesis_memLp hmem
  have eq : (fun t : ℝ => |t| ^ (2*n) * ‖synthesis f t‖ ^ 2) =ᵐ[volume]
      fun t => ‖synthesis (iteratedDeriv n f) t‖ ^ 2 := by
    filter_upwards [smooth_synthesis_eq h hf.2.1, smooth_synthesis_eq hd hc] with t ht ht'
    rw [ht, ht', Real.fourier_iteratedDeriv (show ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f from h)
      (fun m _ => iteratedDeriv_integrable h hf.2.1 m) (by simp : (n : ℕ∞) ≤ ⊤)]
    have hp : (2 * (Real.pi : ℂ)) * ((t / scale : ℝ) : ℂ) = (t : ℂ) := by
      exact_mod_cast (show 2 * Real.pi * (t / scale) = t by unfold scale; field_simp [Real.pi_ne_zero])
    dsimp only
    rw [mul_right_comm _ Complex.I, hp, norm_smul, norm_smul, norm_smul, norm_pow,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs t, Nat.mul_comm 2, pow_mul]
    ring
  exact ⟨((memLp_two_iff_integrable_sq_norm hμ.aestronglyMeasurable).mp hμ).congr eq.symm,
    (integral_congr_ae eq).trans (aperture_synthesis_energy hmem)⟩

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}

/-- A single finite derivative budget controls every actual readout
of one dyad, including the empty front and both signed choices. -/
theorem release_prompt_moment_dyad (I : QG.Canonical.BH.Inputs B) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : Tag, l.1 = j → ∀ z : Front.Readout,
      let g := synthesis (QG.Canonical.BH.Front.pulse I.profile l z)
      Integrable (fun t : ℝ => |t| ^ (2*n) * ‖g t‖ ^ 2) ∧
        (∫ t : ℝ, |t| ^ (2*n) * ‖g t‖ ^ 2) ≤ C := by
  let W := fun g : Wave => apertureWaveEnergy (iteratedDeriv n g)
  obtain ⟨C, hC⟩ := ((I.profile.finite j).image W).bddAbove
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro l hj z g
  subst j
  let p := QG.Canonical.BH.Front.pulse I.profile l z
  have hp : positiveBand p := (I.profile.unit _ _ _).1
  have hw : W p ≤ C := hC (mem_image_of_mem W (show p ∈ {g | ∃ u z, g = I.profile.pick l.1 u z}
    from ⟨_, _, rfl⟩))
  have hs := release_synthesis_evenMoment hp n
  exact ⟨hs.1, hs.2.le.trans (hw.trans (le_max_right _ _))⟩

end QG.Scalar.Records
