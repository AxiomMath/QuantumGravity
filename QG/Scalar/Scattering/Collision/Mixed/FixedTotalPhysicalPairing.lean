import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialForm
import QG.Scalar.Scattering.Radial.OccupationPacketNorm

/-! Disintegration of the absolutely integrable complex pairings of the
physical all-arity product measure. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private measurable_onShell from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea

/-- The squared spectator Jacobian converts the invariant spectator measure
to the Cartesian measure under the physical momentum scaling. -/
theorem spectatorMomentumMeasure_withDensity_jac_sq (c : Constants) (n : ℕ) :
    (spectatorMomentumMeasure n).withDensity (fun k => ENNReal.ofReal (jac c k ^ 2)) =
      (volume : Measure (Shell n)).map (fun k => c.hbar • k) := by
  have hJ : Measurable (fun k : Shell n => ENNReal.ofReal (jac c k ^ 2)) := by
    unfold jac
    fun_prop
  rw [spectatorMomentumMeasure, ← withDensity_mul _ (measurable_onShell n) hJ]
  have he : ((fun k : Shell n => ENNReal.ofReal (onShell k)) *
      fun k => ENNReal.ofReal (jac c k ^ 2)) =ᵐ[volume]
      fun _ => ENNReal.ofReal ((c.hbar ^ (3*n))⁻¹) := by
    filter_upwards [ae_shell_leg_ne_zero n] with k hk
    have h : 0 ≤ onShell k := Finset.prod_nonneg fun _ _ => by unfold legMeasure; positivity
    change ENNReal.ofReal (onShell k) * ENNReal.ofReal (jac c k ^ 2) = _
    rw [← ENNReal.ofReal_mul h, onShell_mul_jac_sq c hk]
  have hdim : Module.finrank ℝ (Shell n) = 3*n := by
    simp [Shell, Module.finrank_pi_fintype, Nat.mul_comm]
  rw [withDensity_congr_ae he, withDensity_const, Measure.map_addHaar_smul volume c.quantum.ne',
    hdim, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg c.quantum.le _))]

private theorem ae_integrable_bind {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure X} {κ : X → Measure Y} (hκ : Measurable κ)
    {f : Y → E} (hf : Measurable f) (hi : Integrable f (ν.bind κ)) :
    ∀ᵐ x ∂ν, Integrable f (κ x) := by
  let N (x : X) := ∫⁻ y, ‖f y‖ₑ ∂κ x
  have hN : Measurable N := (Measure.measurable_lintegral hf.enorm).comp hκ
  have hfin := hasFiniteIntegral_iff_enorm.mp hi.hasFiniteIntegral
  rw [Measure.lintegral_bind hκ.aemeasurable hf.enorm.aemeasurable] at hfin
  exact (ae_lt_top hN hfin.ne).mono fun x hx =>
    ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr hx⟩

private theorem real_integral_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {κ : X → Measure Y} (hκ : Measurable κ)
    {f : Y → ℝ} (hf : Measurable f) (hi : Integrable f (ν.bind κ)) :
    Integrable (fun x => ∫ y, f y ∂κ x) ν ∧
      (∫ y, f y ∂ν.bind κ) = ∫ x, ∫ y, f y ∂κ x ∂ν := by
  let j (g : Y → ℝ) (x : X) := ∫⁻ y, ENNReal.ofReal (g y) ∂κ x
  have hj (g : Y → ℝ) (hg : Measurable g) (hgi : Integrable g (ν.bind κ)) :
      Integrable (fun x => (j g x).toReal) ν ∧
        (∫ x, (j g x).toReal ∂ν) = (∫⁻ y, ENNReal.ofReal (g y) ∂ν.bind κ).toReal := by
    have hgm : Measurable (fun y => ENNReal.ofReal (g y)) := hg.ennreal_ofReal
    have hjm : Measurable (j g) := (Measure.measurable_lintegral hgm).comp hκ
    have hval : (∫⁻ y, ENNReal.ofReal (g y) ∂ν.bind κ) = ∫⁻ x, j g x ∂ν :=
      Measure.lintegral_bind hκ.aemeasurable hgm.aemeasurable
    have hfin : (∫⁻ x, j g x ∂ν) < ⊤ := by
      rw [← hval]
      have hle (y : Y) : ENNReal.ofReal (g y) ≤ ‖g y‖ₑ := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      exact (lintegral_mono hle).trans_lt
        (hasFiniteIntegral_iff_enorm.mp hgi.hasFiniteIntegral)
    exact ⟨integrable_toReal_of_lintegral_ne_top hjm.aemeasurable hfin.ne,
      (integral_toReal hjm.aemeasurable (ae_lt_top hjm hfin.ne)).trans (congrArg ENNReal.toReal hval.symm)⟩
  obtain ⟨hp, hp_eq⟩ := hj f hf hi
  obtain ⟨hn, hn_eq⟩ := hj (-f) hf.neg hi.neg
  have he : (fun x => ∫ y, f y ∂κ x) =ᵐ[ν] fun x => (j f x).toReal - (j (-f) x).toReal :=
    (ae_integrable_bind hκ hf hi).mono fun _ hx => integral_eq_lintegral_pos_part_sub_lintegral_neg_part hx
  refine ⟨(hp.sub hn).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hp hn, hp_eq, hn_eq,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  rfl

private theorem complex_integral_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {κ : X → Measure Y} (hκ : Measurable κ)
    {f : Y → ℂ} (hf : Measurable f) (hi : Integrable f (ν.bind κ)) :
    Integrable (fun x => ∫ y, f y ∂κ x) ν ∧
      (∫ y, f y ∂ν.bind κ) = ∫ x, ∫ y, f y ∂κ x ∂ν := by
  have hmr : Measurable (fun y => (f y).re) := Complex.continuous_re.measurable.comp hf
  have hmj : Measurable (fun y => (f y).im) := Complex.continuous_im.measurable.comp hf
  obtain ⟨hr, hr_eq⟩ := real_integral_bind hκ hmr hi.re
  obtain ⟨hj, hj_eq⟩ := real_integral_bind hκ hmj hi.im
  have he : (fun x => ∫ y, f y ∂κ x) =ᵐ[ν] fun x =>
      (↑(∫ y, (f y).re ∂κ x) : ℂ) + ↑(∫ y, (f y).im ∂κ x) * Complex.I :=
    (ae_integrable_bind hκ hf hi).mono fun _ hx => (integral_re_add_im hx).symm
  have hrc : Integrable (fun x => (↑(∫ y, (f y).re ∂κ x) : ℂ)) ν := hr.ofReal
  have hjc : Integrable (fun x => (↑(∫ y, (f y).im ∂κ x) : ℂ)) ν := hj.ofReal
  refine ⟨(hrc.add (hjc.mul_const Complex.I)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hrc (hjc.mul_const Complex.I), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, ← hr_eq, ← hj_eq]
  exact (integral_re_add_im hi).symm

/-- The full-shell complex product pairing disintegrates with the same
normalization as its nonnegative majorant. The fibre pairings are absolutely
integrable for almost every four-total. -/
theorem integral_physicalSpectatorMeasure {c : Constants} {x : Realized c} (p : Packets x)
    (a b n : ℕ) {F : SpectatorShells a b n → ℂ} (hF : Measurable F)
    (hI : Integrable F (physicalSpectatorMeasure p a b n)) :
    (∀ᵐ P : Four, Integrable F (fixedTotalSpectatorMeasure a b n P)) ∧
    Integrable (fun P : Four => ∫ z, F z ∂fixedTotalSpectatorMeasure a b n P) ∧
    (∫ z, F z ∂physicalSpectatorMeasure p a b n) = (conservingNormalization.toReal : ℂ) *
      (∫ P : Four, ∫ z, F z ∂fixedTotalSpectatorMeasure a b n P) := by
  rw [physicalSpectatorMeasure_eq] at hI ⊢
  have hn : conservingNormalization ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by
    change 0 < (((2 * Real.pi)^4)⁻¹ : ℝ)
    positivity)
  have hI' := (integrable_smul_measure (c := conservingNormalization) hn ENNReal.ofReal_ne_top).mp hI
  obtain ⟨hi, he⟩ := complex_integral_bind (measurable_fixedTotalSpectatorMeasure a b n) hF hI'
  exact ⟨ae_integrable_bind (measurable_fixedTotalSpectatorMeasure a b n) hF hI', hi, by
    rw [integral_smul_measure, he, Complex.real_smul]⟩

/-- The exact Wick pairing of any one block and spectator count is the
integral of the fixed-total Wick pairing. The spin sums and coefficients
remain those of `fixedTotalLifted`. -/
theorem integral_fixedTotalLifted {c : Constants} {x : Realized c} (p : Packets x)
    (M : BlockLaw) (a b n : ℕ) (u v : ∀ m, Sector (2+m))
    (hM : ∀ i j, Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    (hu : ∀ i, Measurable (fun z => u (a+n) z i)) (hv : ∀ j, Measurable (fun z => v (b+n) z j))
    (hI : ∀ i j, Integrable (fixedTotalEntry M a b n u v i j) (physicalSpectatorMeasure p a b n)) :
    (Real.sqrt ((2+(a+n)).factorial * (2+(b+n)).factorial : ℝ) /
      (n.factorial * Real.sqrt ((2+a).factorial * (2+b).factorial : ℝ)) : ℝ) *
      (∑ i : Spins (2+a), ∑ j : Spins (2+b),
        ∫ z, fixedTotalEntry M a b n u v i j z ∂physicalSpectatorMeasure p a b n) =
      (conservingNormalization.toReal : ℂ) * (∫ P : Four, fixedTotalLifted M P a b n u v) := by
  have hm (i j) : Measurable (fixedTotalEntry M a b n u v i j) := by
    unfold fixedTotalEntry
    apply Finset.measurable_sum
    intro k _
    exact ((Complex.continuous_conj.measurable.comp ((hv _).comp measurable_snd)).mul
      ((hM i j).comp (((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
        ((measurable_spectatorActiveShell b n).comp measurable_snd)))).mul ((hu _).comp measurable_fst)
  have hc (i j) := integral_physicalSpectatorMeasure p a b n (hm i j) (hI i j)
  let J (i : Spins (2+a)) (j : Spins (2+b)) (P : Four) :=
    ∫ z, fixedTotalEntry M a b n u v i j z ∂fixedTotalSpectatorMeasure a b n P
  have hj (i j) : Integrable (J i j) := (hc i j).2.1
  have hs (i) : Integrable (fun P => ∑ j, J i j P) := integrable_finsetSum _ (fun j _ => hj i j)
  unfold fixedTotalLifted
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hs i)]
  simp_rw [integral_finsetSum _ (fun j _ => hj _ j), fun i j => (hc i j).2.2, ← Finset.mul_sum]
  ring

end QG.Scalar.Scattering
