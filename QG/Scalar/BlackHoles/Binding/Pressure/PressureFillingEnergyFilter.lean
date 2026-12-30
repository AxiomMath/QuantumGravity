import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingEnergyCentre
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The short-time energy filter and its joint charge readings on the
neutral filling columns of the original realization. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral QG.Boson MeasureTheory Set Filter
open scoped Classical FourierTransform InnerProductSpace SchwartzMap ENNReal

namespace QG.Scalar.Binding.PressureFillingEnergyFilter

open PressureFillingNeutralSpectral PressureFillingNeutralFilter PressureFillingEnergyCentre
open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open BindingSourceRotation (spinMix wave_boost_rest)
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
open private spinMix_smul bodyMomentum_measurable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter
open private frequency_measurable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

/-- Energy in the same dimensionless units as the body frequencies. -/
def bodyEnergy (c : Constants) (p : Four) : ℝ := (c.length / c.hbar) * p.1

theorem bodyEnergy_shell (c : Constants) {n : ℕ} (k : Shell n) :
    bodyEnergy c (freeTotal c.hbar k) = BH.Body.energy c k := by
  rw [bodyEnergy, freeTotal_time, BH.Body.energy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [BH.frequency, ← mul_assoc, div_mul_cancel₀ _ c.quantum.ne']

/-- The joint-law coordinate is squared dimensionless angular momentum
before multiplying the moment by the square of the body scale. -/
def energyMomentumLabel (c : Constants) (q : Four) : ℝ × ℝ :=
  (bodyEnergy c q, (2 * Real.pi) ^ 2 * ‖momentumFrequency (c := c) q‖ ^ 2)

private theorem label_measurable (c : Constants) : Measurable (energyMomentumLabel c) := by
  unfold energyMomentumLabel bodyEnergy momentumFrequency
  fun_prop

/-- The exact signed energy deviation at the selected centre. -/
def energyDeviation (c : Constants) (A e : ℝ) (q : Four) : ℂ :=
  ((A * (bodyEnergy c q - e) : ℝ) : ℂ)

/-- Fourier multiplier of the short-time profile at the scaled deviation. -/
def energySymbol (c : Constants) (η : 𝓢(ℝ, ℂ)) (A e : ℝ) (q : Four) : ℂ :=
  (𝓕 η : 𝓢(ℝ, ℂ)) (A * (bodyEnergy c q - e))

/-- A normalized smooth time profile can be supported in an arbitrarily
short interval. Its Fourier multiplier is contractive and equals one at zero. -/
theorem exists_short_time_profile {τ : ℝ} (hτ : 0 < τ) :
    ∃ η : 𝓢(ℝ, ℂ), tsupport η ⊆ Icc (-τ) τ ∧
      (𝓕 η : 𝓢(ℝ, ℂ)) 0 = 1 ∧ ∀ t, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ≤ 1 := by
  let β : ContDiffBump (0 : ℝ) := ⟨τ / 2, τ, by positivity, by linarith⟩
  let g := β.normed volume
  have hs : tsupport g = Metric.closedBall 0 τ := β.tsupport_normed_eq
  have hc : HasCompactSupport g := by
    rw [HasCompactSupport, hs]
    exact isCompact_closedBall _ _
  let η : 𝓢(ℝ, ℂ) := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp β.contDiff_normed)
  have hη (t : ℝ) : η t = (g t : ℂ) := rfl
  have hg₁ : (∫ t, g t) = 1 := β.integral_normed
  refine ⟨η, ?_, ?_, ?_⟩
  · have hsup : Function.support η = Function.support g := by
      ext t
      simp only [Function.mem_support, hη]
      exact not_congr Complex.ofReal_eq_zero
    rw [tsupport, hsup, ← tsupport, hs, Real.closedBall_eq_Icc, zero_sub, zero_add]
  · rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, hη,
      integral_complex_ofReal, hg₁, Complex.ofReal_one]
  · intro t
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← hg₁]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      simp only [norm_smul, Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        Real.exp_zero, one_mul, hη, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (β.nonneg_normed u)

private theorem energyDeviation_measurable (c : Constants) (A e : ℝ) :
    Measurable (energyDeviation c A e) := by
  apply Continuous.measurable
  unfold energyDeviation bodyEnergy
  fun_prop

theorem energySymbol_bb (c : Constants) (η : 𝓢(ℝ, ℂ)) (A e : ℝ) :
    IsBoundedBorel (energySymbol c η A e) := by
  refine ⟨?_, SchwartzMap.seminorm ℂ 0 0 (𝓕 η), fun q => ?_⟩
  · apply Continuous.measurable
    unfold energySymbol bodyEnergy
    exact (𝓕 η : 𝓢(ℝ, ℂ)).continuous.comp (by fun_prop)
  · exact SchwartzMap.norm_le_seminorm ℂ (𝓕 η) _

private theorem energyRead_bb (c : Constants) (η : 𝓢(ℝ, ℂ)) (A e : ℝ) :
    IsBoundedBorel (energyDeviation c A e * energySymbol c η A e) := by
  refine ⟨(energyDeviation_measurable c A e).mul (energySymbol_bb c η A e).1,
    SchwartzMap.seminorm ℂ 1 0 (𝓕 η), fun q => ?_⟩
  simpa only [Pi.mul_apply, norm_mul, energyDeviation, energySymbol, Complex.norm_real,
    ← Real.norm_eq_abs, pow_one] using
    SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 η) 1 (A * (bodyEnergy c q - e))

variable {c : Constants} (x : Realized c)

/-- The energy filter of the original physical four-charge resolution. -/
def energyFilter (η : 𝓢(ℝ, ℂ)) (A e : ℝ) : Op x.H :=
  x.F.charge.bounded (energySymbol c η A e)

/-- The signed energy graph output on the energy-filtered column. -/
def energyRead (η : 𝓢(ℝ, ℂ)) (A e : ℝ) : Op x.H :=
  x.F.charge.bounded (energyDeviation c A e * energySymbol c η A e)

theorem energyFilter_norm (η : 𝓢(ℝ, ℂ)) (A e : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ≤ C) :
    ‖energyFilter x η A e‖ ≤ C :=
  boundedNorm x.F.charge (energySymbol_bb c η A e) hC (fun _ => h _)

theorem energyFilter_energy_graph (η : 𝓢(ℝ, ℂ)) (A e : ℝ) (w : x.H.E) :
    Graph (x.F.charge.mult (energyDeviation c A e))
      (energyFilter x η A e w) (energyRead x η A e w) := by
  apply (graphProduct (energySymbol_bb c η A e).1 (energyDeviation_measurable c A e)
    (graphBounded x.F.charge (energySymbol_bb c η A e) w)).2
  exact graphBounded x.F.charge (energyRead_bb c η A e) w

private def momentumSymbol (c : Constants) (A : ℝ) (j : Axis) : Four → ℂ :=
  bodyMomentum A j ∘ momentumFrequency (c := c)

private theorem momentumSymbol_measurable (c : Constants) (A : ℝ) (j : Axis) :
    Measurable (momentumSymbol c A j) :=
  (bodyMomentum_measurable A j).comp frequency_measurable

/-- On the same energy-filtered column each momentum component has the
true joint-charge graph output obtained by filtering its neutral read. -/
theorem energyFilter_momentum_graph {r : ℝ} (hr : 0 < r) (η : 𝓢(ℝ, ℂ))
    (A e : ℝ) (j : Axis) (v : x.H.E) :
    Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c)))
      (energyFilter x η A e (filtered x r A v)) (energyFilter x η A e (momentumRead x r A j v)) :=
  boundedPreserves (momentumSymbol_measurable c A j) (energySymbol_bb c η A e)
    (filtered_charge_graph x hr A j v)

theorem energyFilter_wave (η : 𝓢(ℝ, ℂ)) (A e : ℝ) (n : ℕ) (w : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (energyFilter x η A e w) k =
      energySymbol c η A e (freeTotal c.hbar k) • x.F.wave n w k :=
  wave_bounded x (energySymbol_bb c η A e) n w

/-- The energy multiplier is diagonal on the original shell, so any exact
support of its input applies to its output in the same sector and spins. -/
theorem energyFilter_supported (η : 𝓢(ℝ, ℂ)) (A e : ℝ) {w : x.H.E}
    {test : ∀ n, Shell n → Spins n → Prop} (hw : Supported x w test) :
    Supported x (energyFilter x η A e w) test := by
  intro n
  filter_upwards [energyFilter_wave x η A e n w, hw n] with k hF hW
  intro σ hn
  exact hW σ (fun hz => hn (by rw [hF, Pi.smul_apply, hz, smul_zero]))

/-- A function of energy preserves the singlet of the original rotations. -/
theorem energyFilter_singlet (η : 𝓢(ℝ, ℂ)) (A e : ℝ) {w : x.H.E}
    (hw : RotationSinglet x w) : RotationSinglet x (energyFilter x η A e w) := by
  intro L hL
  let R := (vacancyLorentzRotation L hL).val
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  let J := vacancyShellIsometry R.symm n
  have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  have hFixed := wave_boost_rest x.F L hL n w
  rw [hw L hL] at hFixed
  filter_upwards [wave_boost_rest x.F L hL n (energyFilter x η A e w), hFixed,
    hJ.ae (energyFilter_wave x η A e n w), energyFilter_wave x η A e n w] with k hB hS hF hV
  change x.F.wave n (energyFilter x η A e w) (J k) = _ at hF
  have hE : bodyEnergy c (freeTotal c.hbar (J k)) = bodyEnergy c (freeTotal c.hbar k) := by
    simp only [bodyEnergy, freeTotal_time, J, vacancyShellIsometry_apply, R.symm.norm_map]
  funext σ
  rw [hB σ, hF, hV, spinMix_smul, energySymbol, hE,
    ← hS σ]
  rfl

section Law

variable {ι : Type} [Fintype ι]

/-- The finite normalized average of the original four-charge vector laws,
pushed forward by energy and unscaled squared body momentum. -/
def energyMomentumLaw (w : ι → x.H.E) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹ •
    ∑ i, (x.F.charge.law (w i)).map (energyMomentumLabel c)

instance energyMomentumLaw_finite (w : ι → x.H.E) : IsFiniteMeasure (energyMomentumLaw x w) := by
  constructor
  rw [energyMomentumLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun i _ => ?_)
  let := x.F.charge.finite (w i)
  rw [Measure.map_apply (label_measurable c) MeasurableSet.univ, Set.preimage_univ]
  exact measure_lt_top _ _

private theorem integrable_energyMomentumLaw (w : ι → x.H.E) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) (h : ∀ i, Integrable (f ∘ energyMomentumLabel c) (x.F.charge.law (w i))) :
    Integrable f (energyMomentumLaw x w) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact integrable_finsetSum_measure.mpr fun i _ =>
    (integrable_map_measure hf.aestronglyMeasurable (label_measurable c).aemeasurable).mpr (h i)

private theorem integral_energyMomentumLaw (w : ι → x.H.E) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) (h : ∀ i, Integrable (f ∘ energyMomentumLabel c) (x.F.charge.law (w i))) :
    (∫ y, f y ∂energyMomentumLaw x w) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∫ q, f (energyMomentumLabel c q) ∂x.F.charge.law (w i) := by
  rw [energyMomentumLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, integral_finsetSum_measure]
  · congr 1
    exact Finset.sum_congr rfl (fun _ _ =>
      integral_map (label_measurable c).aemeasurable hf.aestronglyMeasurable)
  · exact fun i _ =>
      (integrable_map_measure hf.aestronglyMeasurable (label_measurable c).aemeasurable).mpr (h i)

theorem energyMomentumLaw_mass (w : ι → x.H.E) :
    (energyMomentumLaw x w).real univ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖w i‖ ^ 2 := by
  have h := integral_energyMomentumLaw x w (f := fun _ => 1) measurable_const (fun i => by
    let := x.F.charge.finite (w i)
    exact integrable_const 1)
  simp only [integral_const, smul_eq_mul, mul_one, lawMass] at h
  exact h

theorem energyMomentumLaw_nonneg (w : ι → x.H.E) :
    ∀ᵐ y ∂energyMomentumLaw x w, 0 ≤ y.2 := by
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_map_iff (label_measurable c).aemeasurable (measurableSet_le measurable_const measurable_snd)]
  exact ae_of_all _ fun _ => by unfold energyMomentumLabel; positivity

private theorem energy_label_ae {lo hi : ℝ} {w : x.H.E}
    (hw : Supported x w (fun _ k _ => BH.Body.energy c k ∈ Icc lo hi)) :
    ∀ᵐ q ∂x.F.charge.law w, bodyEnergy c q ∈ Icc lo hi := by
  let S := (bodyEnergy c) ⁻¹' (Icc lo hi)ᶜ
  have hb : Measurable (bodyEnergy c) := measurable_const.mul measurable_fst
  have hS : MeasurableSet S := hb measurableSet_Icc.compl
  rw [ae_iff]
  change x.F.charge.law w S = 0
  apply (lawZero x.F.charge hS w).mpr
  apply wave_eq_zero x.F
  intro n
  filter_upwards [x.F.particles S hS n w, hw n] with k hP hW
  rw [hP]
  split_ifs with hk
  · funext σ
    have hout : BH.Body.energy c k ∉ Icc lo hi := by
      change bodyEnergy c (freeTotal c.hbar k) ∉ Icc lo hi at hk
      rwa [bodyEnergy_shell] at hk
    exact not_not.mp (mt (hW σ) hout)
  · rfl

theorem energyMomentumLaw_window (w : ι → x.H.E) {lo hi : ℝ}
    (hw : ∀ i, Supported x (w i) (fun _ k _ => BH.Body.energy c k ∈ Icc lo hi)) :
    ∀ᵐ y ∂energyMomentumLaw x w, y.1 ∈ Icc lo hi := by
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_map_iff (label_measurable c).aemeasurable (measurable_fst measurableSet_Icc)]
  exact energy_label_ae x (hw i)

private theorem momentum_symbol_sq (A : ℝ) (q : Four) :
    (∑ j : Axis, ‖momentumSymbol c A j q‖ ^ 2) =
      A ^ 2 * (energyMomentumLabel c q).2 := by
  let k := momentumFrequency (c := c) q
  calc
    _ = (2 * Real.pi) ^ 2 * ‖A • k‖ ^ 2 := by
      simp only [momentumSymbol, Function.comp_apply, bodyMomentum, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq, mul_pow, ← Finset.mul_sum, k]
    _ = _ := by
      change (2 * Real.pi) ^ 2 * ‖A • k‖ ^ 2 = A ^ 2 * ((2 * Real.pi) ^ 2 * ‖k‖ ^ 2)
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring

private theorem graph_sq_integrable {f : Four → ℂ} (hf : Measurable f) {w read : x.H.E}
    (h : Graph (x.F.charge.mult f) w read) :
    Integrable (fun q => ‖f q‖ ^ 2) (x.F.charge.law w) :=
  sqInt ((multMem x.F.charge hf w).mp h.choose)

/-- The momentum moment of the averaged joint law is the average norm
of the three actual graph outputs, at exactly the neutral-filter scale. -/
theorem energyMomentumLaw_momentum (w : ι → x.H.E) {A : ℝ} (hA : 0 < A)
    (p : ι → Axis → x.H.E)
    (hp : ∀ i j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c))) (w i) (p i j)) :
    Integrable (fun y : ℝ × ℝ => y.2) (energyMomentumLaw x w) ∧
      A ^ 2 * (∫ y, y.2 ∂energyMomentumLaw x w) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j : Axis, ‖p i j‖ ^ 2 := by
  have hA₂ : A ^ 2 ≠ 0 := pow_ne_zero _ hA.ne'
  have h (i : ι) : Integrable (fun q => (energyMomentumLabel c q).2) (x.F.charge.law (w i)) := by
    have hsum : Integrable (fun q => ∑ j : Axis, ‖momentumSymbol c A j q‖ ^ 2)
        (x.F.charge.law (w i)) :=
      integrable_finsetSum _ (fun j _ => graph_sq_integrable x (momentumSymbol_measurable c A j) (hp i j))
    simp_rw [momentum_symbol_sq] at hsum
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hA₂) _).mp hsum
  refine ⟨integrable_energyMomentumLaw x w measurable_snd h, ?_⟩
  rw [integral_energyMomentumLaw x w measurable_snd h, mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  simp_rw [← momentum_symbol_sq]
  rw [integral_finsetSum Finset.univ
    (fun j _ => graph_sq_integrable x (momentumSymbol_measurable c A j) (hp i j))]
  exact Finset.sum_congr rfl fun j _ =>
    (graphNorm x.F.charge (momentumSymbol_measurable c A j) (hp i j)).symm

/-- The normalized kinetic trace on the same neutral-filtered columns. -/
def filteredKineticTrace (r : ℝ) (η : 𝓢(ℝ, ℂ)) (A c₀ e : ℝ) (v : ι → x.H.E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i,
    (‖energyFilter x η A e (filtered x r A (v i))‖ ^ 2 -
      c₀ * (‖energyRead x η A e (filtered x r A (v i))‖ ^ 2 +
        ∑ j : Axis, ‖energyFilter x η A e (momentumRead x r A j (v i))‖ ^ 2))

private theorem energyCentreForm_column {r : ℝ} (hr : 0 < r) (η : 𝓢(ℝ, ℂ))
    (A c₀ e : ℝ) (v : x.H.E) :
    let w := filtered x r A v
    let f := energyCentreForm (fun t => ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ^ 2) A c₀ e ∘ energyMomentumLabel c
    Integrable f (x.F.charge.law w) ∧
      (∫ q, f q ∂x.F.charge.law w) =
        ‖energyFilter x η A e w‖ ^ 2 - c₀ * (‖energyRead x η A e w‖ ^ 2 +
          ∑ j : Axis, ‖energyFilter x η A e (momentumRead x r A j v)‖ ^ 2) := by
  intro w f
  let F := energySymbol c η A e
  let D := energyDeviation c A e * F
  let P (j : Axis) := momentumSymbol c A j * F
  have hF := graphBounded x.F.charge (energySymbol_bb c η A e) w
  have hD := graphBounded x.F.charge (energyRead_bb c η A e) w
  have hFm : Measurable F := (energySymbol_bb c η A e).1
  have hDm : Measurable D := (energyRead_bb c η A e).1
  have hPm (j : Axis) : Measurable (P j) := (momentumSymbol_measurable c A j).mul hFm
  have hP (j : Axis) : Graph (x.F.charge.mult (P j)) w
      (energyFilter x η A e (momentumRead x r A j v)) :=
    (graphProduct hFm (momentumSymbol_measurable c A j) hF).mp
      (energyFilter_momentum_graph x hr η A e j v)
  have hFi := graph_sq_integrable x hFm hF
  have hDi := graph_sq_integrable x hDm hD
  have hPi (j : Axis) := graph_sq_integrable x (hPm j) (hP j)
  have hSum : Integrable (fun q => ∑ j : Axis, ‖P j q‖ ^ 2) (x.F.charge.law w) :=
    integrable_finsetSum Finset.univ (fun j _ => hPi j)
  have hDSum : Integrable (fun q => ‖D q‖ ^ 2 + ∑ j : Axis, ‖P j q‖ ^ 2)
      (x.F.charge.law w) := hDi.add hSum
  have hsplit : f = fun q => ‖F q‖ ^ 2 - c₀ * (‖D q‖ ^ 2 + ∑ j : Axis, ‖P j q‖ ^ 2) := by
    funext q
    simp only [f, F, D, P, Function.comp_apply, energyCentreForm, energyMomentumLabel,
      energySymbol, energyDeviation, Pi.mul_apply, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_mul, momentum_symbol_sq]
    simp only [energyMomentumLabel]
    ring
  refine ⟨by rw [hsplit]; exact hFi.sub (hDSum.const_mul c₀), ?_⟩
  have hMomentum : (∑ j : Axis, ∫ q, ‖P j q‖ ^ 2 ∂x.F.charge.law w) =
      ∑ j : Axis, ‖energyFilter x η A e (momentumRead x r A j v)‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => (graphNorm x.F.charge (hPm j) (hP j)).symm
  rw [hsplit, integral_sub hFi (hDSum.const_mul c₀), integral_const_mul,
    integral_add hDi hSum, integral_finsetSum Finset.univ (fun j _ => hPi j),
    ← graphNorm x.F.charge hFm hF, ← graphNorm x.F.charge hDm hD, hMomentum]
  rfl

/-- The energy-centre form integrates to the actual finite trace, with
both penalty terms read on the original four-charge graph. -/
theorem filteredKineticTrace_eq_integral {r : ℝ} (hr : 0 < r) (η : 𝓢(ℝ, ℂ))
    (A c₀ e : ℝ) (v : ι → x.H.E) :
    let μ := energyMomentumLaw x (fun i => filtered x r A (v i))
    let f := energyCentreForm (fun t => ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ^ 2) A c₀ e
    Integrable f μ ∧ (∫ y, f y ∂μ) = filteredKineticTrace x r η A c₀ e v := by
  intro μ f
  have hweight : Continuous (fun t => ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ^ 2) :=
    (𝓕 η : 𝓢(ℝ, ℂ)).continuous.norm.pow 2
  have hm : Measurable f := by
    change Measurable (fun y : ℝ × ℝ =>
      (1 - c₀ * ((A * (y.1 - e)) ^ 2 + A ^ 2 * y.2)) *
        (fun t => ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ^ 2) (A * (y.1 - e)))
    exact Measurable.mul (by fun_prop) (hweight.measurable.comp (by fun_prop))
  have hi (i : ι) := (energyCentreForm_column x hr η A c₀ e (v i)).1
  refine ⟨integrable_energyMomentumLaw x _ hm hi, ?_⟩
  rw [integral_energyMomentumLaw x _ hm hi, filteredKineticTrace]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (energyCentreForm_column x hr η A c₀ e (v i)).2

set_option maxHeartbeats 1000000 in
/-- One penalty works uniformly in the body scale and menu dimension.
The centre selected from the original joint law gives a positive
normalized kinetic trace on the actual filtered Fock columns. -/
theorem exists_filtered_energy_centre (η : 𝓢(ℝ, ℂ)) (hη : (𝓕 η : 𝓢(ℝ, ℂ)) 0 ≠ 0)
    {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ c₀ > 0, ∀ {ι : Type} [Fintype ι] {r A lo hi : ℝ},
      0 < r → 0 < A → lo ≤ hi → ∀ (v : ι → x.H.E),
      (∀ i, Supported x (filtered x r A (v i)) (fun _ k _ => BH.Body.energy c k ∈ Icc lo hi)) →
      (0 < (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖filtered x r A (v i)‖ ^ 2) →
      ((Fintype.card ι : ℝ)⁻¹ * (∑ i, ∑ j : Axis, ‖momentumRead x r A j (v i)‖ ^ 2) ≤
        M * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖filtered x r A (v i)‖ ^ 2)) →
      ∃ e ∈ Icc (lo - b / A) (hi + b / A),
        (∫ t in Icc (-b) b, ‖(𝓕 η : 𝓢(ℝ, ℂ)) t‖ ^ 2) *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖filtered x r A (v i)‖ ^ 2) /
            (4 * (A * (hi - lo) + 2 * b)) < filteredKineticTrace x r η A c₀ e v := by
  let φ : 𝓢(ℝ, ℂ) := 𝓕 η
  have hcore := schwartzSquare_core_pos φ (t := 0) ⟨neg_lt_zero.mpr hb, hb⟩ hη
  obtain ⟨c₀, hc₀, chooseCentre⟩ :=
    exists_uniform_energy_centre (χ := fun t => ‖φ t‖ ^ 2) (φ.continuous.norm.pow 2).measurable
      (fun t => sq_nonneg _) (schwartzSquare_integrable φ).1 (schwartzSquare_integrable φ).2
      hb hM hcore
  refine ⟨c₀, hc₀, ?_⟩
  intro ι inst r A lo hi hr hA hlohi v hw hmass hbudget
  let w i := filtered x r A (v i)
  let μ := energyMomentumLaw x w
  have hmassEq : μ.real univ = _ := energyMomentumLaw_mass x w
  have hmom := energyMomentumLaw_momentum x w hA (fun i j => momentumRead x r A j (v i))
    (fun i j => filtered_charge_graph x hr A j (v i))
  obtain ⟨e, he, _, htrace⟩ := chooseCentre μ (hmassEq.symm ▸ hmass) hlohi hA
    (energyMomentumLaw_window x w hw) (energyMomentumLaw_nonneg x w) hmom.1
    (by rw [hmom.2, hmassEq]; exact hbudget)
  rw [(filteredKineticTrace_eq_integral x hr η A c₀ e v).2, hmassEq] at htrace
  exact ⟨e, he, htrace⟩

end Law

end QG.Scalar.Binding.PressureFillingEnergyFilter
