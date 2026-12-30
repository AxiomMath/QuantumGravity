import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingEnergyFilter
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSmoothCut

/-! The final smooth cutoff on the actual joint four-charge graph.
The error estimate applies to a whole coherent filling range. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral QG.Boson MeasureTheory Set Filter

namespace QG.Scalar.Binding.PressureFillingFinalWindow

open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open PressureFillingNeutralSpectral (momentumFrequency)
open PressureFillingNeutralFilter (bodyMomentum)
open PressureFillingEnergyFilter (bodyEnergy bodyEnergy_shell energyDeviation energyMomentumLabel)
open PressureFillingSmoothCut (energyMomentumMask energyMomentumMask_smooth
  energyMomentumMask_mem energyMomentumMask_support energyMomentumMask_error)
open BindingSourceRotation (wave_boost_rest)
open private spinMix_smul from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
open private energyDeviation_measurable momentumSymbol_measurable graph_sq_integrable
  momentum_symbol_sq from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingEnergyFilter

/-- Total comoving momentum in angular, dimensionless body units. -/
def bodySpatial (c : Constants) (q : Four) : Space3 := (2 * Real.pi) • momentumFrequency (c := c) q

theorem bodySpatial_shell (c : Constants) {n : ℕ} (k : Shell n) :
    bodySpatial c (freeTotal c.hbar k) = BH.Body.momentum c k := by
  rw [bodySpatial, momentumFrequency, freeTotal_space, ← Finset.smul_sum, smul_smul, smul_smul,
    BH.Body.momentum]
  congr 1
  field_simp [c.quantum.ne', Real.pi_ne_zero]

/-- The final positive spectral multiplier on the original charge. -/
def windowSymbol (c : Constants) (e σ : ℝ) (q : Four) : ℂ :=
  (energyMomentumMask e σ (bodyEnergy c q, bodySpatial c q) : ℂ)

theorem windowSymbol_bb (c : Constants) (e σ : ℝ) : IsBoundedBorel (windowSymbol c e σ) := by
  refine ⟨?_, 1, fun q => ?_⟩
  · apply Complex.continuous_ofReal.measurable.comp
    apply (energyMomentumMask_smooth e σ).continuous.measurable.comp
    unfold bodyEnergy bodySpatial momentumFrequency
    fun_prop
  · rw [windowSymbol, Complex.norm_real, Real.norm_of_nonneg (energyMomentumMask_mem e σ _).1]
    exact (energyMomentumMask_mem e σ _).2

variable {c : Constants} (x : Realized c)

/-- The exact final operator of the original realized Fock space. -/
def windowOp (e σ : ℝ) : Op x.H := x.F.charge.bounded (windowSymbol c e σ)

theorem windowOp_norm (e σ : ℝ) : ‖windowOp x e σ‖ ≤ 1 :=
  boundedNorm _ (windowSymbol_bb c e σ) zero_le_one (fun q => by
    rw [windowSymbol, Complex.norm_real, Real.norm_of_nonneg (energyMomentumMask_mem e σ _).1]
    exact (energyMomentumMask_mem e σ _).2)

theorem windowOp_wave (e σ : ℝ) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (windowOp x e σ v) k =
      (energyMomentumMask e σ (BH.Body.energy c k, BH.Body.momentum c k) : ℂ) • x.F.wave n v k := by
  simpa only [windowOp, windowSymbol, bodyEnergy_shell, bodySpatial_shell] using
    wave_bounded x (windowSymbol_bb c e σ) n v

/-- The cut supplies the exact ordinary energy and momentum shell on
every retained sector, preserving all preexisting spin and radial tests. -/
theorem windowOp_supported {e σ : ℝ} (hσ : 0 < σ) {v : x.H.E}
    {test : ∀ n, Shell n → Spins n → Prop} (hv : Supported x v test) :
    Supported x (windowOp x e σ v) (fun n k j => test n k j ∧
      |BH.Body.energy c k - e| < σ ∧ ‖BH.Body.momentum c k‖ < σ) := by
  intro n
  filter_upwards [windowOp_wave x e σ n v, hv n] with k hCut hV
  intro j hj
  have hRaw : x.F.wave n v k j ≠ 0 := fun h => hj (by rw [hCut, Pi.smul_apply, h, smul_zero])
  have hSym : energyMomentumMask e σ (BH.Body.energy c k, BH.Body.momentum c k) ≠ 0 :=
    fun h => hj (by rw [hCut, h, Complex.ofReal_zero, zero_smul, Pi.zero_apply])
  exact ⟨hV j hRaw, energyMomentumMask_support hσ hSym⟩

/-- Both components of the final shell window are invariant under the
original time-axis-fixing rotations. -/
theorem windowOp_singlet (e σ : ℝ) {v : x.H.E} (hv : RotationSinglet x v) :
    RotationSinglet x (windowOp x e σ v) := by
  intro L hL
  let R := (vacancyLorentzRotation L hL).val
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  let J := vacancyShellIsometry R.symm n
  have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  have hFixed := wave_boost_rest x.F L hL n v
  rw [hv L hL] at hFixed
  filter_upwards [wave_boost_rest x.F L hL n (windowOp x e σ v), hFixed,
    hJ.ae (windowOp_wave x e σ n v), windowOp_wave x e σ n v] with k hB hS hF hV
  change x.F.wave n (windowOp x e σ v) (J k) = _ at hF
  have hE : BH.Body.energy c (J k) = BH.Body.energy c k := by
    simp only [BH.Body.energy, BH.frequency, J, vacancyShellIsometry_apply, R.symm.norm_map]
  have hP : BH.Body.momentum c (J k) = R.symm (BH.Body.momentum c k) := by
    simp only [BH.Body.momentum, J, vacancyShellIsometry_apply, map_smul, map_sum]
  have hMask : energyMomentumMask e σ (BH.Body.energy c (J k), BH.Body.momentum c (J k)) =
      energyMomentumMask e σ (BH.Body.energy c k, BH.Body.momentum c k) := by
    simp only [energyMomentumMask, hE, hP, R.symm.norm_map]
  funext j
  rw [hB j, hF, hV, spinMix_smul, hMask, ← hS j]
  rfl

private theorem energyMomentum_components (c : Constants) (A e : ℝ) (q : Four) :
    ‖energyDeviation c A e q‖ ^ 2 +
      ∑ j : Axis, ‖bodyMomentum A j (momentumFrequency (c := c) q)‖ ^ 2 =
      A ^ 2 * ((bodyEnergy c q - e) ^ 2 + ‖bodySpatial c q‖ ^ 2) := by
  rw [show (∑ j : Axis, ‖bodyMomentum A j (momentumFrequency (c := c) q)‖ ^ 2) =
      A ^ 2 * (energyMomentumLabel c q).2 from momentum_symbol_sq (c := c) A q]
  simp only [energyDeviation, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    energyMomentumLabel, bodySpatial, norm_smul, Real.norm_eq_abs, sq_abs]
  ring

private theorem windowErr_point (c : Constants) {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (e : ℝ) (q : Four) :
    ‖(1 : ℂ) - windowSymbol c e σ q‖ ^ 2 ≤
      (4 / (A * σ) ^ 2) * (‖energyDeviation c A e q‖ ^ 2 +
        ∑ j : Axis, ‖bodyMomentum A j (momentumFrequency (c := c) q)‖ ^ 2) := by
  rw [energyMomentum_components, windowSymbol, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hEq : 4 / (A * σ) ^ 2 * (A ^ 2 * ((bodyEnergy c q - e) ^ 2 + ‖bodySpatial c q‖ ^ 2)) =
      4 / σ ^ 2 * ((bodyEnergy c q - e) ^ 2 + ‖bodySpatial c q‖ ^ 2) := by
    field_simp [hA.ne', hσ.ne']
  rw [hEq]
  exact energyMomentumMask_error hσ (bodyEnergy c q, bodySpatial c q)

/-- Relative cutoff error from the energy and the three momentum
readings at the same centre and scale. The norm is the actual Fock norm. -/
theorem windowOp_error {A e σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) {v d : x.H.E}
    {p : Axis → x.H.E} (hD : Graph (x.F.charge.mult (energyDeviation c A e)) v d)
    (hP : ∀ j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c))) v (p j)) :
    ‖v - windowOp x e σ v‖ ^ 2 ≤ (4 / (A * σ) ^ 2) * (‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2) := by
  let μ := x.F.charge.law v
  let f := windowSymbol c e σ
  let D := energyDeviation c A e
  let P (j : Axis) := bodyMomentum A j ∘ momentumFrequency (c := c)
  have hf : Measurable f := (windowSymbol_bb c e σ).1
  have hF : Graph (x.F.charge.mult f) v (windowOp x e σ v) :=
    graphBounded _ (windowSymbol_bb c e σ) v
  have hErr : Graph (x.F.charge.mult (1 - f)) v (v - windowOp x e σ v) := by
    simpa only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, neg_one_smul, ← sub_eq_add_neg] using
      graphAdd (bbOne (X := Four)).1 (hf.const_smul (-1 : ℂ))
        (graphOne x.F.charge v) (graphSmul hf hF (-1 : ℂ))
  have hDm := energyDeviation_measurable c A e
  have hPm (j : Axis) : Measurable (P j) := momentumSymbol_measurable c A j
  have hDi : Integrable (fun q => ‖D q‖ ^ 2) μ := graph_sq_integrable x hDm hD
  have hPi (j : Axis) : Integrable (fun q => ‖P j q‖ ^ 2) μ := graph_sq_integrable x (hPm j) (hP j)
  have hSum := integrable_finsetSum (μ := μ) Finset.univ (fun j _ => hPi j)
  have hEm : Measurable (fun q : Four => 1 - f q) := measurable_const.sub hf
  rw [graphNorm _ hEm hErr, graphNorm _ hDm hD]
  have hNorm (j : Axis) : ‖p j‖ ^ 2 = ∫ q, ‖P j q‖ ^ 2 ∂μ :=
    graphNorm x.F.charge (hPm j) (hP j)
  simp_rw [hNorm]
  rw [← integral_finsetSum Finset.univ (fun j _ => hPi j), ← integral_add hDi hSum, ← integral_const_mul]
  exact integral_mono (graph_sq_integrable x hEm hErr) ((hDi.add hSum).const_mul _)
    (windowErr_point c hA hσ e)

/-- A uniform squared RMS budget on the physical input gives a norm
loss with coefficient `2 * sqrt M / (A * σ)`. -/
theorem windowOp_error_of_moment {A e σ M : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hM : 0 ≤ M)
    {v d : x.H.E} {p : Axis → x.H.E} (hD : Graph (x.F.charge.mult (energyDeviation c A e)) v d)
    (hP : ∀ j, Graph (x.F.charge.mult (bodyMomentum A j ∘ momentumFrequency (c := c))) v (p j))
    (hRead : ‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2 ≤ M * ‖v‖ ^ 2) :
    ‖v - windowOp x e σ v‖ ≤ (2 * Real.sqrt M / (A * σ)) * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ (4 / (A * σ) ^ 2) * (‖d‖ ^ 2 + ∑ j, ‖p j‖ ^ 2) := windowOp_error x hA hσ hD hP
    _ ≤ (4 / (A * σ) ^ 2) * (M * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hRead (by positivity)
    _ = _ := by
      simp only [mul_pow, div_pow, Real.sq_sqrt hM]
      ring

end QG.Scalar.Binding.PressureFillingFinalWindow
