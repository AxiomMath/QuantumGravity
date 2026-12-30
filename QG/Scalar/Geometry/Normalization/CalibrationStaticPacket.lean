import QG.Scalar.Geometry.Normalization.CalibrationRelativeCharge
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Geometry.Normalization.CoreExtension

/-! The summed physical displacement samples the ADM packet at the exact
scale R⁻². The dilation derivative thereby fixes the classical coefficient. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition
open private core_toAmp_add core_toAmp_smul from QG.Scalar.Geometry.Normalization.CoreExtension
open private dilate_add from QG.Scalar.Geometry.Normalization.RecenterShear

variable {c : Constants} {x : Realized c}

private theorem dilation_smul (L a : ℝ) (f : Amp) :
    dilate L (a • f) = a • dilate L f := by
  funext k i
  simp only [dilate, Pi.smul_apply, Complex.real_smul]
  ring

/-- Combining the exact Weyls is equivalent a.e. to changing the
macroscopic packet along its energy direction at parameter R⁻². -/
theorem calibration_displacement_packet (c : Constants) {R : ℝ} (hR : 0 < R) (y b : Amp) :
    R • dilate (length c R) (toAmp units (packet y b ((R⁻¹)^2))) =ᵐ[volume]
      R • dilate (length c R) (toAmp units y) + dilate (length c R) (R⁻¹ • b) := by
  have hL : 0 < length c R := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne'
  have hAmp := core_toAmp_smul units ((R⁻¹)^2) (toEnergy units b)
  change toAmp units ((R⁻¹)^2 • toEnergy units b) = (R⁻¹)^2 • toAmp units (toEnergy units b)
    at hAmp
  simp only [packet, core_toAmp_add, hAmp, dilate_add, dilation_smul, smul_add, smul_smul,
    show R * (R⁻¹)^2 = R⁻¹ by field_simp [hR.ne']]
  filter_upwards [hq.ae (QG.Scalar.Fields.toAmp_toEnergy units b)] with k hk
  funext i
  change toAmp units (toEnergy units b) (length c R • k) = b (length c R • k) at hk
  simp only [Pi.add_apply, Pi.smul_apply, dilate, hk]

private theorem staticCalibrationLaw_congr (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (ρ : State x.H) (s : Amp) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) : staticCalibrationLaw E S B ρ f s =
        staticCalibrationLaw E S B ρ g s := by
  have hEq (u : x.H.E) : E.W S B f u = E.W S B g u := by
    have hl : Tendsto (fun _ : ℕ => ampLp f) atTop (𝓝 (ampLp g)) :=
      ampLp_congr hf hg he ▸ tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds
      (E.W_tendsto S B (fun _ : ℕ => hf) hg hl u)
  unfold staticCalibrationLaw
  congr 1
  funext i
  rw [hEq]

/-- The actual spectral law on the moved preparation is the static law
at the canonical packet and the original ordinary recentering. -/
theorem loaded_energy_law_packet
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    (w : Field x) (ρ σ : State x.H) {R : ℝ} (hR : 0 < R) (y s b : Amp)
    (hy : Amplitude (R • dilate (length c R) (toAmp units y)))
    (hb : Amplitude (dilate (length c R) (R⁻¹ • b)))
    (hσ : ∀ i, σ.vec i = loadOrder w R y s b (ρ.vec i)) :
    moments σ x.D.energy = staticCalibrationLaw E S B ρ
      (R • dilate (length c R) (toAmp units (packet y b ((R⁻¹)^2)))) (dilate (length c R) s) := by
  rw [loaded_energy_law_static E S B hx w ρ σ R y s b hy hb hσ]
  have he := (calibration_displacement_packet c hR y b).symm
  have hf := amplitude_add hy hb
  have hg : Amplitude (R • dilate (length c R) (toAmp units (packet y b ((R⁻¹)^2)))) := by
    refine ⟨fun i => (memLp_congr_ae (he.mono fun k hk => congrFun hk i)).1 (hf.1 i), ?_⟩
    filter_upwards [he, hf.2] with k hk hs
    rwa [← hk]
  exact staticCalibrationLaw_congr E S B ρ _ hf hg he

/-- The actual intermediate (covariance-only) reading has a finite first
moment on the prepared columns with all fixed energy power graphs. -/
theorem staticCalibrationMean_covariance_integrable
    {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    (w : Field x) {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
    {R : ℝ} (hL : 0 < length c R) {y s : Amp} (hs : recentered D x R s)
    (hy : Amplitude (R • dilate (length c R) (toAmp units y)))
    (hyWeight : ∀ m : ℕ,
      Amplitude (weightAmp (labelWeight m) (R • dilate (length c R) (toAmp units y))))
    (ρ : State x.H) (hρ : ∀ q ≥ (0 : ℝ), ∃ u : ℕ → x.H.E,
      (∀ i, Graph (x.F.energy.power q) (ρ.vec i) (u i)) ∧ Summable (fun i => ‖u i‖ ^ 2)) :
    Integrable id (staticCalibrationLaw E S B ρ
      (R • dilate (length c R) (toAmp units y)) (dilate (length c R) s)) := by
  let U := loadOrder w R y s 0
  let σ : State x.H :=
    ⟨fun i => U (ρ.vec i), ρ.trace_one.congr_fun fun i => by rw [U.norm_map]⟩
  have hb0 : dilate (length c R) (R⁻¹ • (0 : Amp)) = 0 := by
    ext k i
    simp [dilate]
  have hb : Amplitude (dilate (length c R) (R⁻¹ • (0 : Amp))) := hb0.symm ▸ zero_amplitude
  have hbw (m : ℕ) : Amplitude (weightAmp (labelWeight m) (dilate (length c R) (R⁻¹ • (0 : Amp)))) := by
    rw [hb0, show weightAmp (labelWeight m) 0 = 0 by ext k i; simp [weightAmp]]
    exact zero_amplitude
  obtain ⟨z, hz, hSum⟩ := loaded_power_columns hAssigned E S B hx w D hL hs hy hb
    hyWeight hbw ρ hρ (1 / 2) (by norm_num)
  have hlaw := loaded_energy_law_static E S B hx w ρ σ R y s 0 hy hb (fun _ => rfl)
  rw [hb0, add_zero] at hlaw
  rw [← hlaw]
  exact loaded_integrable_of_power_columns w ρ σ R y s 0 (fun _ => rfl) z hz hSum

private theorem toEnergy_smul_eq (a : ℝ) (v : Amp) :
    toEnergy units (a • v) = a • toEnergy units v := by
  funext k i
  simp only [toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul]
  ring

/-- The differential used by the physical calibration is evaluated along
the precise normalized packet curve of the small load. -/
theorem calibration_packet_classical_limit {y : Amp} {z : Aux} (M : Branch y z)
    (v : Amp) (a : ℝ)
    (hd : HasDerivAt (M.energy ∘ packet y v) (M.energy y) 0) :
    Tendsto (fun R : ℝ => R^2 * (M.energy (packet y (a • v) ((R⁻¹)^2)) - M.energy y))
      atTop (𝓝 (a * M.energy y)) := by
  have hDer : HasDerivAt (M.energy ∘ packet y (a • v)) (a * M.energy y) 0 := by
    have h₀ : HasDerivAt (fun t : ℝ => t * a) a 0 := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const a
    have hOuter : HasDerivAt (M.energy ∘ packet y v) (M.energy y) (0 * a) := by
      simpa only [zero_mul] using hd
    have hh : HasDerivAt ((M.energy ∘ packet y v) ∘ fun t : ℝ => t * a)
        (M.energy y * a) 0 := hOuter.comp 0 h₀
    simpa only [Function.comp_def, packet, toEnergy_smul_eq, smul_smul, mul_comm a] using hh
  have ht : Tendsto (fun R : ℝ => (R⁻¹)^2) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact pow_ne_zero _ (inv_ne_zero hR.ne')
  refine (hDer.tendsto_slope_zero.comp ht).congr fun R => ?_
  have hZero : packet y (a • v) 0 = y := by simp [packet]
  simp only [Function.comp_apply, zero_add, hZero, inv_pow, inv_inv, smul_eq_mul]

/-- Only the relative error between the two readings of the same Gaussian
is needed to transfer the ADM dilation slope to the true spectral charge. -/
theorem calibration_staticDilation_of_classicalRemainder
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    {y : Amp} {z : Aux} (M : Branch y z) (v : Amp) (a : ℝ)
    (ρ : ℝ → State x.H) (s : ℝ → Amp)
    (hd : HasDerivAt (M.energy ∘ packet y v) (M.energy y) 0)
    (hRemainder : Tendsto (fun R : ℝ =>
      let f := R • dilate (length c R) (toAmp units y)
      let b := dilate (length c R) (R⁻¹ • (a • v))
      let d := dilate (length c R) (s R)
      R * (staticCalibrationMean E S B (ρ R) (f + b) d -
        staticCalibrationMean E S B (ρ R) f d) -
        c.mass * (R^2 * (M.energy (packet y (a • v) ((R⁻¹)^2)) - M.energy y)))
      atTop (𝓝 0)) :
    Tendsto (fun R : ℝ =>
      let f := R • dilate (length c R) (toAmp units y)
      let b := dilate (length c R) (R⁻¹ • (a • v))
      let d := dilate (length c R) (s R)
      R * (staticCalibrationMean E S B (ρ R) (f + b) d -
        staticCalibrationMean E S B (ρ R) f d))
      atTop (𝓝 (c.mass * (a * M.energy y))) := by
  have ht := hRemainder.add ((calibration_packet_classical_limit M v a hd).const_mul c.mass)
  simpa only [sub_add_cancel, zero_add] using ht

end QG.Scalar.Geometry.PriorGaussian
