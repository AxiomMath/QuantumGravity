import QG.Scalar.Dynamics.Radiation.Counting.LargeFreeChargeFrame
import QG.Scalar.Geometry.Dirichlet.FluxLaw
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! The fitted endpoint charge in energy coordinates and physical units. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Fields
open QG.Scalar.Geometry.Dirichlet (fluxAmp fluxAmp_bound)
open private flux_eq_pair xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw
open private normAmp_eq_integral_density from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private sqAmp_integrable sqAmp_nonneg from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
open private amplitude_of_ae_eq normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

private theorem endpoint_sq_smul (a : ℝ) (y : Amp) (k : Space3) :
    ScalarModel.sq (a • y) k = a ^ 2 * ScalarModel.sq y k := by
  simp only [ScalarModel.sq, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

/-- Energy data have charge given by their squared norm and their unit
radial flux. The factors of hbar cancel exactly against those in toAmp. -/
theorem meanCharge_toAmp_endpoint (c : Constants) {y : Amp} (hy : Amplitude y) :
    meanCharge c (toAmp c y) = ((normAmp y) ^ 2, flux y) := by
  let f (k : Space3) : Space3 := (ScalarModel.sq y k / ‖k‖) • k
  have hs := sqAmp_integrable hy
  have hf : Integrable f := by
    have hInv : Measurable (fun k : Space3 => ‖k‖⁻¹) := continuous_norm.measurable.inv
    apply hs.mono' ((hs.aestronglyMeasurable.mul hInv.aestronglyMeasurable).smul
      continuous_id.aestronglyMeasurable)
    exact .of_forall fun k => by
      change ‖(ScalarModel.sq y k * ‖k‖⁻¹) • k‖ ≤ ScalarModel.sq y k
      rw [← div_eq_mul_inv, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sqAmp_nonneg y k) (norm_nonneg _))]
      by_cases hk : ‖k‖ = 0
      · simpa only [hk, mul_zero] using sqAmp_nonneg y k
      · rw [div_mul_cancel₀ _ hk]
  have hPoint : (fun k => ScalarModel.sq (toAmp c y) k • quantum c k) =ᵐ[volume]
      fun k => (ScalarModel.sq y k, f k) := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
    have hq : c.hbar * ‖k‖ ≠ 0 := mul_ne_zero c.quantum.ne' hn
    have hSq : ScalarModel.sq (toAmp c y) k = (c.hbar * ‖k‖)⁻¹ * ScalarModel.sq y k := by
      change ScalarModel.sq ((Real.sqrt (c.hbar * ‖k‖))⁻¹ • y) k = _
      rw [endpoint_sq_smul, inv_pow, Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))]
    rw [hSq, quantum, smul_smul, nullVec]
    apply Prod.ext
    · change ((c.hbar * ‖k‖)⁻¹ * ScalarModel.sq y k * c.hbar) * ‖k‖ = ScalarModel.sq y k
      field_simp [c.quantum.ne']
    · change (((c.hbar * ‖k‖)⁻¹ * ScalarModel.sq y k * c.hbar) • k) = (ScalarModel.sq y k / ‖k‖) • k
      congr 1
      field_simp [c.quantum.ne']
  unfold meanCharge
  have hNorm : normAmp y = Real.sqrt (∫ k, ScalarModel.sq y k) := normAmp_eq_integral_density hy
  rw [integral_congr_ae hPoint, integral_pair hs hf, hNorm,
    Real.sq_sqrt (integral_nonneg (sqAmp_nonneg y))]
  rfl

private theorem endpoint_flux_smul (a : ℝ) (y : Amp) : flux (a • y) = a ^ 2 • flux y := by
  simp only [flux, ← integral_smul, endpoint_sq_smul, smul_smul, mul_div_assoc]

private theorem endpoint_energy_charge_tendsto {l : Filter ℕ} {u : ℕ → Amp} {y : Amp}
    (hu : ∀ n, Amplitude (u n)) (hy : Amplitude y)
    (h : Tendsto (fun n => normAmp (u n-y)) l (𝓝 0)) :
    Tendsto (fun n => ((normAmp (u n)) ^ 2, flux (u n))) l
      (𝓝 ((normAmp y) ^ 2, flux y)) := by
  have hLp := (ampLp_tendsto hu hy).mpr h
  have hEnergy : Tendsto (fun n => (normAmp (u n)) ^ 2) l (𝓝 ((normAmp y) ^ 2)) := by
    simpa only [ampLp_norm (hu _), ampLp_norm hy] using hLp.norm.pow 2
  have huu : ∀ n, X 0 (u n) := fun n => by simpa only [X,xWeight_zero] using hu n
  have hyy : X 0 y := by simpa only [X,xWeight_zero] using hy
  have hFlux : Tendsto (fun n => flux (u n)) l (𝓝 (flux y)) := by
    have hVec : Tendsto (fun n j => flux (u n) j) l (𝓝 (fun j => flux y j)) := by
      apply tendsto_pi_nhds.mpr
      intro j
      have hUj (n : ℕ) : Amplitude (fluxAmp j (u n)) := by
        simpa only [X,xWeight_zero] using (fluxAmp_bound j (huu n)).1
      have hYj : Amplitude (fluxAmp j y) := by
        simpa only [X,xWeight_zero] using (fluxAmp_bound j hyy).1
      have hLpj : Tendsto (fun n => ampLp (fluxAmp j (u n))) l (𝓝 (ampLp (fluxAmp j y))) := by
        apply (ampLp_tendsto hUj hYj).mpr
        apply squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) _ h
        apply Eventually.of_forall
        intro n
        have hX : X 0 (u n-y) := by simpa only [X,xWeight_zero] using amplitude_sub (hu n) hy
        have he : fluxAmp j (u n-y) = fluxAmp j (u n) - fluxAmp j y := by
          funext k
          exact smul_sub _ _ _
        change normAmp (fluxAmp j (u n) - fluxAmp j y) ≤ normAmp (u n-y)
        simpa only [xNorm,xWeight_zero,he] using (fluxAmp_bound j hX).2
      have hPair := pair_tendsto hUj hu hYj hy hLpj hLp
      simpa only [← flux_eq_pair j (huu _), ← flux_eq_pair j hyy, Function.comp_def] using
        (Complex.continuous_re.tendsto _).comp hPair
    have hTo : Continuous (WithLp.toLp 2 : (Axis → ℝ) → Space3) := by fun_prop
    exact (hTo.tendsto _).comp hVec
  exact hEnergy.prodMk_nhds hFlux

/-- The common nonlinear centre C = L (F_L(y), flux y), divided by L b⁴,
converges to the physical mean charge. The O(b⁶) fitted scalar correction
leaves an O(b²) error in its normalized time component. -/
theorem fittedEndpoint_centre_tendsto {c : Constants} {l : Filter ℕ}
    {L b : ℕ → ℝ} (y : ℕ → Amp) (F : ℝ → Amp → ℝ) {r : Amp}
    (hR : SmoothEnergy (toEnergy c r))
    (hL : ∀ᶠ n in l, 0 < L n) (hb : ∀ᶠ n in l, b n ≠ 0)
    (hb₀ : Tendsto b l (𝓝 0))
    (hu : ∀ n, Amplitude ((b n ^ 2)⁻¹ • y n))
    (hY : Tendsto (fun n => normAmp ((b n ^ 2)⁻¹ • y n - toEnergy c r)) l (𝓝 0))
    {A : ℝ}
    (hFit : ∀ᶠ n in l, |F (L n) (y n) - (normAmp (y n)) ^ 2| ≤ A * |b n| ^ 6) :
    Tendsto (fun n => (L n * b n ^ 4)⁻¹ • (L n • (F (L n) (y n), flux (y n)) : Four))
      l (𝓝 (meanCharge c r)) := by
  let u (n : ℕ) : Amp := (b n ^ 2)⁻¹ • y n
  let δ (n : ℕ) := (b n ^ 4)⁻¹ * (F (L n) (y n) - (normAmp (y n)) ^ 2)
  have hδ : Tendsto δ l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => A * (b n)^2)
    · filter_upwards [hb,hFit] with n hbn hF
      dsimp only [δ]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
      refine (mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr (by positivity))).trans_eq ?_
      rw [show |b n| ^ (6 : ℕ) = (b n ^ 2) ^ 3 by rw [pow_mul |b n| 2 3, sq_abs]]
      field_simp
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hb₀.pow 2).const_mul A
  have hy : Amplitude (toEnergy c r) := by simpa only [X,xWeight_zero] using hR 0
  have hC := endpoint_energy_charge_tendsto hu hy hY
  have hD : Tendsto (fun n => (δ n, (0 : Space3))) l (𝓝 (0 : Four)) :=
    hδ.prodMk_nhds tendsto_const_nhds
  have hMean : meanCharge c r = ((normAmp (toEnergy c r)) ^ 2, flux (toEnergy c r)) := by
    rw [← meanCharge_toAmp_endpoint c hy]
    unfold meanCharge
    exact integral_congr_ae ((toAmp_toEnergy c r).mono fun k hk => by simp only [ScalarModel.sq, hk])
  rw [hMean]
  have hTotal := hC.add hD
  rw [add_zero] at hTotal
  apply hTotal.congr'
  filter_upwards [hL,hb] with n hLn hbn
  have hScale : y n = b n ^ 2 • u n := by dsimp [u]; rw [smul_inv_smul₀ (pow_ne_zero 2 hbn)]
  have hScalar : (L n * b n ^ 4)⁻¹ * L n = (b n ^ 4)⁻¹ := by field_simp
  rw [smul_smul, hScalar]
  change (normAmp (u n) ^ 2 + δ n, flux (u n) + 0) =
    ((b n ^ 4)⁻¹ * F (L n) (y n), (b n ^ 4)⁻¹ • flux (y n))
  apply Prod.ext
  · have hE : normAmp (y n) ^ 2 = b n ^ 4 * normAmp (u n) ^ 2 := by
      rw [show normAmp (y n) = normAmp (b n ^ 2 • u n) by rw [← hScale],
        normAmp_real_smul _ (hu n), abs_of_nonneg (sq_nonneg _)]
      ring
    dsimp only [δ]
    rw [hE]
    field_simp
    ring
  · change flux (u n) + 0 = (b n ^ 4)⁻¹ • flux (y n)
    rw [add_zero]
    change flux ((b n ^ 2)⁻¹ • y n) = _
    rw [endpoint_flux_smul, inv_pow, ← pow_mul]

/-- The displaced coherent scalar equals the fitted spatial centre in
moment units at every nonzero signed strength. -/
theorem fittedEndpoint_spatial_defect_eq_zero (c : Constants) (j : Fin 3)
    {L b : ℝ} (hb : b ≠ 0) (y : Amp) (F : ℝ) (hy : SmoothEnergy ((b ^ 2)⁻¹ • y))
    (hg : Amplitude (toAmp c ((b ^ 2)⁻¹ • y))) :
    let g := toAmp c ((b ^ 2)⁻¹ • y)
    let C : Four := L • (F, flux y)
    (L * b ^ 2) * (pairAmp g (weightAmp (fun k => at4 (quantum c k) j.succ) g)).re -
      (b ^ 2)⁻¹ * C.2 j = 0 := by
  dsimp only
  have he : SmoothEnergy (toEnergy c (toAmp c ((b ^ 2)⁻¹ • y))) := by
    intro m
    exact amplitude_of_ae_eq (hy m) ((toEnergy_toAmp c ((b ^ 2)⁻¹ • y)).symm.mono
      fun k hk => by simp only [xWeight, weightedAmp, hk])
  have h0 : Amplitude ((b ^ 2)⁻¹ • y) := by simpa only [X, xWeight_zero] using hy 0
  rw [freeClock_charge_center hg he, meanCharge_toAmp_endpoint c h0, endpoint_flux_smul]
  change (L * b ^ 2) * (((b ^ 2)⁻¹) ^ 2 * flux y j) - (b ^ 2)⁻¹ * (L * flux y j) = 0
  field_simp
  ring

/-- Before dividing by b², the coherent and fitted centres differ only
by the physical scalar energy correction. -/
theorem fittedEndpoint_raw_centre_defect (c : Constants) {L b : ℝ} (hb : b ≠ 0)
    (y : Amp) (F : ℝ) (hy : Amplitude y) :
    (L * b ^ 4) • meanCharge c (toAmp c ((b ^ 2)⁻¹ • y)) - L • (F, flux y) =
      (L * ((normAmp y) ^ 2 - F), 0) := by
  rw [meanCharge_toAmp_endpoint c (line_valid hy _), normAmp_real_smul _ hy,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), endpoint_flux_smul]
  have hScale : (L * b ^ 4) * ((b ^ 2)⁻¹) ^ 2 = L := by field_simp
  apply Prod.ext
  · change (L * b ^ 4) * (((b ^ 2)⁻¹) * normAmp y) ^ 2 - L * F = _
    rw [mul_pow, ← mul_assoc, hScale]
    change L * (normAmp y) ^ 2 - L * F = L * ((normAmp y) ^ 2 - F)
    ring
  · change (L * b ^ 4) • (((b ^ 2)⁻¹) ^ 2 • flux y) - L • flux y = 0
    rw [smul_smul, hScale, sub_self]

end QG.Scalar.Dynamics.Radiation
