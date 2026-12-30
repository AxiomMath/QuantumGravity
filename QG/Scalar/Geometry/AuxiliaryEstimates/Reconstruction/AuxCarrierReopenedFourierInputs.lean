import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierChart
import QG.Scalar.Fields.Peierls.WaitBoundaryParameter
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseRegularity

/-! Scalar configuration, fixed-order spatial traces and the positive ADM
chart for the same reopened Fourier representatives. -/

noncomputable section
open Filter MeasureTheory Matrix Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry

open private posDef_of_eventually_symmetric from QG.Scalar.Fields.Peierls.WaitBoundaryParameter
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private evalMode_rapid_harmonic from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces
open private harmonic_phaseIndependent_zero evalMode_zeroHarmonic from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierRestartAddition

set_option maxRecDepth 3500

/-- In the symmetric chart, a small ADM offset gives a uniform half-identity
lower bound for the spatial metric and a half-unit lapse bound. -/
theorem exists_densityCauchy_positiveMargins :
    ∃ ε > (0 : ℝ), ∀ H : DensityValues, H.metric.IsSymm → ‖densityValueOffset H‖ < ε →
      (H.metric - (1 / 2 : ℝ) • (1 : Mat3)).PosDef ∧ H.metric.PosDef ∧
        1 / 2 < 1 + H.lapseCorrection := by
  let T := {z : ValueIndex → ℝ // (perturbValues (valueCoordinateMap z)).metric.IsSymm}
  let o : T := ⟨0, by simp [flatValues]⟩
  let M (z : T) := (perturbValues (valueCoordinateMap z.val)).metric - (1 / 2 : ℝ) • (1 : Mat3)
  have hM (i j : Axis) : ContinuousAt (fun z : T => M z i j) o := by
    change ContinuousAt (fun z : T => (1 : Mat3) i j + z.val (.inl (i,j)) - _) o
    exact (continuousAt_const.add ((continuous_apply _).comp continuous_subtype_val).continuousAt).sub
      continuousAt_const
  have hSym : ∀ᶠ z : T in 𝓝 o, (M z).IsSymm :=
    .of_forall fun z => z.property.sub (Matrix.isSymm_one.smul _)
  have hOne : ((1 / 2 : ℝ) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hP : (M o).PosDef := by
    have he : M o = (1 / 2 : ℝ) • (1 : Mat3) := by
      ext i j
      simp only [M, o, map_zero, perturbValues_zero, flatValues, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    exact he ▸ hOne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (posDef_of_eventually_symmetric hM hSym hP)
  refine ⟨min δ (1/2), lt_min hδ (by norm_num), fun H hS hB => ?_⟩
  let z : T := ⟨densityValueOffset H, by simpa only [perturbValues_densityValueOffset] using hS⟩
  have hz : dist z o < δ := by
    change dist (densityValueOffset H) 0 < δ
    rw [dist_zero_right]
    exact hB.trans_le (min_le_left _ _)
  have hStrong : (H.metric - (1 / 2 : ℝ) • (1 : Mat3)).PosDef := by
    simpa only [M, z, perturbValues_densityValueOffset] using hball hz
  have hL : ‖H.lapseCorrection‖ < 1 / 2 :=
    ((pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp (hB.trans_le (min_le_right _ _))) (.inr (.inl ()))
  have hFull := Matrix.PosDef.posSemidef_add hStrong.posSemidef hOne
  rw [sub_add_cancel] at hFull
  exact ⟨hStrong, hFull, by rw [Real.norm_eq_abs, abs_lt] at hL; linarith [hL.1]⟩

/-- The restart scalar position is a separate zero harmonic. -/
theorem restart_scalarMode_readout {S ξ : ℝ} {v : CarrierData} (hv : RestartInput S ξ v) :
    (∀ l, Measurable (ScalarModel.harmonic (v.q sc) l)) ∧
    modeSourceNorm 20 1 (ScalarModel.harmonic (v.q sc)) ≤ ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ) ∧
    ∀ Q θ x, evalMode Q (ScalarModel.harmonic (v.q sc)) θ x = (v.q sc 0 x : ℂ) := by
  have hm : modeSourceNorm 25 1 (ScalarModel.harmonic (v.q sc)) ≤ ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ) :=
    (modeSourceNorm_harmonic_le_aNorm 25 (Or.inl rfl) _).trans
      ((le_add_of_nonneg_left bot_le).trans ((le_add_of_nonneg_right bot_le).trans (hv.1.2.2.2 sc)))
  refine ⟨carrier_harmonic_measurable ((v.regular sc).1.2.1 0).continuous,
    (modeSourceNorm_order_mono (by decide : 20 ≤ 25) 1 _).trans hm, fun Q θ x => ?_⟩
  rw [evalMode_zeroHarmonic _ (fun _ h => harmonic_phaseIndependent_zero (fun t => (hv.1.2.2.1 sc t).1) h)]
  simpa [alongCarrier] using evalMode_rapid_harmonic (v.regular sc).1 (hv.2 sc).1
    (hm.trans_lt ENNReal.ofReal_lt_top) 0 0 x

/-- Finite density moments control the spatial trace in the exact readout. -/
theorem contDiff_mode_real_readout {n : ℕ} {Q θ : ℝ} {f : ModeDensity} {g : Function3}
    (hf : ∀ l, Measurable (f l)) (hn : modeSourceNorm n 1 f < (∞ : ℝ≥0∞))
    (hr : ∀ x, evalMode Q f θ x = (g x : ℂ)) : ContDiff ℝ n g := by
  have he : g = Complex.reCLM ∘ evalMode Q f θ := funext fun x => (congrArg Complex.re (hr x)).symm
  rw [he]
  exact Complex.reCLM.contDiff.comp (contDiff_evalMode_of_modeNorm Q θ n hf hn)

/-- Keep the scalar component of the same uncut affine configuration.
This is the original L¹ entrance plus the ordinary developed increment. -/
theorem carrierUncut_offerScalarMode {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ t : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    (U : CarrierUncutEvolution c P M Q ρ a v₀) (ht : t + 1 ∈ Icc (-ρ) ρ)
    {J : ℝ≥0∞} (hJ : ∀ s f, (∀ l, Measurable (f l)) →
      max (modeSourceNorm s 1 f) (modeSourceNorm s 2 f) ≤
        J * eLpNorm (cylinderWeightedMode (s+2) f) 2 phaseFrequencyMeasure)
    {A I : ℝ≥0∞}
    (ha : ModeConjugateSymmetric (sourceDensity 2 (a (.inr ()))))
    (hA : modeSourceNorm 20 1 (sourceDensity 2 (a (.inr ()))) ≤ A)
    (hI : eLpNorm (cylinderWeightedMode 22 (fun l ξ => U.state (t+1) (.inl (.inr ())) (l,ξ)))
      2 phaseFrequencyMeasure ≤ I) :
    ∃ f : ModeDensity, (∀ l, Measurable (f l)) ∧ modeSourceNorm 20 1 f ≤ A + J * I ∧
      ∀ θ x, evalMode Q f θ x = ((U.canonicalDevelopment θ).2 (t,x) : ℂ) := by
  let j : ReducedComponent := .inr ()
  let f := sourceDensity 2 (a j + U.increment (t+1) j)
  let inc : ModeDensity := fun l ξ => U.state (t+1) (.inl j) (l,ξ)
  have hm (l : ℤ) : Measurable (inc l) :=
    (Lp.stronglyMeasurable (U.state (t+1) (.inl j))).measurable.comp (measurable_const.prodMk measurable_id)
  have he (l : ℤ) : f l =ᵐ[volume] (sourceDensity 2 (a j) + inc) l := by
    refine (sourceDensity_add 2 _ _ l).trans ?_
    filter_upwards [U.increment_density (t+1) ht j l] with ξ hξ
    simp only [Pi.add_apply, inc, hξ]
  refine ⟨f, sourceDensity_measurable 2 _, ?_, fun θ x => ?_⟩
  · rw [modeSourceNorm_congr_ae he]
    exact (modeSourceNorm_add_le 20 le_rfl _ _).trans
      (add_le_add hA (((le_max_left _ _).trans (hJ 20 inc hm)).trans (mul_le_mul_right hI J)))
  · change evalMode Q f θ x = (U.configurationField θ j (t+1,x) : ℂ)
    change evalMode Q f θ x = ((evalMode Q f θ x).re : ℂ)
    rw [U.configuration_readout ht j θ x, evalMode_eq_ofReal_re ha θ x,
      evalMode_eq_ofReal_re ((cylinderRealityReflection_eq_iff _).mp (U.real (t+1) ht (.inl j))) θ x]
    simp

end QG.Scalar.Geometry.AuxiliaryPrice
