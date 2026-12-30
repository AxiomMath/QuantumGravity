import QG.Scalar.Geometry.CalibrationNative.NativeCompactDateStage
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation
import QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
import QG.Scalar.Geometry.CalibrationNative.NativeFractionFit

/-! Coherent number-domain and headroom on the exact native launch germs. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (neighbouring)
open NativeCoherentPlane NativeCountLaw NativeFractionFit
open private stageAmp stageAmp_valid stageAmp_apply stageAmp_norm toAmp_toEnergy_valid
  from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection
open private amplitude_finset_sum from QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality
open private poissonExp_integrable from QG.Scalar.Geometry.CalibrationNative.NativePoissonTail
open private probe_cutoff_rescale from QG.Scalar.Geometry.Radial.Mesh.RadialNativeProbeInstall

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The exact count law gives square-root domain for every physical
coherent column, including its spectator modes. -/
theorem coherent_number_root_domain {H : Hilbert} {h : ℝ} (F : Fock H h)
    {v : Amp} (hv : Amplitude v) : F.D v F.o ∈ F.number.root.domain := by
  change F.D v F.o ∈ (F.number.mult QG.Recognition.rad).domain
  rw [F.number.domain _ QG.Recognition.radMeas, coherent_count_law F hv,
    integrable_map_measure (QG.Recognition.radMeas.norm.pow_const 2).aestronglyMeasurable
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable]
  apply (poissonExp_integrable (countRate v) 1).mono'
    ((measurable_of_countable _).aestronglyMeasurable)
  exact .of_forall fun n => by
    change ‖‖QG.Recognition.rad (n : ℝ)‖ ^ 2‖ ≤ Real.exp (1 * (n : ℝ))
    rw [QG.Recognition.radSq (Nat.cast_nonneg n), Real.norm_of_nonneg (Nat.cast_nonneg n), one_mul]
    linarith only [Real.add_one_le_exp (n : ℝ)]

/-- A strict bare number bound gives a positive margin on the full
annular germ at any positive radius and any stage. -/
theorem native_count_headroom_of_center {c : Constants} (x : Realized c) (b : Plateau)
    {R : ℝ} (hR : 0 < R) (j : ℕ) {y : Amp} (hy : Amplitude (toAmp units y))
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Annular (v i)) {η : ℝ}
    (hMean : (R / r j) ^ 2 * normAmp (toAmp units y) ^ 2 < b.edge j - η) :
    ∀ᶠ p : Fin n → ℝ in 𝓝 0,
      let u := nativeVector (x := x) j (NativeFractionFit.nativePlane R j y v p)
      u ∈ x.F.number.root.domain ∧ rawMean x.F.number u ≤ (r j)^2 * (b.edge j - η) := by
  let f := stageAmp c R j y
  let a (i : Fin n) := stageAmp c R j (toEnergy units (v i))
  have hf : Amplitude f := stageAmp_valid c hR j hy
  have ha (i : Fin n) : Amplitude (a i) := stageAmp_valid c hR j (toAmp_toEnergy_valid (hv i).1)
  let u (p : Fin n → ℝ) := f + ∑ i, p i • a i
  have hsum (p : Fin n → ℝ) : Amplitude (∑ i, p i • a i) :=
    amplitude_finset_sum _ _ (fun i _ => amplitude_smul (p i : ℂ) (ha i))
  have hu (p : Fin n → ℝ) : Amplitude (u p) := amplitude_add hf (hsum p)
  have hLp (p : Fin n → ℝ) :
      ampLp (u p) = ampLp f + ∑ i, p i • ampLp (a i) := by
    change ampLp (f + ∑ i, p i • a i) = _
    rw [ampLp_add hf (hsum p)]
    change ampLp f + ampLp (∑ i, (p i : ℂ) • a i) =
      ampLp f + ∑ i, (p i : ℂ) • ampLp (a i)
    rw [ampLp_sum _ _ (fun i => amplitude_smul (p i : ℂ) (ha i))]
    simp_rw [ampLp_smul _ (ha _)]
  have hCont : Continuous (fun p => normAmp (u p) ^ 2) := by
    simp_rw [← ampLp_norm (hu _), hLp]
    fun_prop
  have hr : 0 < r j := by unfold r; positivity
  have hN : normAmp (u 0) ^ 2 < (r j)^2 * (b.edge j - η) := by
    have hScaled := mul_lt_mul_of_pos_left hMean (sq_pos_of_pos hr)
    have hEq : (r j)^2 * ((R / r j)^2 * normAmp (toAmp units y)^2) =
        (R * normAmp (toAmp units y))^2 := by field_simp
    rw [hEq] at hScaled
    simpa [u, f, stageAmp_norm c hR j hy] using hScaled
  filter_upwards [hCont.continuousAt.eventually (Iio_mem_nhds hN)] with p hp
  have hEq : nativeVector (x := x) j (NativeFractionFit.nativePlane R j y v p) =
      x.F.D (u p) x.F.o := by
    rw [NativeFractionFit.nativePlane, nativeVector, ← stageAmp_apply, map_add, map_sum]
    simp_rw [map_smul]
    rfl
  rw [hEq]
  exact ⟨coherent_number_root_domain x.F (hu p),
    (coherent_mean_eq x.F (hu p)).trans_le (le_of_lt hp)⟩

/-- For a supplied uniform coefficient bound and dilation limit, a
constant edge gives a common unit count margin and eventually clears
the stronger cut-off inequality. The taper is rescaled from a supplied
smooth plateau. -/
theorem exists_uniform_native_count_plateau (base : Plateau) {B L : ℝ}
    (hB : 0 ≤ B) :
    ∃ b : Plateau, (∀ j (y : Amp) {R : ℝ}, 0 < R → R / r j ≤ L →
      normAmp (toAmp units y)^2 ≤ B →
      (R / r j)^2 * normAmp (toAmp units y)^2 < b.edge j - 1) ∧
      (∀ᶠ j in atTop, b.edge j ≤ r j) := by
  let e := L^2 * B + 2
  have he : 0 < e := by dsimp only [e]; positivity
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  let b : Plateau := {
    edge := fun _ => e
    taper := fun _ t => base.taper 0 ((base.edge 0 / e) * t)
    slow := fun ε hε => by
      have ht := (tendsto_rpow_atTop hε).comp hr
      filter_upwards [ht.eventually_ge_atTop e] with j hj
      simpa only [zero_add, abs_of_pos he, Function.comp_apply] using hj
    smooth := fun _ => ⟨he, probe_cutoff_rescale (base.smooth 0).2 (base.smooth 0).1 he⟩ }
  refine ⟨b, ?_, hr.eventually_ge_atTop e⟩
  intro j y R hR hLe hBound
  have hRr : 0 ≤ R / r j := div_nonneg hR.le (by unfold r; positivity)
  have h := mul_le_mul (pow_le_pow_left₀ hRr hLe 2) hBound (sq_nonneg _) (sq_nonneg _)
  change _ < L ^ 2 * B + 2 - 1
  linarith

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
