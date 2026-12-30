import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
import QG.Scalar.Fields.Occupation.FockSector

/-! Finite-momentum sections of the fixed-momentum reserve are genuine
four-particle Fock vectors in the same Cartesian chart. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical ENNReal

namespace QG.Scalar.Scattering

open CellFrame (atSpatial)
open CellReserve RadialDelay CellProfiles LogMass
open private trialSpatialChart_quasi trialNormalization trialSectors from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private trialJacobian_pos from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private freeTotal_atSpatial from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
open private cartesian_transportedProfile_mul from QG.Scalar.Scattering.Reserves.ReserveHalfCartesianReturn
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

variable {c : Constants} (x : Realized c) (M : UpperMesh) (ϑ : LogMass.Cutoff)
  (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)

private def cutReserveWave (B : Set Space3) : Sector 4 := fun q =>
  if (total (c.hbar • q)).2 ∈ B then
    fun σ => Complex.I ^ s * cartesian c (transportedProfile (fourProfile c M ϑ j)
      (fourReserveShapeColumn right s odd k)) q σ
  else 0

private theorem trialNormalization_eq_sqrt (c : Constants) :
    trialNormalization c = Real.sqrt ((c.hbar ^ 3)⁻¹) := by
  rw [Real.sqrt_eq_rpow, trialNormalization]

include x in
private theorem cutReserveWave_atSpatial (B : Set Space3) (P : Space3) (q : Shell 3)
    (σ : Spins 4) :
    (trialNormalization c : ℂ) * cutReserveWave (c := c) M ϑ j right s odd k B (atSpatial c P q) σ =
      if P ∈ B then fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 q σ else 0 := by
  unfold cutReserveWave
  rw [total_atSpatial]
  split_ifs with hp
  · rw [fourReserveCartesianRealColumn_installed x, trialNormalization_eq_sqrt,
      cartesian_transportedProfile_mul]
    rfl
  · simp

set_option maxHeartbeats 650000 in
include x in
private theorem cutReserveWave_valid {B : Set Space3} (hB : MeasurableSet B)
    (hEligible : B ⊆ {P | eligible c M j P}) (hFin : volume B < ⊤) :
    SymmetricSector (cutReserveWave (c := c) M ϑ j right s odd k B) := by
  let w := cutReserveWave (c := c) M ϑ j right s odd k B
  refine ⟨fun σ => ?_, fun τ => ae_of_all _ (fun q σ => ?_), ae_of_all _ (fun q => ?_)⟩
  · let f : (Space3 × Shell 3) → ℂ :=
      fun z => if z.1 ∈ B then fourReserveCartesianRealColumn c M ϑ j right s odd k z.1 3 z.2 σ else 0
    have hf : Measurable f := by
      change Measurable ((Prod.fst ⁻¹' B).indicator (fun z : Space3 × Shell 3 =>
        fourReserveCartesianRealColumn c M ϑ j right s odd k z.1 3 z.2 σ))
      exact (measurable_fourReserveCartesianRealColumn c M ϑ j right s odd k 3 σ).indicator (measurable_fst hB)
    have hNorm : ∀ᵐ P : Space3 ∂volume,
        (∫⁻ q : Shell 3, ‖f (P,q)‖ₑ ^ 2) ≤ B.indicator 1 P := by
      filter_upwards [ae_fourReserveInternalColumn_wave c M ϑ j right s odd,
        ae_fourReserveInternalColumn_orthonormal c M ϑ j] with P hW hO
      by_cases hp : P ∈ B
      · let u := fourReserveInternalColumn c M ϑ j right s odd k P
        have hEq : ∀ᵐ q : Shell 3 ∂volume, f (P,q) = u 3 σ q := by
          filter_upwards [hW (hEligible hp) k] with q hq
          exact (ite_eq_left hp).trans (hq σ).symm
        have hu : ‖u‖ = 1 := ((hO (hEligible hp)).1 right s odd).norm_eq_one k
        have hle : ‖u 3 σ‖ ≤ 1 := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u 3) σ).trans
          ((lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u 3).trans_eq hu)
        rw [lintegral_congr_ae (hEq.mono fun _ hq => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hq),
          ← enorm_Lp_sq, indicator_of_mem hp]
        rw [← ofReal_norm]
        exact (pow_le_pow_left₀ (zero_le (a := ENNReal.ofReal ‖u 3 σ‖)) (ENNReal.ofReal_le_one.mpr hle) 2).trans_eq (one_pow 2)
      · simp [f, hp]
    have hInt : (∫⁻ z, ‖f z‖ₑ ^ 2 ∂(volume : Measure Space3).prod (volume : Measure (Shell 3))) < ⊤ := by
      rw [lintegral_prod _ (hf.enorm.pow_const _).aemeasurable]
      exact ((lintegral_mono_ae hNorm).trans_eq (lintegral_indicator_one hB)).trans_lt hFin
    have hUncut (q : Shell 4) : f ((trialSpatialChart c 3).symm q) = (trialNormalization c : ℂ) * w q σ := by
      let z := (trialSpatialChart c 3).symm q
      have h := (cutReserveWave_atSpatial x M ϑ j right s odd k B z.1 z.2 σ).symm
      change f z = (trialNormalization c : ℂ) * w (trialSpatialChart c 3 z) σ at h
      rw [(trialSpatialChart c 3).apply_symm_apply q] at h
      exact h
    have hmeas : Measurable (fun q : Shell 4 => (trialNormalization c : ℂ) * w q σ) := by
      simpa only [← hUncut, Function.comp_def] using hf.comp (trialSpatialChart c 3).symm.measurable
    have hscaled : MemLp (fun q : Shell 4 => (trialNormalization c : ℂ) * w q σ) 2 volume := by
      apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
      refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      simp only [Real.enorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [← (trialSpatialChart_measurePreserving c 3).lintegral_comp (hmeas.enorm.pow_const _),
        trialSpatialMeasure, Measure.prod_smul_left, lintegral_smul_measure]
      have he (z : Space3 × Shell 3) : (trialNormalization c : ℂ) * w (trialSpatialChart c 3 z) σ = f z :=
        cutReserveWave_atSpatial x M ϑ j right s odd k B z.1 z.2 σ
      have hEq : (∫⁻ z, ‖(trialNormalization c : ℂ) * w (trialSpatialChart c 3 z) σ‖ₑ ^ 2
          ∂(volume : Measure Space3).prod (volume : Measure (Shell 3))) =
          ∫⁻ z, ‖f z‖ₑ ^ 2 ∂(volume : Measure Space3).prod (volume : Measure (Shell 3)) :=
        lintegral_congr fun z => congrArg (fun b : ℂ => ‖b‖ₑ ^ 2) (he z)
      change ENNReal.ofReal ((c.hbar ^ 3)⁻¹) * (∫⁻ z,
        ‖(trialNormalization c : ℂ) * w (trialSpatialChart c 3 z) σ‖ₑ ^ 2
          ∂(volume : Measure Space3).prod (volume : Measure (Shell 3))) < ⊤
      rw [hEq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hInt
    have hγ : (trialNormalization c : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (trialJacobian_pos c) _).ne'
    convert hscaled.const_smul (trialNormalization c : ℂ)⁻¹ using 1
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul]
    rfl
  · have hsum : total (c.hbar • (q ∘ τ)) = total (c.hbar • q) := by
      change total ((c.hbar • q) ∘ τ) = total (c.hbar • q)
      exact total_perm _ _
    unfold cutReserveWave
    rw [hsum]
    split_ifs
    · exact congrArg (Complex.I ^ s * ·) (fourReserveCartesianColumn_perm c M ϑ j right s odd k q σ τ)
    · rfl
  · unfold cutReserveWave
    split_ifs
    · intro σ l
      exact (spinScreened_const_mul (Complex.I ^ s) (fourReserveCartesianColumn_screen c M ϑ j right s odd k q)) l σ
    · exact fun _ l => Boson.screen_zero (q l)

set_option maxHeartbeats 650000 in
/-- Localize one of the actual reserve columns to a finite-measure set of
eligible physical momenta and realize it as a genuine Fock section. -/
theorem exists_fourReservePhysicalSection {B : Set Space3} (hB : MeasurableSet B)
    (hEligible : B ⊆ {P | eligible c M j P}) (hFin : volume B < ⊤) :
    ∃ v : trialPositive x, trialOccupationFour x v = v ∧
      ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x v P =
        B.indicator (fourReserveInternalColumn c M ϑ j right s odd k) P := by
  obtain ⟨u, hu, hzero⟩ := Fields.single_sector (trialSectors x)
    (cutReserveWave_valid x M ϑ j right s odd k hB hEligible hFin)
  have hU (n : ℕ) (hn : n ≠ 4) : x.F.wave n u =ᵐ[volume] 0 := hzero n hn
  have hFour : x.F.number.P {(4 : ℝ)} u = u := by
    have hm := (BindingSourceCoefficients.mem_occupation_iff x.F 3 u).2 hU
    obtain ⟨z, hz⟩ := hm
    have hp : x.F.number.P {(4 : ℝ)} * x.F.number.P {(4 : ℝ)} = x.F.number.P {(4 : ℝ)} := by
      rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
    change x.F.number.P {(4 : ℝ)} z = u at hz
    rw [← hz]
    exact DFunLike.congr_fun hp z
  have hVac : x.F.number.P {(0 : ℝ)} u = 0 := by
    have h := x.F.number.inter {(0 : ℝ)} {(4 : ℝ)} (measurableSet_singleton _) (measurableSet_singleton _)
    have he : ({0} : Set ℝ) ∩ {4} = ∅ := by norm_num [Set.ext_iff]
    rw [he] at h
    have hEmpty := (Recognition.lawZero x.F.number MeasurableSet.empty u).mp measure_empty
    rw [← hFour]
    change (x.F.number.P {(0 : ℝ)} * x.F.number.P {(4 : ℝ)}) u = 0
    rw [← h, hEmpty]
  let v : trialPositive x := ⟨u, hVac⟩
  refine ⟨v, Subtype.ext hFour, ?_⟩
  have hBun (n : ℕ) (σ : Spins (n+1)) := trialPositiveBundle_ae x v n σ
  have hLow (n : ℕ) (hn : n ≠ 3) : ∀ᵐ P : Space3 ∂volume,
      ∀ᵐ q : Shell n ∂volume, x.F.wave (n+1) u (atSpatial c P q) = 0 :=
    Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae (hU (n+1) (by omega)))
  have hHigh : ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell 3 ∂volume,
      x.F.wave 4 u (atSpatial c P q) = cutReserveWave (c := c) M ϑ j right s odd k B (atSpatial c P q) :=
    Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c 3).ae hu)
  have hLowAll (n : ℕ) : ∀ᵐ P : Space3 ∂volume, n ≠ 3 →
      ∀ᵐ q : Shell n ∂volume, x.F.wave (n+1) u (atSpatial c P q) = 0 := by
    by_cases hn : n = 3
    · simp [hn]
    · exact (hLow n hn).mono (fun _ h _ => h)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hBun n)),
    ae_all_iff.mpr hLowAll, hHigh,
    ae_fourReserveInternalColumn_wave c M ϑ j right s odd] with P h₁ h₂ h₃ h₄
  by_cases hP : P ∈ B
  · rw [indicator_of_mem hP]
    apply lp.ext
    funext n
    apply lp.ext
    funext σ
    apply Lp.ext
    by_cases hn : n = 3
    · subst n
      filter_upwards [h₁ 3 σ, h₃, h₄ (hEligible hP) k] with q hv hw hq
      rw [hv, show (v : x.H.E) = u from rfl, hw, cutReserveWave_atSpatial x M ϑ j right s odd k B,
        ite_eq_left hP, hq σ]
    · rw [fourReserveInternalColumn, lp.single_apply_ne _ _ _ hn]
      filter_upwards [h₁ n σ, h₂ n hn, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with q hv hw hq
      rw [hv, show (v : x.H.E) = u from rfl, hw, Pi.zero_apply, mul_zero]
      exact hq.symm
  · rw [indicator_of_notMem hP]
    apply lp.ext
    funext n
    apply lp.ext
    funext σ
    apply Lp.ext
    by_cases hn : n = 3
    · subst n
      filter_upwards [h₁ 3 σ, h₃, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with q hv hw hq
      rw [hv, show (v : x.H.E) = u from rfl, hw, cutReserveWave_atSpatial x M ϑ j right s odd k B,
        ite_eq_right hP]
      exact hq.symm
    · filter_upwards [h₁ n σ, h₂ n hn, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with q hv hw hq
      rw [hv, show (v : x.H.E) = u from rfl, hw, Pi.zero_apply, mul_zero]
      exact hq.symm

end QG.Scalar.Scattering
