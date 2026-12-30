import QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedSymbolBound
import QG.Scalar.Geometry.Flow.ReadingFirst

/-! A Lebesgue bound for the original translated fraction integral on the
native activation slabs, using the fixed annular probe products. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped FourierTransform InnerProductSpace ComplexConjugate ENNReal Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Boson QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active activation units)
open QG.Canonical.ClockMargins (referencePath)

open private pair_translate_fourier from QG.Scalar.Geometry.Radial.Mesh.RadialStageTube
open private fourier_ae_eq_Lp from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private pair_toAmp_left from QG.Scalar.Geometry.Flow.ReadingFirst

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

private theorem scalar_annular_bound {p : Amp} (hp : Annular p) :
    ∃ C ≥ (0 : ℝ), ∀ k, ‖p k sc‖ ≤ C := by
  obtain ⟨a, b, _, _, hs⟩ := hp.2.2
  have hc : Continuous (fun k => ‖p k sc‖) := ((hp.2.1 sc 0).continuous).norm
  have hB := ((isCompact_closedBall (0 : Space3) b).image_of_continuousOn hc.continuousOn).bddAbove
  obtain ⟨C, hC⟩ := hB
  refine ⟨max C 0, le_max_right _ _, fun k => ?_⟩
  by_cases hk : k ∈ closedBall (0 : Space3) b
  · exact (hC ⟨k, hk, rfl⟩).trans (le_max_left _ _)
  · have hn : ¬ ‖k‖ ∈ Icc a b := fun h => hk (by simpa only [mem_closedBall, dist_zero_right] using h.2)
    simp only [hs k hn, Pi.zero_apply, norm_zero, le_max_iff, le_refl, or_true]

private theorem scalar_probe_product_memLp {p z : Amp} (hp : Annular p) (hz : Amplitude z) :
    MemLp (fun k => conj (p k sc) * z k sc) 2 volume := by
  obtain ⟨C, _, hC⟩ := scalar_annular_bound hp
  have hm : Continuous (fun k => conj (p k sc)) :=
    Complex.continuous_conj.comp ((hp.2.1 sc 0).continuous)
  refine (hz.1 sc).of_le_mul (c := C) (hm.aestronglyMeasurable.mul (hz.1 sc).aestronglyMeasurable)
    (.of_forall fun k => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)

private theorem scalar_probe_fourier {p z : Amp} (y : Space3) :
    pairAmp p (scalar (DS.translate y z)) =
      𝓕 (fun k => conj (p k sc) * z k sc) ((2 * Real.pi)⁻¹ • y) := by
  rw [QG.Canonical.BH.FractionSymbol.scalar_translate, pair_translate_fourier]
  apply congrArg (fun f : Space3 → ℂ => 𝓕 f ((2 * Real.pi)⁻¹ • y))
  funext k
  rw [Fintype.sum_sum_type]
  simp [scalar, sc]

private theorem norm_toLp_sq {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [Real.rpow_two, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖f x‖)

/-- Plancherel for the actual translated scalar probe. The spectral product
is supported in the same fixed annulus as the probe. -/
theorem scalar_probe_translation_power_integral {p z : Amp}
    (hp : Annular p) (hz : Amplitude z) :
    Integrable (fun y => ‖pairAmp p (scalar (DS.translate y z))‖ ^ 2) ∧
    (∫ y, ‖pairAmp p (scalar (DS.translate y z))‖ ^ 2) =
      (2 * Real.pi) ^ (3 : ℕ) * ∫ k, ‖p k sc‖ ^ 2 * ‖z k sc‖ ^ 2 := by
  let f (k : Space3) := conj (p k sc) * z k sc
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have h₂ : MemLp f 2 volume := scalar_probe_product_memLp hp hz
  have h₁ : Integrable f := by
    refine (amplitude_integrable hp.1 (amplitude_scalar_part hz)).congr (.of_forall fun k => ?_)
    change (∑ i, conj (p k i) * scalar z k i) = f k
    rw [Fintype.sum_sum_type]
    simp [f, scalar, sc]
  let F : FourierLp := 𝓕 (h₂.toLp f)
  have hFAE : 𝓕 f =ᵐ[volume] (⇑F : Space3 → ℂ) := fourier_ae_eq_Lp h₁ h₂
  have hF₂ : MemLp (𝓕 f) 2 volume := (memLp_congr_ae hFAE).2 (Lp.memLp F)
  have hFint := (memLp_two_iff_integrable_sq_norm hF₂.aestronglyMeasurable).mp hF₂
  refine ⟨(hFint.comp_smul hc.ne').congr (.of_forall fun y =>
      congrArg (fun a : ℂ => ‖a‖ ^ 2) (scalar_probe_fourier y).symm), ?_⟩
  simp_rw [scalar_probe_fourier]
  change (∫ y, ‖𝓕 f (c • y)‖ ^ 2) =
    (2 * Real.pi) ^ (3 : ℕ) * ∫ k, ‖p k sc‖ ^ 2 * ‖z k sc‖ ^ 2
  rw [Measure.integral_comp_smul_of_nonneg volume (fun y => ‖𝓕 f y‖ ^ 2) c (hR := hc.le),
    finrank_euclideanSpace_fin, smul_eq_mul, show (c ^ 3)⁻¹ = (2 * Real.pi) ^ (3 : ℕ) by
      dsimp only [c]; rw [inv_pow, inv_inv]]
  congr 1
  calc
    (∫ y, ‖𝓕 f y‖ ^ 2) = ∫ y, ‖F y‖ ^ 2 := integral_congr_ae
      (hFAE.mono fun y h => congrArg (fun a : ℂ => ‖a‖ ^ 2) h)
    _ = ‖F‖ ^ 2 := by
      symm
      simpa only [Lp.toLp_coeFn] using norm_toLp_sq (Lp.memLp F)
    _ = ‖h₂.toLp f‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ k, ‖f k‖ ^ 2 := norm_toLp_sq h₂
    _ = ∫ k, ‖p k sc‖ ^ 2 * ‖z k sc‖ ^ 2 := by
      simp only [f, norm_mul, Complex.norm_conj, mul_pow]

private theorem probe_pair_toEnergy {p z : Amp} (y : Space3) :
    pairAmp p (scalar (DS.translate y z)) =
      pairAmp (toAmp units p) (DS.translate y (toEnergy units (scalar z))) := by
  rw [pair_toAmp_left, QG.Canonical.BH.FractionSymbol.scalar_translate]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume (0 : Space3)] with k hk
  have h := (Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hk))).ne'
  apply Finset.sum_congr rfl
  intro i _
  simp only [toAmp, toEnergy, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul]
  simp only [smul_eq_mul, Complex.ofReal_inv]
  have hn : (↑(Real.sqrt (units.hbar * ‖k‖)) : ℂ) ≠ 0 := by exact_mod_cast h
  field_simp [hn]

private theorem probePower_le_energy (s : Schedule) {j : ℕ} (S : Stage s j)
    {z : Amp} (hz : Amplitude (toEnergy units (scalar z))) (y : Space3) :
    probePower S.probe (DS.translate y z) ≤
      (∑ i, normAmp (toAmp units (S.probe i)) ^ 2) * normAmp (toEnergy units (scalar z)) ^ 2 := by
  rw [probePower, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [probe_pair_toEnergy, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  have h := pair_bound (annular_toAmp (c := units) (S.probes i).1) (amplitude_translated hz y)
  rwa [normAmp_translate_exact] at h

private theorem stage_probePower_translation_integral {s : Schedule} {j : ℕ} (S : Stage s j)
    {z : Amp} (hz : Amplitude z) :
    Integrable (fun y => probePower S.probe (DS.translate y z)) ∧
    (∫ y, probePower S.probe (DS.translate y z)) =
      (2 * Real.pi) ^ (3 : ℕ) * ∑ i, ∫ k, ‖S.probe i k sc‖ ^ 2 * ‖z k sc‖ ^ 2 := by
  have h (i : Fin S.count) := scalar_probe_translation_power_integral (S.probes i).1 hz
  simp only [probePower]
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (h i).2)

/-- The exact native fitted integral is bounded by the fixed-support Fourier
products of the input and its installed probes. The symbol cap is needed only
on the original active projected orbit. No translation support radius is
needed in the estimate. -/
theorem stage_fitted_abs_le_probe_products {s : Schedule} {j : ℕ} (S : Stage s j)
    {z : Amp} (hz : Amplitude z) (he : Amplitude (toEnergy units (scalar z)))
    (hTube : S.onTube z) (hValid : S.valid)
    {M : ℝ} (hM : 0 ≤ M)
    (hSymbol : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      |S.localSymbol (S.project (DS.translate y z))| ≤ M) :
    |S.fitted z| ≤
      M * ((∑ i, normAmp (toAmp units (S.probe i)) ^ 2) * normAmp (toEnergy units (scalar z)) ^ 2) *
        ((2 * Real.pi) ^ (3 : ℕ) * ∑ i, ∫ k, ‖S.probe i k sc‖ ^ 2 * ‖z k sc‖ ^ 2) := by
  let W (y : Space3) := probePower S.probe (DS.translate y z)
  let U (y : Space3) := S.localSymbol (S.project (DS.translate y z))
  let B := (∑ i, normAmp (toAmp units (S.probe i)) ^ 2) * normAmp (toEnergy units (scalar z)) ^ 2
  have hU (y : Space3) : |U y| ≤ M := by
    by_cases hy : S.edge < probePower S.probe (S.project (DS.translate y z))
    · exact hSymbol y hy
    · simpa only [U, hValid.1 _ (le_of_not_gt hy), abs_zero] using hM
  have hW (y : Space3) : 0 ≤ W y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB (y : Space3) : W y ≤ B := probePower_le_energy s S he y
  obtain ⟨hInt, hEq⟩ := stage_probePower_translation_integral S hz
  change |∫ y, W y ^ 2 * U y| ≤ M * B * _
  calc
    _ ≤ ∫ y, |W y ^ 2 * U y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * B * W y := by
      apply integral_mono hTube.2.2.abs (hInt.const_mul (M * B))
      intro y
      change |W y ^ 2 * U y| ≤ M * B * W y
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), pow_two]
      calc
        W y * W y * |U y| ≤ W y * W y * M := mul_le_mul_of_nonneg_left (hU y)
          (mul_nonneg (hW y) (hW y))
        _ ≤ W y * B * M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB y) (hW y)) hM
        _ = M * B * W y := by ring
    _ = _ := by rw [integral_const_mul, hEq]


private theorem exists_annular_energy_probe_bound {p : Amp} (hp : Annular p) :
    ∃ C ≥ (0 : ℝ), ∀ k, ‖p k sc‖ ≤ C * Real.sqrt (units.hbar * ‖k‖) := by
  obtain ⟨M, hM, hBound⟩ := scalar_annular_bound hp
  obtain ⟨a, b, ha, _, hs⟩ := hp.2.2
  let W := Real.sqrt (units.hbar * a)
  have hW : 0 < W := Real.sqrt_pos.mpr (mul_pos units.quantum ha)
  refine ⟨M / W, div_nonneg hM hW.le, fun k => ?_⟩
  by_cases hk : ‖k‖ ∈ Icc a b
  · have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk.1 units.quantum.le)
    calc
      ‖p k sc‖ ≤ M := hBound k
      _ = (M / W) * W := (div_mul_cancel₀ M hW.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h (div_nonneg hM hW.le)
  · rw [hs k hk, Pi.zero_apply, norm_zero]
    positivity

private theorem probe_product_integral_le_energy {p z : Amp} (hp : Annular p)
    (hz : Amplitude z) (he : Amplitude (toEnergy units (scalar z))) {C : ℝ}
    (hBound : ∀ k, ‖p k sc‖ ≤ C * Real.sqrt (units.hbar * ‖k‖)) :
    (∫ k, ‖p k sc‖ ^ 2 * ‖z k sc‖ ^ 2) ≤ C ^ 2 * normAmp (toEnergy units (scalar z)) ^ 2 := by
  let e := toEnergy units (scalar z)
  have hE (k : Space3) : ‖e k sc‖ = Real.sqrt (units.hbar * ‖k‖) * ‖z k sc‖ := by
    simp only [e, toEnergy, weightedAmp, Pi.smul_apply, scalar, sc, Sum.elim_inr,
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hScalar : scalar e = e := by
    funext k i
    rcases i with ⟨i, j⟩ | ⟨⟩ <;> simp [e, scalar, sc, toEnergy, weightedAmp]
  have hi := (memLp_two_iff_integrable_sq_norm (he.1 sc).aestronglyMeasurable).mp (he.1 sc)
  have hpz := scalar_probe_product_memLp hp hz
  have hLeft : Integrable (fun k => ‖p k sc‖ ^ 2 * ‖z k sc‖ ^ 2) := by
    simpa only [norm_mul, Complex.norm_conj, mul_pow] using
      (memLp_two_iff_integrable_sq_norm hpz.aestronglyMeasurable).mp hpz
  have hn : lpNorm (fun k => e k sc) 2 volume = normAmp e := by
    rw [← normAmp_scalar_eq_lpNorm he, hScalar]
  calc
    _ ≤ ∫ k, C ^ 2 * ‖e k sc‖ ^ 2 := by
      apply integral_mono hLeft (hi.const_mul _)
      intro k
      change ‖p k sc‖ ^ 2 * ‖z k sc‖ ^ 2 ≤ C ^ 2 * ‖e k sc‖ ^ 2
      rw [hE, mul_pow (Real.sqrt _) _, ← mul_assoc, ← mul_pow C _]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBound k) 2) (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, ← norm_toLp_sq (he.1 sc), Lp.norm_toLp, toReal_eLpNorm, hn]

/-- One constant from the fixed annular stage probes turns a local symbol
cap into a quartic scalar energy bound. The constant is independent of
the input and its placement. -/
theorem stage_fitted_abs_le_scalar_energy {s : Schedule} {j : ℕ} (S : Stage s j) :
    ∃ K ≥ (0 : ℝ), ∀ {z : Amp}, Amplitude z → Amplitude (toEnergy units (scalar z)) →
      S.onTube z → S.valid → ∀ {M : ℝ}, 0 ≤ M →
      (∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
        |S.localSymbol (S.project (DS.translate y z))| ≤ M) →
      |S.fitted z| ≤ M * K * normAmp (toEnergy units (scalar z)) ^ 4 := by
  choose C _hC hBound using fun i => exists_annular_energy_probe_bound (S.probes i).1
  let D := (2 * Real.pi) ^ (3 : ℕ)
  let P := ∑ i, normAmp (toAmp units (S.probe i)) ^ 2
  let L := ∑ i, C i ^ 2
  refine ⟨D * P * L, by dsimp only [D,P,L]; positivity, ?_⟩
  intro z hz he hTube hValid M hM hSymbol
  let E := normAmp (toEnergy units (scalar z))
  have hProd : (∑ i, ∫ k, ‖S.probe i k sc‖ ^ 2 * ‖z k sc‖ ^ 2) ≤ L * E ^ 2 := by
    rw [show L * E ^ 2 = ∑ i, C i ^ 2 * E ^ 2 by simp only [L, Finset.sum_mul]]
    exact Finset.sum_le_sum fun i _ => probe_product_integral_le_energy
      (S.probes i).1 hz he (hBound i)
  calc
    |S.fitted z| ≤ M * (P * E ^ 2) * (D * ∑ i, ∫ k, ‖S.probe i k sc‖ ^ 2 * ‖z k sc‖ ^ 2) :=
      stage_fitted_abs_le_probe_products S hz he hTube hValid hM hSymbol
    _ ≤ M * (P * E ^ 2) * (D * (L * E ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProd (by dsimp only [D]; positivity))
        (by dsimp only [P]; positivity)
    _ = M * (D * P * L) * E ^ 4 := by ring


/-- The same fitted-symbol price controls both reference pulses at every
active ratio and throughout the original relative activation interval.
All dependence on the installed stage is in its probe and validity
constants. The caps concern the actual projected radial solves. -/
theorem referencePath_native_fitted_activation_le_cost {J : ℝ} (a : Canonical.BH.Pair J)
    {s : Schedule} {j : ℕ} (S : Stage s j) (hValid : S.valid) :
    ∃ K ≥ (0 : ℝ), ∀ {B M P : ℝ}, 0 ≤ B → ReferenceActivationCost a s 0 j B →
      ∀ (R : ℝ), active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
        let z := Canonical.BH.native R j (referencePath a i t)
        S.onTube z →
        (∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
          let q := S.radialData (S.project (DS.translate y z))
          mass (S.conformal q) ≤ M ∧
            ∀ x, |spatialMomentum units (toEnergy units q) (S.solve q) x 1 1| ≤ P) →
        ∀ x : Space3, |S.fitted (DS.translate x z)| ≤
          K * (2 + 3 * (6 * M * |units.gamma| * P) ^ 2) * B ^ 4 := by
  obtain ⟨C, hC, hBound⟩ := stage_fitted_abs_le_scalar_energy S
  obtain ⟨D, hD, hPhysical⟩ := stage_localSymbol_abs_le_of_physical_caps S hValid
  refine ⟨16 * C / D, by positivity, ?_⟩
  intro B M P hB hCost R hR i t ht z hTube hCaps x
  let N := 2 + 3 * (6 * M * |units.gamma| * P) ^ 2
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have ht' : t ∈ Icc 0 (200 * s.h (j + 4)) :=
    ⟨ht.1, ht.2.trans (activation_relative_le_fourth s hR)⟩
  let A := (a.ref i).evolution
  obtain ⟨hz, he, hEnergy⟩ := continuation_active_native_fourier A (A.launch 8 + t) R j hR
  have hZero : xWeight 0 (toEnergy units (scalar z)) = toEnergy units (scalar z) := by
    funext k
    simp only [xWeight, weightedAmp, pow_zero, one_smul]
  have he' : Amplitude (toEnergy units (scalar z)) := by
    have h := he 0
    change Amplitude (xWeight 0 (toEnergy units (scalar z))) at h
    rwa [hZero] at h
  have hE : normAmp (toEnergy units (scalar z)) ≤ 2 * B := by
    have h := (hEnergy 0).trans (mul_le_mul_of_nonneg_left (hCost i t ht').2 (by positivity))
    change normAmp (xWeight 0 (toEnergy units (scalar z))) ≤ _ at h
    simpa only [hZero, pow_zero, mul_one] using h
  have hLocal (y : Space3) (hy : S.edge < probePower S.probe (S.project (DS.translate y z))) :
      |S.localSymbol (S.project (DS.translate y z))| ≤ N / D := by
    obtain ⟨hM, hP⟩ := hCaps y hy
    exact hPhysical (hTube.2.1 y hy) hy hM hP
  rw [Stage.fitted_translate]
  calc
    |S.fitted z| ≤ N / D * C * normAmp (toEnergy units (scalar z)) ^ 4 :=
      hBound hz he' hTube hValid (div_nonneg hN hD.le) hLocal
    _ ≤ N / D * C * (2 * B) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 4) (by positivity)
    _ = 16 * C / D * N * B ^ 4 := by ring

end QG.Scalar.Geometry
