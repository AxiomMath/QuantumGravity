import QG.Scalar.Dynamics.Einstein.Opening.UnitWeights
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalVolume
import QG.Scalar.Integration.Propagation.RegisteredComovingKernel
import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic

/-! The fitted opening shear preserves the short-interval estimate in
physical leg-energy coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Boson.Labels Fields QG.Geometry
open Canonical.RadialDelay (legEnergy)
open QG.Scalar.Integration.RegisteredQuiet (kernel pullback_shift)
open private bounded_weight_realSection from QG.Scalar.Integration.Propagation.RegisteredComovingDual
open private integral_firstLeg from QG.Boson.Removal.Spin
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private dilate_smul_amp dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private inverse_sqrt_le_radial from QG.Scalar.Integration.Propagation.RegisteredComovingDoublePole
open private labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- The physical half-energy weight cancels the tested leg’s pole. -/
private theorem opening_shear_energy_symbol (k : Shell 3) (hk : ∑ j, k j = 0) :
    (Real.sqrt (responseMinRadius k))⁻¹ * Real.sqrt ‖k 1‖ ≤
      labelWeight 1 (k 0) * labelWeight 1 (k 2) := by
  have hTri : ‖k 1‖ ≤ ‖k 0‖ + ‖k 2‖ := by
    have he : k 1 = -(k 0 + k 2) := eq_neg_iff_add_eq_zero.mpr (by
      simpa [Fin.sum_univ_three, add_assoc, add_left_comm, add_comm] using hk)
    rw [he, norm_neg]
    exact norm_add_le _ _
  have hRoot : Real.sqrt ‖k 1‖ ≤ (1 + ‖k 0‖) * (1 + ‖k 2‖) := by
    have hB : Real.sqrt ‖k 1‖ ≤ 1 + ‖k 1‖ := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith only [sq_nonneg ‖k 1‖, norm_nonneg (k 1)]⟩
    exact hB.trans (by nlinarith only [hTri, mul_nonneg (norm_nonneg (k 0)) (norm_nonneg (k 2))])
  have hLeg (i : Fin 3) : (Real.sqrt ‖k i‖)⁻¹ ≤ 1 + ‖k i‖ ^ (-3/4 : ℝ) :=
    inverse_sqrt_le_radial ‖k i‖ _ (norm_nonneg _) (by norm_num)
  have hProduct (i : Fin 3) :
      (Real.sqrt ‖k i‖)⁻¹ * Real.sqrt ‖k 1‖ ≤ labelWeight 1 (k 0) * labelWeight 1 (k 2) := by
    rcases eq_or_ne i 1 with hi | hi
    · subst i
      calc
        _ ≤ 1 := inv_mul_le_one
        _ ≤ _ := one_le_mul_of_one_le_of_one_le (labelWeight_ge_one 1 _) (labelWeight_ge_one 1 _)
    have hle : (Real.sqrt ‖k i‖)⁻¹ ≤ (1 + ‖k 0‖ ^ (-3/4 : ℝ)) * (1 + ‖k 2‖ ^ (-3/4 : ℝ)) := by
      fin_cases i
      · exact (hLeg 0).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
      · exact False.elim (hi rfl)
      · exact (hLeg 2).trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
    refine (mul_le_mul hle hRoot (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    simp only [labelWeight, pow_one]
    ring
  unfold responseMinRadius
  rcases le_total ‖k 0‖ (min ‖k 1‖ ‖k 2‖) with h₀ | h₀
  · rw [min_eq_left h₀]
    exact hProduct 0
  rw [min_eq_right h₀]
  rcases le_total ‖k 1‖ ‖k 2‖ with h₁ | h₁
  · rw [min_eq_left h₁]
    exact hProduct 1
  · rw [min_eq_right h₁]
    exact hProduct 2

/-- Localize the exact comoving contraction to the support of the test weight. -/
private theorem opening_shear_test {c : Constants} (A : Shear c) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight 1) f) →
      ∀ {S : Set Space3}, MeasurableSet S → volume S < ⊤ →
      ∀ u d : realFrameSpace,
      frameRep d =ᵐ[volume] weightAmp (S.indicator (fun k => Real.sqrt (c.hbar * ‖k‖))) (frameRep u) →
      |(A.form (shift (dilate L f))).B (dilationFrame hL d) (shift (dilate L f))| ≤
        (C/L) * Real.sqrt (volume.real S) * normAmp (weightAmp (labelWeight 1) f)^2 * ‖u‖ := by
  obtain ⟨J, hJ, hKernel⟩ := kernel A
  refine ⟨Fintype.card (Spins 3) * (J * Real.sqrt c.hbar) * 4, by positivity, ?_⟩
  intro L hL f hf hfW S hS hFin u d hd
  obtain ⟨K, hKm, hKb, _, hEval⟩ := hKernel hL
  let U := dilationFrame hL
  let v := shift (dilate L f)
  let r := U.symm v
  let g := dilate L⁻¹ (frameRep v)
  let w := labelWeight 1
  let t := S.indicator (fun k : Space3 => Real.sqrt (c.hbar * ‖k‖))
  let D := J * Real.sqrt c.hbar / L
  let M := S.indicator (fun _ : Space3 => D)
  let K' (i : Spins 3) (k : Shell 3) : ℂ :=
    if ∑ j, k j = 0 then K i k * (t (k 1) : ℂ) / ((w (k 0) : ℂ) * (w (k 2) : ℂ)) else 0
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hw (k : Space3) : 0 < w k := zero_lt_one.trans_le (labelWeight_ge_one 1 k)
  have ht : Measurable t := (by fun_prop : Measurable (fun k : Space3 => Real.sqrt (c.hbar * ‖k‖))).indicator hS
  have hK'm (i : Spins 3) : Measurable (K' i) := by
    have hZero : MeasurableSet {k : Shell 3 | ∑ j, k j = 0} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    exact Measurable.ite hZero ((hKm i).mul ((ht.comp (measurable_pi_apply 1)).complex_ofReal) |>.div
      ((((LabelBounds.measurable_labelWeight 1).comp (measurable_pi_apply 0)).complex_ofReal).mul
        (((LabelBounds.measurable_labelWeight 1).comp (measurable_pi_apply 2)).complex_ofReal))) measurable_const
  have hK'b (i : Spins 3) (k : Shell 3) : ‖K' i k‖ ≤ M (k 1) := by
    have hM : 0 ≤ M (k 1) := indicator_nonneg (fun _ _ => hD) _
    by_cases hsum : ∑ j, k j = 0
    · by_cases hs : k 1 ∈ S
      · dsimp only [K', M, t]
        rw [ite_eq_left hsum, indicator_of_mem hs, indicator_of_mem hs, norm_div, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hw _).le,
          Real.norm_of_nonneg (hw _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        apply (div_le_iff₀ (mul_pos (hw _) (hw _))).mpr
        calc
          _ ≤ (J / L / Real.sqrt (responseMinRadius k)) * Real.sqrt (c.hbar * ‖k 1‖) :=
            mul_le_mul_of_nonneg_right (hKb i k hsum) (Real.sqrt_nonneg _)
          _ = D * ((Real.sqrt (responseMinRadius k))⁻¹ * Real.sqrt ‖k 1‖) := by
            rw [Real.sqrt_mul c.quantum.le]
            dsimp only [D]
            ring
          _ ≤ D * (w (k 0) * w (k 2)) :=
            mul_le_mul_of_nonneg_left (opening_shear_energy_symbol k hsum) hD
      · simp only [K', ite_eq_left hsum, t, indicator_of_notMem hs, Complex.ofReal_zero, mul_zero, zero_div, norm_zero]
        exact hM
    · simpa only [K', ite_eq_right hsum, norm_zero] using hM
  have hM : MemLp M 2 volume := memLp_indicator_const 2 hS.nullMeasurableSet D (Or.inr hFin.ne)
  have hMnorm : Real.sqrt (∫ k, M k ^ 2) = D * Real.sqrt (volume.real S) := by
    have hPow : (fun k => M k ^ 2) = S.indicator (fun _ => D ^ 2) := by
      funext k
      by_cases hk : k ∈ S <;> simp [M, hk]
    rw [hPow, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD]
  obtain ⟨hg, hgN⟩ := pullback_shift hL hf (b := w) (fun k => by simp [w, labelWeight]) hfW
  change Amplitude (weightAmp w g) at hg
  change normAmp (weightAmp w g) ≤ 2 * normAmp (weightAmp w f) at hgN
  have hr : frameRep r =ᵐ[volume] g := by
    have he := dilate_congr_amp (inv_pos.mpr hL) (dilationFrame_rep hL r)
    rw [show U r = v from U.apply_symm_apply v] at he
    simpa only [show dilate L⁻¹ (dilate L (frameRep r)) = frameRep r from by
      simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (frameRep r)] using he.symm
  have hrW : weightAmp w (frameRep r) =ᵐ[volume] weightAmp w g :=
    hr.mono (fun k hk => by simp only [weightAmp, hk])
  have hrValid := (amplitude_congr hrW).mpr hg
  have hrN := (normAmp_congr hrW).trans_le hgN
  let I (i : Spins 3) := ∫ p, spinTriple (i 0) (i 1) (i 2) (K' i)
    (weightAmp w g) (frameRep u) (weightAmp w (frameRep r)) p
  have hTerm (i : Spins 3) :
      (∫ p, firstLeg (i 0) (K i) g p * frameRep d p.1 (i 1) * frameRep r p.2 (i 2)) = I i := by
    rw [integral_firstLeg]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hd] with p hp
    have hsum : ∑ i, planeTriple p i = 0 := by
      rw [Fin.sum_univ_three]
      change p.1 + p.2 + (-p.1 - p.2) = 0
      abel
    have h₀ := Complex.ofReal_ne_zero.mpr (hw p.1).ne'
    have h₂ := Complex.ofReal_ne_zero.mpr (hw (-p.1 - p.2)).ne'
    change frameRep d p.2 = weightAmp t (frameRep u) p.2 at hp
    simp only [spinTriple, K', ite_eq_left hsum, hp, weightAmp, Pi.smul_apply,
      smul_eq_mul, show planeTriple p 0 = p.1 from rfl, show planeTriple p 1 = p.2 from rfl,
      show planeTriple p 2 = -p.1-p.2 from rfl]
    field_simp
  have hINorm (i : Spins 3) : ‖I i‖ ≤
      D * Real.sqrt (volume.real S) * (2 * normAmp (weightAmp w f)) * ‖u‖ *
        (2 * normAmp (weightAmp w f)) := by
    have h := spinTriple_bound (i 0) (i 1) (i 2) (hK'm i) hM (hK'b i) hg (frameRep_real u).1 hrValid
    rw [hMnorm, frame_normAmp] at h
    have hN : 0 ≤ normAmp (weightAmp w f) := Real.sqrt_nonneg _
    refine h.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgN
        (mul_nonneg hD (Real.sqrt_nonneg _))) (norm_nonneg _)) hrN (Real.sqrt_nonneg _)
      (by positivity)
  change |(A.form v).B (U d) v| ≤ _
  have hEq : (A.form v).B (U d) v = ∑ i, (I i).re := by
    have h := hEval v d r
    change (A.form v).B (U d) (U r) = ∑ i, (∫ p, firstLeg (i 0) (K i) g p *
      frameRep d p.1 (i 1) * frameRep r p.2 (i 2)).re at h
    rw [U.apply_symm_apply v] at h
    simpa only [hTerm] using h
  rw [hEq]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Complex.abs_re_le_norm _).trans (hINorm i))).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D, w]
      ring)

/-- The energy norm of the restricted configuration pays the square root of
its momentum volume after the comoving scaling cancels. -/
private theorem opening_shear_drift_interval {c : Constants} (A : Shear c) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight 1) f) →
      ∀ {S : Set Space3}, MeasurableSet S → volume S < ⊤ →
      (∀ k, k ∈ S ↔ -k ∈ S) → (∃ R, ∀ k ∈ S, ‖k‖ ≤ R) →
      let q := (L⁻¹ : ℝ) • (dilationFrame hL).symm
        ((A.form (shift (dilate L (L • f)))).drift (-1 / c.hbar))
      let g := S.indicator (toEnergy c (configuration q))
      Amplitude g ∧ normAmp g ≤ C * Real.sqrt (volume.real S) * normAmp (weightAmp (labelWeight 1) f)^2 := by
  obtain ⟨C, hC, hTest⟩ := opening_shear_test A
  let Ucost := C / c.hbar
  refine ⟨Ucost, div_nonneg hC c.quantum.le, ?_⟩
  intro L hL f hf hfW S hS hFin hEven hBound q g
  let U := dilationFrame hL
  let v := shift (dilate L f)
  let t := S.indicator (fun k : Space3 => Real.sqrt (c.hbar * ‖k‖))
  obtain ⟨R, hR⟩ := hBound
  have ht : Measurable t := (by fun_prop : Measurable (fun k : Space3 => Real.sqrt (c.hbar * ‖k‖))).indicator hS
  have ht₀ (k : Space3) : 0 ≤ t k := indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
  have htEven (k : Space3) : t (-k) = t k := by
    by_cases hk : k ∈ S
    · simp only [t, indicator_of_mem hk, indicator_of_mem ((hEven k).mp hk), norm_neg]
    · simp only [t, indicator_of_notMem hk, indicator_of_notMem (mt (hEven k).mpr hk)]
  have htBound (k : Space3) : |t k| ≤ Real.sqrt (c.hbar * max 0 R) := by
    rw [abs_of_nonneg (ht₀ k)]
    by_cases hk : k ∈ S
    · dsimp only [t]
      rw [indicator_of_mem hk]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((hR k hk).trans (le_max_right _ _)) c.quantum.le)
    · dsimp only [t]
      rw [indicator_of_notMem hk]
      exact Real.sqrt_nonneg _
  let e := weightAmp t (frameRep q)
  have he : RealSection e :=
    bounded_weight_realSection (frameRep_real q) ht htEven (Real.sqrt_nonneg _) htBound
  let u := realFrameOfAmp e he
  have hu : frameRep u =ᵐ[volume] e := realFrameOfAmp_rep _ _
  let drep := weightAmp t (frameRep u)
  have hdrep : RealSection drep :=
    bounded_weight_realSection (frameRep_real u) ht htEven (Real.sqrt_nonneg _) htBound
  let d := realFrameOfAmp drep hdrep
  have hd : frameRep d =ᵐ[volume] drep := realFrameOfAmp_rep _ _
  have hpair : pairAmp (frameRep q) drep = pairAmp e e := by
    apply integral_congr_ae
    filter_upwards [hu] with k hk
    apply Finset.sum_congr rfl
    intro a _
    simp only [drep, e, weightAmp, hk, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  have hInner : ⟪q, d⟫_ℝ = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, realFrame_inner_rep q d, realFrame_inner_rep u u,
      realFrame_pair_congr EventuallyEq.rfl hd, realFrame_pair_congr hu hu, hpair]
  have hDilation : q = L • U.symm ((A.form v).drift (-1 / c.hbar)) := by
    have hDrift : (A.form (shift (dilate L (L • f)))).drift (-1 / c.hbar) =
        L ^ 2 • (A.form v).drift (-1 / c.hbar) := by
      rw [show L • f = (L : ℂ) • f by rfl, dilate_smul_amp]
      exact A.wick_drift_smul (dilate_valid hL hf) L _
    dsimp only [q]
    rw [hDrift, map_smul, smul_smul]
    congr 1
    field_simp
  have hPrice : ⟪q, d⟫_ℝ = L / c.hbar * (A.form v).B (U d) v := by
    let W := (A.form v).drift (-1 / c.hbar)
    calc
      _ = ⟪L • U.symm W, d⟫_ℝ := congrArg (fun a : realFrameSpace => ⟪a, d⟫_ℝ) hDilation
      _ = L * ⟪U.symm W, d⟫_ℝ := real_inner_smul_left (U.symm W) d L
      _ = L * ⟪W, U d⟫_ℝ := by
        congr 1
        have h := U.inner_map_map (U.symm W) d
        exact h.symm.trans (congrArg (fun a : realFrameSpace => ⟪a, U d⟫_ℝ) (U.apply_symm_apply W))
      _ = _ := by
        let F : realFrameSpace →L[ℝ] ℝ := (A.form v).L
        have h : ⟪W, U d⟫_ℝ = (-(-1 / c.hbar)) * F (U d) :=
          (real_inner_smul_left (riesz F) (U d) _).trans
            (congrArg ((-(-1 / c.hbar)) * ·) (riesz_apply F (U d)))
        rw [h]
        dsimp only [F]
        rw [A.form_L, A.form_B, A.swap₂ v v (U d)]
        ring
  have hQ : ‖u‖ ≤ Ucost * Real.sqrt (volume.real S) * normAmp (weightAmp (labelWeight 1) f)^2 := by
    have h := hTest hL hf hfW hS hFin u d hd
    have hnonneg : 0 ≤ L / c.hbar := div_nonneg hL.le c.quantum.le
    have hb : ‖u‖^2 ≤ (Ucost * Real.sqrt (volume.real S) * normAmp (weightAmp (labelWeight 1) f)^2) * ‖u‖ := calc
      _ = |⟪q, d⟫_ℝ| := by rw [hInner, abs_of_nonneg (sq_nonneg _)]
      _ ≤ (L/c.hbar) * ((C/L) * Real.sqrt (volume.real S) * normAmp (weightAmp (labelWeight 1) f)^2 * ‖u‖) := by
        rw [hPrice, abs_mul, abs_of_nonneg hnonneg]
        exact mul_le_mul_of_nonneg_left h hnonneg
      _ = _ := by dsimp only [Ucost]; field_simp
    by_cases hz : ‖u‖ = 0
    · rw [hz]
      exact mul_nonneg (mul_nonneg (div_nonneg hC c.quantum.le) (Real.sqrt_nonneg _)) (sq_nonneg _)
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hb)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  have hConfig : g = undoScalar e := by
    funext k i
    by_cases hk : k ∈ S
    · by_cases hi : i = sc
      · simp [g, t, e, weightAmp, toEnergy, weightedAmp, configuration, undoScalar, hk, hi]
        ring
      · simp [g, t, e, weightAmp, toEnergy, weightedAmp, configuration, undoScalar, hk, hi]
    · simp [g, t, e, weightAmp, undoScalar, hk]
  rw [hConfig]
  have hNorm : normAmp (undoScalar e) = ‖u‖ := by
    rw [normAmp, undo_pair, ← normAmp, ← normAmp_congr hu, frame_normAmp]
  exact ⟨undo_valid he.1, hNorm.trans_le hQ⟩

private theorem opening_shear_incident_sup (c : Constants) {m : ℕ} (z : Fin m → Label) :
    ∃ D ≥ (0 : ℝ), ∀ p ∈ Submodule.span ℝ (Set.range z), freeEnergy p = 1 →
      ∀ {b : ℝ}, 0 < b → b ≤ 1 → ∀ k i, ‖toEnergy c (amplitude c.hbar (b • p)) k i‖ ≤ D := by
  let T := {p : Label | p ∈ Submodule.span ℝ (Set.range z) ∧ freeEnergy p = 1}
  have hT : IsCompact T := isCompact_freeEnergyUnitPlane c z
  let P (p : Label) (i : Component) :=
    SchwartzMap.seminorm ℝ 1 0 (transformSchwartz (sliceComponent i p.1)) +
    SchwartzMap.seminorm ℝ 0 0 (transformSchwartz (sliceComponent i p.2))
  have hP (i : Component) : Continuous (fun p => P p i) := by
    apply Continuous.add
    · exact ((schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm (1, 0)).comp
        (transformSchwartz.continuous.comp ((sliceComponent i).continuous.comp continuous_fst))
    · exact ((schwartz_withSeminorms ℝ Space3 ℂ).continuous_seminorm (0, 0)).comp
        (transformSchwartz.continuous.comp ((sliceComponent i).continuous.comp continuous_snd))
  have hC (i : Component) : ∃ K ≥ (0 : ℝ), ∀ p ∈ T, P p i ≤ K := by
    obtain ⟨K, hK⟩ := hT.bddAbove_image (hP i).continuousOn
    exact ⟨max 0 K, le_max_left _ _, fun p hp => (hK (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩
  choose K hK hBound using hC
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK i, ?_⟩
  intro p hp hUnit b hb hb₁ k i
  have hInc : ‖toEnergy c (amplitude c.hbar p) k i‖ ≤ P p i := by
    by_cases hk : k = 0
    · subst k
      simp only [toEnergy, weightedAmp, norm_zero, mul_zero, Real.sqrt_zero, zero_smul, Pi.zero_apply]
      exact add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
    have hr := norm_pos_iff.mpr hk
    have ht : 0 < c.hbar * ‖k‖ := mul_pos c.quantum hr
    have hRatio : Real.sqrt (c.hbar * ‖k‖) / Real.sqrt (2 * c.hbar * ‖k‖) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by linarith only [ht] : 0 < 2*c.hbar*‖k‖))]
      exact Real.sqrt_le_sqrt (by linarith only [ht])
    simp only [toEnergy, weightedAmp, amplitude, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, Complex.norm_real]
    rw [mul_div_left_comm]
    have hNum : ‖(‖k‖ : ℂ) * fourierSlice p.1 k i + Complex.I * fourierSlice p.2 k i‖ ≤ P p i := by
      apply (norm_add_le _ _).trans
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k), Complex.norm_I, one_mul,
        fourierSlice_component, P]
      exact add_le_add (by simpa only [pow_one, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 1 0 (transformSchwartz (sliceComponent i p.1)) k)
        (SchwartzMap.norm_le_seminorm ℝ _ _)
    exact (mul_le_of_le_one_right (norm_nonneg _) hRatio).trans hNum
  rw [amplitude_smul_label]
  have hScale : toEnergy c (b • amplitude c.hbar p) =
      b • toEnergy c (amplitude c.hbar p) := by
    funext k
    simpa only [toEnergy, weightedAmp, Pi.smul_apply] using
      (smul_comm (Real.sqrt (c.hbar * ‖k‖)) b (amplitude c.hbar p k))
  rw [hScale, Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hb.le]
  exact ((mul_le_of_le_one_left (norm_nonneg _) hb₁).trans hInc).trans
    ((hBound i p ⟨hp, hUnit⟩).trans (Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ i)))

/-- On a normalized finite incident plane, the exact shear centre in
physical energy coordinates has uniformly small norm on thin energy intervals. -/
theorem opening_shear_intervals (c : Constants) {m : ℕ} (z : Fin m → Label)
    {L b : ℕ → ℝ} {u : ℕ → Label} (hp : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) :
    ∀ᶠ n in atTop, ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ L n^(1/100 : ℝ) →
      hi - lo ≤ L n^(-1/3 : ℝ) →
      let y := toEnergy c (responseLargeKickCenterLabel (lateShear c) (hp n) (amplitude c.hbar (b n • u n)))
      normAmp (((legEnergy c) ⁻¹' Icc lo hi).indicator y) ≤ L n^(-1/100 : ℝ) := by
  obtain ⟨D, hD, hIncident⟩ := opening_shear_incident_sup c z
  obtain ⟨K, hK, hWeight⟩ := opening_unit_weights c z 1
  obtain ⟨C, hC, hDrift⟩ := opening_shear_drift_interval (lateShear c)
  filter_upwards [hL.eventually (opening_interval_volume c), hL.eventually (opening_interval_norm c),
    hL.eventually (eventually_ge_atTop (1 : ℝ)), hb.eventually_lt_const zero_lt_one,
    hL.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).eventually_ge_atTop (D+C*K^2))]
    with n hVol hNorm hOne hb₁ hLarge
  intro lo hi hlo hOrder hHi hWidth y
  let S := (legEnergy c) ⁻¹' Icc lo hi
  let f := amplitude c.hbar (b n • u n)
  let A := lateShear c
  let q := ((L n)⁻¹ : ℝ) • (dilationFrame (hp n)).symm
    ((A.form (shift (dilate (L n) (L n • f)))).drift (-1 / c.hbar))
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  have hEven (k : Space3) : k ∈ S ↔ -k ∈ S := by simp [S, legEnergy, norm_neg]
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hBound : ∃ R, ∀ k ∈ S, ‖k‖ ≤ R := by
    refine ⟨hi * c.mass / c.hbar, fun k hk => ?_⟩
    have h := (div_le_iff₀ hm).mp (show c.hbar * ‖k‖ / c.mass ≤ hi from hk.2)
    exact (le_div_iff₀ c.quantum).mpr (by simpa only [mul_comm ‖k‖] using h)
  obtain ⟨hFin, hSmall⟩ := hVol lo hi hlo hOrder hHi hWidth
  obtain ⟨hSpan, hUnit, hb₀⟩ := hu n
  have hf : Amplitude f := amplitude_valid c.quantum _
  have hfW : Amplitude (weightAmp (labelWeight 1) f) := weighted_amplitude_valid 1 c.quantum _
  have hfE : Amplitude (toEnergy c f) := by
    have he : xWeight 0 (toEnergy c f) = toEnergy c f := by
      funext k
      change ScalarModel.bracket k ^ (0 : ℕ) • toEnergy c f k = _
      rw [pow_zero, one_smul]
    exact he ▸ (QG.Scalar.Laboratory.newton_energy_label c 0 hf hfW).1
  have hIn : normAmp (S.indicator (toEnergy c f)) ≤ L n^(-1/7 : ℝ) * D :=
    hNorm lo hi hlo hOrder hHi hWidth hfE hD
      (ae_of_all _ fun k _ i => hIncident (u n) hSpan hUnit hb₀ hb₁.le k i)
  obtain ⟨hd, hdN⟩ := hDrift (hp n) hf hfW hS hFin hEven hBound
  change Amplitude (S.indicator (toEnergy c (configuration q))) at hd
  change normAmp (S.indicator (toEnergy c (configuration q))) ≤ _ at hdN
  have hy : S.indicator y =ᵐ[volume] S.indicator (toEnergy c f) + S.indicator (toEnergy c (configuration q)) := by
    filter_upwards [config_smul ((L n)⁻¹) ((dilationFrame (hp n)).symm
      ((A.form (shift (dilate (L n) (L n • f)))).drift (-1 / c.hbar)))] with k hk
    by_cases hm : k ∈ S
    · simp only [indicator_of_mem hm, y, toEnergy, weightedAmp, responseLargeKickCenterLabel, Pi.add_apply,
        smul_add, q, hk, Complex.ofReal_inv, f, A]
    · simp only [indicator_of_notMem hm, Pi.add_apply, add_zero]
  have hBoth : normAmp (S.indicator y) ≤
      normAmp (S.indicator (toEnergy c f)) + normAmp (S.indicator (toEnergy c (configuration q))) := by
    have hValid := amplitude_indicator hfE hS
    rw [normAmp_congr hy, ← ampLp_norm (amplitude_add hValid hd), ampLp_add hValid hd,
      ← ampLp_norm hValid, ← ampLp_norm hd]
    exact norm_add_le _ _
  have hRoot : Real.sqrt (volume.real S) ≤ L n^(-3/20 : ℝ) := by
    refine (Real.sqrt_le_sqrt hSmall).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hp n).le]
    norm_num
  have hKbound : normAmp (weightAmp (labelWeight 1) f) ≤ K :=
    (hWeight (u n) hSpan hUnit (b n) hb₀).trans (mul_le_of_le_one_right hK hb₁.le)
  calc
    _ ≤ L n^(-1/7 : ℝ) * D +
        C * Real.sqrt (volume.real S) * normAmp (weightAmp (labelWeight 1) f)^2 :=
      hBoth.trans (add_le_add hIn hdN)
    _ ≤ L n^(-1/7 : ℝ) * D + C * L n^(-3/20 : ℝ) * K^2 := by
      gcongr
      exact Real.sqrt_nonneg _
    _ ≤ (D+C*K^2) * L n^(-1/7 : ℝ) := by
      rw [add_mul]
      apply add_le_add
      · rw [mul_comm]
      · have hLe := Real.rpow_le_rpow_of_exponent_le hOne (by norm_num : (-3/20 : ℝ) ≤ -1/7)
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left hLe (show 0 ≤ C*K^2 by positivity)
    _ ≤ L n^(1/10 : ℝ) * L n^(-1/7 : ℝ) :=
      mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg (hp n).le _)
    _ ≤ L n^(-1/100 : ℝ) := by
      rw [← Real.rpow_add (hp n)]
      exact Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)

end QG.Scalar.Dynamics.Einstein
