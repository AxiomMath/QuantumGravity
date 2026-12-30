import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPermutedLeadingBound
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMeasuredTail
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationIndexedFiniteLeading
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationIndexedFiniteSymbol
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRetainedWickSum

/-! The finite coherent main term and measured tail of the literal installed middle form. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private translated_joint_pair from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredRemainder
open private dyadicRho_le_one from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationAnnuli
open private installed_measured_degree installed_measured_bands_disjoint installed_measured_patch_bound
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMeasuredTail
open private measuredRetained measured_wickTerm_map from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredIndices
open private retainedEnum from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRetainedWickSum
open private measured_combination_norm from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPermutedLeadingBound
open private measured_amplitude_sum from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiniteSymbol

local notation "inN[" ε "]" => Fintype.card (TrialPositiveSlots ε) + 1
local notation "outN[" ε "]" => Fintype.card (TrialNegativeSlots ε) + 1
local notation "slots[" ε "]" => responseCalibrationInstalledSlots ε
local notation "pairRadius[" B "]" => radius B.2.1
local notation "tripleRadii[" B "]" => (radius ∘ B.2.2)
local notation "slotRadii[" B "]" => responseCalibrationFiveScales pairRadius[B] tripleRadii[B]
local notation "Annuli[" B "]" => ResponseCalibrationFiveAnnuli pairRadius[B] tripleRadii[B]
local notation "slotAnnulus[" B "]" => responseCalibrationFiveAnnulus pairRadius[B] tripleRadii[B]

/-- The retained coherent price and measured remainder apply to the same
installed matrix element on the original, sharply cut endpoint sectors.
The finite rank and the correction coefficient are uniform in the centre,
divisor, spectator count and endpoint vectors. -/
theorem installedPositionMiddle_measured_permuted_le
    (c : Constants) {L₀ H₀ : ℝ} (hL₀ : 0 < L₀) (hH₀ : 0 ≤ H₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)
      (L : ℝ) (σ : Equiv.Perm (Fin 3)), 0 < L → L₀ ≤ tripleRadii[B] (σ 0) → 2 * tripleRadii[B] (σ 0) ≤ H₀ → L₀ ≤ tripleRadii[B] (σ 1) → 2 * tripleRadii[B] (σ 1) ≤ H₀ →
      tripleRadii[B] (σ 2) ≤ H₀ → ∀ (mark : Fin 5 → Option Bool) (δ : ℝ), 0 < δ →
      ∀ {I : ℝ → Type*}, (∀ a, HilbertBasis (I a) ℂ
        (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))) →
      let A (a : Annuli[B]) := responseCalibrationBand a.val
      let hA (a : Annuli[B]) : MeasurableSet (A a) := measurableSet_Ico.preimage measurable_norm
      let P (i : Fin inN[ε]) := slotAnnulus[B] (slots[ε] (.inr i))
      let Q (i : Fin outN[ε]) := slotAnnulus[B] (slots[ε] (.inl i))
      let C := K * min 1 pairRadius[B]⁻¹ * Real.sqrt (tripleRadii[B] (σ 2)) * ∏ i, responseCalibrationMarkCost c (slotRadii[B] i) (mark i)
      ∃ T : ∀ a, Finset (I a), ∀ (b : Space3) {r M : ℝ}, 0 < r → 1 ≤ M →
        ∀ {H : Hilbert} (S : Sectors H) (m : ℕ) (nx ny : Annuli[B] → ℕ) (x y : H.E),
        (∀ a, (nx a + 5 : ℕ) ≤ (M*r)^2) →
        countNumberSector S (m+inN[ε]) x = x → countNumberSector S (m+outN[ε]) y = y →
        (∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(nx a : ℝ)} x = x) →
        (∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(ny a : ℝ)} y = y) →
        let dim (a : Annuli[B]) := (T a.val).card
        let mult (a : Annuli[B]) := (Finset.univ.filter (fun i => slotAnnulus[B] i = a)).card
        let D := (∀ i, Fin (dim (Q i))) × (∀ i, Fin (dim (P i)))
        let correction := Fintype.card D * (C * ∏ i, Real.sqrt (slotRadii[B] i))
        ‖installedPositionMiddleForm c B L r ε S m mark b x y‖ ≤
          (C * Real.sqrt (∏ a, ((a.val / r^2) * (nx a + dim a + mult a : ℕ))^mult a) +
            correction * (6 * M^5 / r^2)) * (‖x‖ * ‖y‖) +
          δ * ((Real.sqrt (∏ i, (nx (P i) : ℝ) / r^2) * ‖x‖) *
            (Real.sqrt (∏ i, (ny (Q i) : ℝ) / r^2) * ‖y‖)) := by
  classical
  obtain ⟨K, hK, hValue⟩ := responseCalibration_orientedFiveValue_permuted_le c hL₀ hH₀
  obtain ⟨D₀, hD₀, hCubic⟩ := responseCalibration_cubicValue_bound_permuted c hL₀ hH₀
  refine ⟨K, hK, ?_⟩
  intro j B ε L σ hL h₀ h₀H h₁ h₁H h₂H mark δ hδ I basis A hA P Q C
  let out (i : Fin 5) := responseCalibrationRowSigns slots[ε] (.inr i)
  let ρ := (dyadicCut 0).rho
  have calibrationRho_measurable : Measurable ρ := ((dyadicCut 0).smooth 0).1.continuous.measurable
  have calibrationStep_measurable : Measurable step := (step_smooth 0).continuous.measurable
  have calibrationRho_bound (a : ℝ) : |ρ a| ≤ 1 :=
    (abs_of_nonneg ((dyadicCut 0).positive a)).trans_le (dyadicRho_le_one a)
  have calibrationStep_bound (a : ℝ) : |step a| ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg (a - 1))).trans_le (Real.smoothTransition.le_one _)
  have ht : 0 < pairRadius[B] := radius_pos _
  have hs (i : Fin 3) : 0 < tripleRadii[B] i := radius_pos _
  let D' := D₀ * Real.sqrt (tripleRadii[B] (σ 2))
  have hOut := responseCalibration_orientedFiveOutput_norm_le c j ρ step tripleRadii[B]
    (mul_nonneg hD₀ (Real.sqrt_nonneg (tripleRadii[B] (σ 2))))
    (fun f g h hf hg hh => (hCubic j ρ step calibrationRho_measurable calibrationStep_measurable
      calibrationRho_bound calibrationStep_bound tripleRadii[B] σ h₀ h₀H h₁ h₁H (hs (σ 2)) h₂H f g h hf hg hh).2) out
  obtain ⟨T, hT⟩ := installedPositionMiddle_measured_remainder B ε c L hL mark D' δ hδ hOut basis
  refine ⟨T, ?_⟩
  intro b r M hr hM H S m nx ny x y hScale hx hy hnx hny dim mult D correction
  obtain ⟨hSplit, _, hTail⟩ := hT b r hr S m nx ny x y hx hy hnx hny
  have hall : ∀ a b : Annuli[B], a ≠ b → Disjoint (A a) (A b) :=
    fun _ _ h => installed_measured_bands_disjoint B h
  let e (a : Annuli[B]) (i : I a.val) := responseCalibrationTranslate (-b) (frameRep (basis a.val i))
  let he (a : Annuli[B]) (i : I a.val) : Amplitude (e a i) :=
    responseCalibration_translate_valid (-b) (QG.Scalar.Laboratory.faceOneBodyBand_valid (basis a.val i))
  let τ (a : Annuli[B]) (i : Fin (dim a)) := (retainedEnum (fun a : Annuli[B] => T a.val) a i).val
  let f (a : Annuli[B]) (i : Fin (dim a)) := e a (τ a i)
  let hf (a : Annuli[B]) (i : Fin (dim a)) := he a (τ a i)
  let lift : (Σ a, Fin (dim a)) → Σ a : Annuli[B], I a.val := fun w => ⟨w.1, τ w.1 w.2⟩
  have hinj : Function.Injective lift := by
    rintro ⟨a, i⟩ ⟨a', i'⟩ h
    obtain rfl : a = a' := congrArg Sigma.fst h
    have hτ : τ a i = τ a i' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact congrArg (Sigma.mk a) ((retainedEnum _ a).injective (Subtype.ext hτ))
  have ho : ∀ u w : Σ a, Fin (dim a), pairAmp (f u.1 u.2) (f w.1 w.2) = if u = w then 1 else 0 := by
    intro u w
    have h := translated_joint_pair A hall (fun a i => basis a.val i) (fun a => (basis a.val).orthonormal)
      b (lift u) (lift w)
    simpa only [hinj.eq_iff] using h
  have hSupp (a : Annuli[B]) (i : Fin (dim a)) : ∀ᵐ p ∂volume, p ∉ A a → f a i p = 0 :=
    responseCalibration_translate_support (-b) (basis a.val (τ a i))
  have hOrtho (a : Annuli[B]) : Orthonormal ℂ (fun i => ampLp (f a i)) := by
    rw [orthonormal_iff_ite]
    intro i i'
    rw [ampLp_inner (hf a i) (hf a i')]
    simpa using ho ⟨a, i⟩ ⟨a, i'⟩
  let U (w : D) := responseCalibrationCoordinateAmplitudes slots[ε] (fun i => f (slotAnnulus[B] i)) w.1 w.2
  let V (r : ℝ) (F : Fin 5 → Amp) := responseCalibrationOrientedFiveValue c j ρ step
    (patch L) b r pairRadius[B] tripleRadii[B] out mark F
  let coef (w : D) := V r (U w) * (r : ℂ)^5
  have hMeasure := patch_measurable L
  have hPatch := installed_measured_patch_bound L
  have hIntegrable := patch_integrable hL
  have hV {d : ℝ} (hd : 0 < d) (F : Fin 5 → Amp) (hF : ∀ i, Amplitude (F i)) :
      ‖V d F‖ ≤ C * ∏ i, Real.sqrt (slotRadii[B] i) * normAmp (F i) / d :=
    hValue j calibrationRho_measurable calibrationStep_measurable calibrationRho_bound calibrationStep_bound
      hMeasure hPatch hIntegrable b hd ht tripleRadii[B] σ h₀ h₀H h₁ h₁H hs h₂H out mark F hF
  have hSymbol (z : ∀ a, Fin (dim a) → ℂ) :
      ‖∑ w, coef w * ((∏ i, z (P i) (w.2 i) / (r : ℂ)) * ∏ i, conj (z (Q i) (w.1 i)) / (r : ℂ))‖ ≤
        C * ∏ i, Real.sqrt ((slotAnnulus[B] i).val) * Real.sqrt (responseCalibrationRadiusSq (z (slotAnnulus[B] i))) / r := by
    have hSym := responseCalibration_indexed_finite_symbol c j calibrationRho_measurable calibrationStep_measurable
      calibrationRho_bound calibrationStep_bound hMeasure b hr.ne' ht tripleRadii[B] hs slots[ε] 0 0
      rfl rfl mark dim slotAnnulus[B]
      (fun i => f (slotAnnulus[B] i)) (fun i => hf (slotAnnulus[B] i)) z
    change V r _ = ∑ w, coef w * _ at hSym
    rw [← hSym]
    have hAmp (i : Fin 5) : Amplitude (∑ a, z (slotAnnulus[B] i) a • f (slotAnnulus[B] i) a) := by
      apply measured_amplitude_sum
      exact fun a _ => amplitude_smul _ (hf (slotAnnulus[B] i) a)
    have hN (i : Fin 5) : normAmp (∑ a, z (slotAnnulus[B] i) a • f (slotAnnulus[B] i) a) =
        Real.sqrt (responseCalibrationRadiusSq (z (slotAnnulus[B] i))) :=
      measured_combination_norm _ (hf (slotAnnulus[B] i)) (hOrtho (slotAnnulus[B] i)) (z (slotAnnulus[B] i))
    have h := hV hr _ hAmp
    change _ ≤ C * ∏ i, Real.sqrt ((slotAnnulus[B] i).val) *
      normAmp (∑ a, z (slotAnnulus[B] i) a • f (slotAnnulus[B] i) a) / r at h
    simpa only [hN] using h
  have hv (a : Annuli[B]) : 0 < a.val := by
    obtain ⟨i, _, h⟩ := Finset.mem_image.mp a.property
    rw [← h]
    fin_cases i <;> exact radius_pos _
  have hC : 0 ≤ C := by
    unfold C
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hK (le_min zero_le_one (inv_nonneg.mpr ht.le))) (Real.sqrt_nonneg _))
      (Finset.prod_nonneg fun i _ => responseCalibrationMarkCost_nonneg c (hv (slotAnnulus[B] i)).le (mark i))
  have hMain := @responseCalibration_indexed_finite_wick_le Annuli[B] inferInstance inferInstance
    dim H S f hf ho A hA hSupp hall inN[ε] outN[ε] (installed_measured_degree ε) P Q m r M C hr hM hC
    coef Subtype.val (fun a => (hv a).le) slotAnnulus[B] nx ny hScale x y hx hy hnx hny hSymbol
  have hUnit (w : D) (i : Fin 5) : Amplitude (U w i) ∧ normAmp (U w i) = 1 := by
    have h (a : Annuli[B]) (k : Fin (dim a)) : normAmp (f a k) = 1 :=
      (ampLp_norm (hf a k)).symm.trans ((hOrtho a).1 k)
    obtain ⟨u, rfl⟩ := slots[ε].surjective i
    cases u with
    | inl i => simpa [U, responseCalibrationCoordinateAmplitudes] using ⟨hf (Q i) (w.1 i), h (Q i) (w.1 i)⟩
    | inr i => simpa [U, responseCalibrationCoordinateAmplitudes] using ⟨hf (P i) (w.2 i), h (P i) (w.2 i)⟩
  have hCoeff (w : D) : ‖coef w‖ ≤ C * ∏ i, Real.sqrt (slotRadii[B] i) := by
    have hCancel : coef w = V 1 (U w) :=
      responseCalibration_orientedFive_divisor_cancel c j ρ step (patch L) b hr.ne' pairRadius[B] tripleRadii[B] out mark (U w)
    rw [hCancel]
    have hN (i : Fin 5) : normAmp (U w i) = 1 := (hUnit w i).2
    simpa only [hN, mul_one, div_one] using hV zero_lt_one (U w) (fun i => (hUnit w i).1)
  have hCorrection : (∑ w : D, ‖coef w‖) ≤ correction := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset D)) => hCoeff w))
  let R := measuredRetained P Q (fun a : Annuli[B] => T a.val)
  let Ffull (w : (∀ i, I (Q i).val) × (∀ i, I (P i).val)) :=
    V r (responseCalibrationCoordinateAmplitudes slots[ε] (fun i => e (slotAnnulus[B] i)) w.1 w.2) * (r : ℂ)^5
  let F := responseCalibrationIndexedWickTerm S e he P Q m r Ffull x y
  have hFinite : (∑ w ∈ R, F w) = ∑ w, responseCalibrationIndexedWickTerm S f hf P Q m r coef x y w :=
    responseCalibration_retained_wick_sum S e he (fun a => T a.val) P Q m r Ffull x y
  let F0 := responseCalibrationIndexedWickTerm S (fun i => e (slotAnnulus[B] i))
    (fun i => he (slotAnnulus[B] i)) (fun (i : Fin inN[ε]) => slots[ε] (.inr i))
    (fun (i : Fin outN[ε]) => slots[ε] (.inl i)) m r Ffull x y
  have hMap : F0 = F := funext fun w =>
    measured_wickTerm_map S e he slotAnnulus[B] (fun (i : Fin inN[ε]) => slots[ε] (.inr i))
      (fun (i : Fin outN[ε]) => slots[ε] (.inl i)) m r Ffull x y w
  change installedPositionMiddleForm c B L r ε S m mark b x y =
    (∑ w ∈ R, F0 w) + ∑' w, (F0 w - Set.indicator (↑R) F0 w) at hSplit
  change ‖∑' w, (F0 w - Set.indicator (↑R) F0 w)‖ ≤ _ at hTail
  rw [hMap] at hSplit hTail
  rw [hSplit, hFinite]
  refine (norm_add_le _ _).trans (add_le_add ?_ hTail)
  have hFactor : 0 ≤ 6 * M^5 / r^2 := by positivity
  exact hMain.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right hCorrection hFactor) _) (by positivity))

end QG.Scalar.Scattering.ParticleCalibration
