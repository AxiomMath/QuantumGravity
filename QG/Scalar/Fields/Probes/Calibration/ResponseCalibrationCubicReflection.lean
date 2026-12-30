import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairJetMate
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear

/-! Conjugate reflection of the actual masked calibration cubic. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate Matrix.Norms.Elementwise

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private jetMate conjugateMatrix from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairJetMate
open private legJet phaseDirection from QG.Boson.Symbol.PlaneJet
open private cubicKernel_eq_symbol shellSymbol tensorSymbol tensorConstant polarizedJet
  matterSymbol_apply matterCoefficient symbolPrefactor radiusProduct from QG.Boson.Symbol
open private trialRawEinsteinCubic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private ae_plane_injective from QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShear
open private shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel

private theorem normalizedLeg_mate (r : ℝ) (f : Amp) (k : Space3) :
    normalizedLeg r (-k) (realMate f (-k)) = jetMate (normalizedLeg r k (f k)) := by
  simp only [normalizedLeg_apply]
  ext <;> simp [legJet, jetMate, conjugateMatrix, tensorEntries, phaseDirection, realMate,
    PiLp.neg_apply, Complex.ofReal_neg, Complex.conj_I]

private theorem kernel_mate (c : Constants) (f : Amp) (k : Shell 3)
    (hk : ∀ i, k i ≠ 0) :
    cubicKernel c (realMate f) (-k) = conj (cubicKernel c f k) := by
  rw [cubicKernel_eq_symbol c (-k) _ (fun i => neg_ne_zero.mpr (hk i)), cubicKernel_eq_symbol c _ _ hk]
  have hR : momentumRadius (-k) = momentumRadius k := by simp [momentumRadius]
  have hP : radiusProduct (-k) = radiusProduct k := by simp [radiusProduct]
  have hT : conj tensorConstant = tensorConstant := by
    have h : conj (36 : ℂ) = 36 := map_ofNat (starRingEnd ℂ) 36
    norm_num [tensorConstant, pow_succ, Complex.I_sq, h]
  have hMat (i l : Axis) : matterCoefficient (-k) i l = matterCoefficient k i l := by
    simp [matterCoefficient, hR, Pi.neg_apply, PiLp.neg_apply, neg_div]
  have hJet :
      polarizedJet (fun i => normalizedLeg (momentumRadius k) (-k i) (realMate f (-k i))) =
        conj (polarizedJet (fun i => normalizedLeg (momentumRadius k) (k i) (f (k i)))) := by
    simp_rw [normalizedLeg_mate]
    exact rareReturn_reachedPair_tensorSplitJet_mate _
  have hTensor : tensorSymbol (-k) (fun i => realMate f ((-k) i)) =
      conj (tensorSymbol k (fun i => f (k i))) := by
    change tensorConstant * polarizedJet (fun i => normalizedLeg (momentumRadius (-k))
      (-k i) (realMate f (-k i))) = conj (tensorConstant *
        polarizedJet (fun i => normalizedLeg (momentumRadius k) (k i) (f (k i))))
    rw [hR, hJet, map_mul, hT]
  simp only [shellSymbol, smul_apply, _root_.add_apply, smul_eq_mul, hR, hP, hTensor,
    matterSymbol_apply, hMat, map_add, map_mul, map_sum, map_div₀, Complex.conj_ofReal, map_ofNat, map_one]
  simp only [symbolPrefactor, Complex.conj_ofReal, map_mul, Pi.neg_apply, realMate,
    neg_neg, matterCoefficient]

private theorem rawCoefficient_mate (c : Constants) (k : Shell 3) (hk : ∀ i, k i ≠ 0)
    (hi : Function.Injective k) (a : Spins 3) :
    trialRawEinsteinCubic c (-k) a = conj (trialRawEinsteinCubic c k a) := by
  let f : Amp := fun q b => ∑ i : Fin 3, if q = k i ∧ b = a i then 1 else 0
  have hf (i : Fin 3) (b : Component) : f (k i) b = if b = a i then 1 else 0 := by
    simp only [f, hi.eq_iff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hplain (b : Spins 3) : (∏ i, f (k i) (b i)) = if b = a then 1 else 0 := by
    by_cases h : b = a
    · simp [h, hf]
    · rw [ite_eq_right h]
      obtain ⟨i, hi'⟩ : ∃ i, b i ≠ a i := by simpa [funext_iff] using h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hf, hi'])
  have he := kernel_mate c f k hk
  rw [trialRawEinsteinCubic_diagonal c (-k) (fun i => neg_ne_zero.mpr (hk i)),
    trialRawEinsteinCubic_diagonal c k hk] at he
  simp only [Pi.neg_apply, realMate, neg_neg, ← map_prod, hplain, apply_ite (starRingEnd ℂ),
    map_zero, map_one, mul_ite, mul_one, mul_zero] at he
  simpa using he

private theorem cubicCoefficient_mate (c : Constants) (k : Shell 3) (hk : ∀ i, k i ≠ 0)
    (hi : Function.Injective k) (a : Spins 3) :
    trialEinsteinCubicCoefficient c (-k) a = conj (trialEinsteinCubicCoefficient c k a) := by
  simp only [trialEinsteinCubicCoefficient, WhiteSymbol.average, map_mul, map_sum, map_div₀,
    map_ofNat, map_one]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact rawCoefficient_mate c (k ∘ σ) (fun i => hk (σ i)) (hi.comp σ.injective) (a ∘ σ)

private theorem annularCoefficient_mate (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) (k : Shell 3) (hi : Function.Injective k) (a : Spins 3) :
    responseCalibrationAnnularCubic c j ρ μ s (-k) a =
      conj (responseCalibrationAnnularCubic c j ρ μ s k a) := by
  have hA : -k ∈ responseCalibrationAnnulusAssignment s ↔ k ∈ responseCalibrationAnnulusAssignment s := by
    simp [responseCalibrationAnnulusAssignment]
  have hS : -k ∈ shearShell ↔ k ∈ shearShell := by
    simp only [shearShell, mem_ofPred_eq, Pi.neg_apply, ← neg_add, neg_eq_zero, neg_ne_zero]
  by_cases hkA : k ∈ responseCalibrationAnnulusAssignment s
  · simp only [responseCalibrationAnnularCubic, indicator_of_mem hkA, indicator_of_mem (hA.mpr hkA),
      responseCalibrationPlaneCubic, Pi.neg_apply, norm_neg, map_mul, Complex.conj_ofReal]
    congr 1
    by_cases hk : k ∈ shearShell
    · rw [trialEinsteinPlaneCubic, trialEinsteinPlaneCubic, indicator_of_mem hk,
        indicator_of_mem (hS.mpr hk), cubicCoefficient_mate c k hk.2 hi a]
    · rw [trialEinsteinPlaneCubic, trialEinsteinPlaneCubic, indicator_of_notMem hk,
        indicator_of_notMem (mt hS.mp hk), map_zero]
  · rw [responseCalibrationAnnularCubic, responseCalibrationAnnularCubic, indicator_of_notMem hkA,
      indicator_of_notMem (mt hA.mp hkA), map_zero]

private theorem planeTriple_neg (p : Space3 × Space3) : planeTriple (-p) = -planeTriple p := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -(-p.1) - -p.2 = -(-p.1-p.2)
    abel

private theorem spinTriple_mate (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) (f g h : Amp) (a : Spins 3) (p : Space3 × Space3)
    (hp : Function.Injective (planeTriple p)) :
    spinTriple (a 0) (a 1) (a 2) (fun k => responseCalibrationAnnularCubic c j ρ μ s k a)
        (realMate f) (realMate g) (realMate h) p =
      conj (spinTriple (a 0) (a 1) (a 2) (fun k => responseCalibrationAnnularCubic c j ρ μ s k a)
        f g h (-p)) := by
  simp only [spinTriple, planeTriple_neg, annularCoefficient_mate c j ρ μ s _ hp,
    map_mul, Complex.conj_conj, realMate, Prod.fst_neg, Prod.snd_neg]
  congr 3
  abel

private theorem integral_spinTriple_mate (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) (f g h : Amp) (a : Spins 3) :
    (∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => responseCalibrationAnnularCubic c j ρ μ s k a)
        (realMate f) (realMate g) (realMate h) p) =
      conj (∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => responseCalibrationAnnularCubic c j ρ μ s k a)
        f g h p) := by
  let R := MeasurableEquiv.neg (Space3 × Space3)
  have hR : MeasurePreserving R volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure Space3)).prod
      (Measure.measurePreserving_neg (volume : Measure Space3))
  let F := spinTriple (a 0) (a 1) (a 2) (fun k => responseCalibrationAnnularCubic c j ρ μ s k a) f g h
  change _ = conj (∫ p, F p)
  rw [← integral_conj, ← hR.integral_comp' (fun p => conj (F p))]
  exact integral_congr_ae (ae_plane_injective.mono (spinTriple_mate c j ρ μ s f g h a))

/-- Reflecting the spectral momenta and conjugating each amplitude conjugates
the ordered masked cubic on the original Lebesgue conserving plane. -/
theorem responseCalibration_cubicValue_mate (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) (f g h : Amp) :
    responseCalibrationCubicValue c j ρ μ s (realMate f) (realMate g) (realMate h) =
      conj (responseCalibrationCubicValue c j ρ μ s f g h) := by
  unfold responseCalibrationCubicValue
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => integral_spinTriple_mate c j ρ μ s f g h a

end QG.Scalar.Fields
