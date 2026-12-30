import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
import QG.Boson.Invariance
import Mathlib.MeasureTheory.Measure.Prod

/-! Scalar sign and conjugate reflection on the selected inverse shear. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.WhiteSymbol Canonical.BH.RegularFlow
open private trialRawEinsteinCubic trialEinsteinStrongSymbol
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel

private theorem ae_plane_injective :
    ∀ᵐ p : Space3 × Space3 ∂volume, Function.Injective (planeTriple p) := by
  have hne : ∀ᵐ p : Space3 × Space3 ∂volume, p.1 ≠ p.2 := by
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet).2
    exact .of_forall fun x => (Measure.ae_ne volume x).mono fun _ h => Ne.symm h
  have h (i j : Fin 3) : ∀ᵐ p : Space3 × Space3 ∂volume,
      i ≠ j → planeTriple p i ≠ planeTriple p j := by
    by_cases hij : i = j
    · simp [hij]
    · exact ((plane_pair i j hij).quasiMeasurePreserving.ae hne).mono fun _ hn _ => hn
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with p hp
  intro i j he
  by_contra hn
  exact hp i j hn he

private def spinSign (a : Component) : ℂ := if a = sc then -1 else 1

private theorem signAmp_eq (f : Amp) (k : Space3) (a : Component) :
    signAmp f k a = spinSign a * f k a := by
  by_cases h : a = sc <;> simp [spinSign, signAmp, h]

private theorem raw_sign (c : Constants) (k : Shell 3) (hk : ∀ i, k i ≠ 0)
    (hi : Function.Injective k) (a : Spins 3) :
    trialRawEinsteinCubic c k a * (∏ i, spinSign (a i)) = trialRawEinsteinCubic c k a := by
  classical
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
      have hn : ∃ i, b i ≠ a i := by simpa [funext_iff] using h
      obtain ⟨i, hi'⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hf, hi'])
  have he := sign_kernel c f k
  rw [trialRawEinsteinCubic_diagonal c k hk, trialRawEinsteinCubic_diagonal c k hk] at he
  simp only [signAmp_eq, Finset.prod_mul_distrib, hplain, mul_ite, mul_one, mul_zero] at he
  simpa using he

private theorem strong_sign (c : Constants) (p : Space3 × Space3)
    (hi : Function.Injective (planeTriple p)) (a : Spins 3) :
    trialEinsteinStrongSymbol c (planeTriple p) a * (∏ i, spinSign (a i)) =
      trialEinsteinStrongSymbol c (planeTriple p) a := by
  let k := planeTriple p
  change trialEinsteinStrongSymbol c k a * _ = trialEinsteinStrongSymbol c k a
  by_cases hk : k ∈ shearShell
  · simp only [trialEinsteinStrongSymbol, trialStrongShearSymbol, Set.indicator_of_mem hk,
      trialEinsteinCubicCoefficient, WhiteSymbol.average, mul_assoc]
    congr 2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.prod_comp σ (fun i => spinSign (a i))]
    exact raw_sign c (k ∘ σ) (fun i => hk.2 (σ i)) (hi.comp σ.injective) (a ∘ σ)
  · simp [trialEinsteinStrongSymbol, trialStrongShearSymbol, Set.indicator_of_notMem hk]

private theorem strongRiesz_sign (c : Constants) (u v : realFrameSpace) :
    trialEinsteinStrongRiesz c (signFrame u) (signFrame v) =
      signFrame (trialEinsteinStrongRiesz c u v) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨w, rfl⟩ := signFrame.surjective w
  have hInner : ⟪signFrame (trialEinsteinStrongRiesz c u v), signFrame w⟫_ℝ =
      ⟪trialEinsteinStrongRiesz c u v, w⟫_ℝ := by
    rw [realFrame_inner_rep, realFrame_inner_rep,
      realFrame_pair_congr (signFrame_rep _) (signFrame_rep _), sign_pair]
  refine (trialEinsteinStrongRiesz_inner c (signFrame u) (signFrame v) (signFrame w)).trans
    (Eq.trans ?_ ((trialEinsteinStrongRiesz_inner c u v w).symm.trans hInner.symm))
  apply congrArg (fun z : ℂ => (3 / (2 * Real.sqrt 2)) * z.re)
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  refine (spinTriple_congr _ _ _ _
    ((signFrame_rep u).mono (fun k h => congrFun h (a 0)))
    ((signFrame_rep v).mono (fun k h => congrFun h (a 1)))
    ((signFrame_rep w).mono (fun k h => congrFun h (a 2)))).trans ?_
  filter_upwards [ae_plane_injective] with p hp
  have h := strong_sign c p hp a
  rw [Fin.prod_univ_three] at h
  simp only [spinTriple, signAmp_eq]
  linear_combination (frameRep u p.1 (a 0) * frameRep v p.2 (a 1) *
    frameRep w (-p.1-p.2) (a 2)) * h

private theorem sign_weight (w : Space3 → ℝ) (y : Amp) :
    weightedAmp (signAmp y) w = signAmp (weightedAmp y w) := by
  funext k a
  simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, signAmp_eq]
  ring

private theorem mate_weight (w : Space3 → ℝ) (hw : ∀ k, w (-k) = w k) (y : Amp) :
    weightedAmp (realMate y) w = realMate (weightedAmp y w) := by
  funext k a
  simp [weightedAmp, realMate, Pi.smul_apply, Complex.real_smul, hw]

/-- Scalar sign covariance for the actual inverse on the screened order-two
energy domain, with equality for Lebesgue-a.e. momentum. -/
theorem trialEinsteinInverse_sign (c : Constants) {y : Amp} (hy : X 2 y) :
    trialEinsteinInverse c (signAmp y) =ᵐ[volume] signAmp (trialEinsteinInverse c y) := by
  have hweight : xWeight 2 (signAmp y) = signAmp (xWeight 2 y) := sign_weight _ y
  have hy' : X 2 (signAmp y) := by
    change Amplitude (xWeight 2 (signAmp y))
    rw [hweight]
    exact sign_valid hy
  simp only [trialEinsteinInverse, trialStrongWhiteInput_coordinates hy,
    trialStrongWhiteInput_coordinates hy', hweight, shift_sign hy, strongRiesz_sign]
  let w := trialEinsteinStrongRiesz c (shift (xWeight 2 y)) (shift (xWeight 2 y))
  filter_upwards [config_sign w] with k hk
  funext a
  simp only [trialEnergyConfiguration, Pi.sub_apply, weightedAmp, Pi.smul_apply,
    Complex.real_smul, signAmp_eq] at *
  rw [congrFun hk a]
  simp only [signAmp_eq]
  ring

/-- Conjugate reflection covariance for the actual inverse on the screened
order-two energy domain, with equality for Lebesgue-a.e. momentum. -/
theorem trialEinsteinInverse_mate (c : Constants) {y : Amp} (hy : X 2 y) :
    trialEinsteinInverse c (realMate y) =ᵐ[volume] realMate (trialEinsteinInverse c y) := by
  have hweight : xWeight 2 (realMate y) = realMate (xWeight 2 y) :=
    mate_weight _ (fun k => by simp [bracket]) y
  have hy' : X 2 (realMate y) := by
    change Amplitude (xWeight 2 (realMate y))
    rw [hweight]
    exact mate_valid hy
  simp only [trialEinsteinInverse, trialStrongWhiteInput_coordinates hy,
    trialStrongWhiteInput_coordinates hy', hweight, shift_mate hy, map_neg, neg_apply,
    neg_neg, strongRiesz_sign]
  let w := trialEinsteinStrongRiesz c (shift (xWeight 2 y)) (shift (xWeight 2 y))
  filter_upwards [config_mate w] with k hk
  funext a
  simp only [trialEnergyConfiguration, Pi.sub_apply, weightedAmp, Pi.smul_apply,
    Complex.real_smul, realMate, map_sub, map_mul, Complex.conj_ofReal, bracket, norm_neg]
  rw [show configuration (signFrame w) k a = conj (configuration w (-k) a) from congrFun hk a]

end QG.Scalar.Scattering
