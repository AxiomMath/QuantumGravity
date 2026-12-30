import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjoint
import QG.Scalar.Geometry.Dirichlet.FluxLaw
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Boson.WhiteSymbol

/-! Spatial momentum is preserved by the uncut Einstein inverse shear. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.WhiteSymbol Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private configuration_pair_right pairWeight_amplitude_X trialRotate_X
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjoint
open private trialEnergyConfiguration_weight from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearCoordinates
open private trialEinsteinStrongSymbol trialRawEinsteinCubic trialEinsteinCubicBound
  trialEinsteinCubicBound_pos trialEinsteinCubicCoefficient_measurable trialEinsteinCubicCoefficient_bound
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private strongWeight strongWeight_pos shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialShearSpin_integrable_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearForm
open private rotated_spinTriple permutePlane from QG.Boson.WhiteSymbol.Symmetry
open private flux_eq_pair pair_fluxAmp_swap from QG.Scalar.Geometry.Dirichlet.FluxLaw

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def probeMultiplier (j : Axis) (k : Space3) : ℂ :=
  (trialShearPairWeight k : ℂ) * Complex.I * (fluxWeight j k : ℂ)

private theorem probeMultiplier_mate (j : Axis) (k : Space3) :
    conj (probeMultiplier j (-k)) = probeMultiplier j k := by
  have h : trialShearPairWeight (-k) = trialShearPairWeight k := by
    simp [trialShearPairWeight, strongWeight, norm_neg]
  have hW : fluxWeight j (-k) = -fluxWeight j k := by
    simp [fluxWeight, norm_neg, neg_div]
  rw [probeMultiplier, h, hW]
  push_cast
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, probeMultiplier]
  ring

private def fluxProbe (j : Axis) (y : Amp) : Amp :=
  weightedAmp (Complex.I • fluxAmp j y) trialShearPairWeight

private theorem fluxProbe_X (j : Axis) {y : Amp} (hy : X 2 y) : X 2 (fluxProbe j y) :=
  pairWeight_amplitude_X (trialRotate_X (fluxAmp_bound j hy).1)

private theorem whiteInput_fluxProbe (j : Axis) {y : Amp} (hy : X 2 y) :
    frameRep (trialStrongWhiteInput (coordinates 2 (fluxProbe j y))) =ᵐ[volume]
      fun k => probeMultiplier j k • frameRep (trialStrongWhiteInput (coordinates 2 y)) k := by
  rw [trialStrongWhiteInput_coordinates (fluxProbe_X j hy), trialStrongWhiteInput_coordinates hy]
  filter_upwards [shift_rep (fluxProbe_X j hy), shift_rep hy] with k hp hyk
  rw [hp, hyk]
  funext a
  have h (p : Space3) : xWeight 2 (fluxProbe j y) p a =
      probeMultiplier j p * xWeight 2 y p a := by
    simp only [xWeight, weightedAmp, fluxProbe, fluxAmp, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul, probeMultiplier]
    ring
  have h' (p : Space3) : rotateScalar (xWeight 2 (fluxProbe j y)) p a =
      probeMultiplier j p * rotateScalar (xWeight 2 y) p a := by
    by_cases ha : a = sc
    · subst a
      simp only [rotateScalar, signAmp, undoScalar, ite_true, h]
      ring
    · simp only [rotateScalar, signAmp, undoScalar, ha, ite_false, h]
  simp only [shiftAmp, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, realMate, h', map_mul,
    probeMultiplier_mate]
  ring

private def momentumKernel (c : Constants) (j : Axis) (k : Shell 3) (a : Spins 3) : ℂ :=
  trialEinsteinStrongSymbol c k a * probeMultiplier j (k 2)

private theorem momentumKernel_balance (c : Constants) (j : Axis) (k : Shell 3) (a : Spins 3) :
    momentumKernel c j k a + rotate (momentumKernel c j) (Equiv.swap 0 2) k a +
      rotate (momentumKernel c j) (Equiv.swap 1 2) k a = 0 := by
  have hSymbol (σ : Equiv.Perm (Fin 3)) :
      trialEinsteinCubicCoefficient c (k ∘ σ) (a ∘ σ) = trialEinsteinCubicCoefficient c k a :=
    WhiteSymbol.average_invariant (trialRawEinsteinCubic c) k a σ
  have hShell (σ : Equiv.Perm (Fin 3)) : k ∘ σ ∈ shearShell ↔ k ∈ shearShell := by
    change ((k ∘ σ) 0 + (k ∘ σ) 1 + (k ∘ σ) 2 = 0 ∧ ∀ i, (k ∘ σ) i ≠ 0) ↔
      (k 0 + k 1 + k 2 = 0 ∧ ∀ i, k i ≠ 0)
    rw [← Fin.sum_univ_three, ← Fin.sum_univ_three]
    simp only [Function.comp_apply, Equiv.sum_comp]
    exact and_congr_right' ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  by_cases hk : k ∈ shearShell
  · have hn (i : Fin 3) : ‖k i‖ ≠ 0 := norm_ne_zero_iff.mpr (hk.2 i)
    let W (i : Fin 3) : ℝ := strongWeight (k i)
    let C : ℂ := (Complex.I * trialEinsteinCubicCoefficient c k a) /
      ((W 0 : ℂ) * (W 1 : ℂ) * (W 2 : ℂ))
    have he (σ : Equiv.Perm (Fin 3)) : momentumKernel c j (k ∘ σ) (a ∘ σ) =
        C * (k (σ 2) j : ℂ) := by
      have hW : ∏ i, (W (σ i) : ℂ) = ∏ i, (W i : ℂ) := Equiv.prod_comp σ (fun i => (W i : ℂ))
      rw [Fin.prod_univ_three, Fin.prod_univ_three] at hW
      rw [momentumKernel, trialEinsteinStrongSymbol, trialStrongShearSymbol,
        indicator_of_mem ((hShell σ).mpr hk), hSymbol]
      dsimp only [Function.comp_apply]
      rw [probeMultiplier, trialShearPairWeight, fluxWeight]
      change (↑(‖k (σ 2)‖ * W (σ 2) / (W (σ 0) * W (σ 1))) *
        trialEinsteinCubicCoefficient c k a) *
        (↑((W (σ 2) ^ 2)⁻¹) * Complex.I * ↑(k (σ 2) j / ‖k (σ 2)‖)) = _
      dsimp only [C]
      rw [← hW]
      push_cast
      field_simp [hn, W, (strongWeight_pos _).ne']
    have hs := congrArg (fun v : Space3 => v j) hk.1
    change (k 0 j + k 1 j + k 2 j : ℝ) = 0 at hs
    have hs' : (k 0 j : ℂ) + (k 1 j : ℂ) + (k 2 j : ℂ) = 0 := by
      simpa only [Complex.ofReal_add, Complex.ofReal_zero] using congrArg Complex.ofReal hs
    rw [show momentumKernel c j k a = C * (k 2 j : ℂ) from he (Equiv.refl _),
      rotate, rotate, he, he, show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 by decide,
      show (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 1 by decide]
    linear_combination C * hs'
  · simp only [rotate, momentumKernel, trialEinsteinStrongSymbol, trialStrongShearSymbol,
      indicator_of_notMem hk, indicator_of_notMem (fun h => hk ((hShell _).mp h)), zero_mul, add_zero]

private theorem momentum_inner_zero (c : Constants) (j : Axis) {y : Amp} (hy : X 2 y) :
    let u := trialStrongWhiteInput (coordinates 2 y)
    ⟪trialEinsteinStrongRiesz c u u, trialStrongWhiteInput (coordinates 2 (fluxProbe j y))⟫_ℝ = 0 := by
  intro u
  let v := trialStrongWhiteInput (coordinates 2 (fluxProbe j y))
  let K := momentumKernel c j
  let F := frameRep u
  let G (L : Shell 3 → Spins 3 → ℂ) (a : Spins 3) :=
    spinTriple (a 0) (a 1) (a 2) (fun k => L k a) F F F
  have hCompare (a : Spins 3) :
      spinTriple (a 0) (a 1) (a 2) (fun k => trialEinsteinStrongSymbol c k a) F F (frameRep v)
        =ᵐ[volume] G K a := by
    refine (spinTriple_congr_ae (a 0) (a 1) (a 2) _ EventuallyEq.rfl EventuallyEq.rfl
      (whiteInput_fluxProbe j hy)).trans ?_
    filter_upwards with p
    simp only [G, K, momentumKernel, spinTriple, Pi.smul_apply, smul_eq_mul]
    change trialEinsteinStrongSymbol c (planeTriple p) a * F p.1 (a 0) * F p.2 (a 1) *
      (probeMultiplier j (planeTriple p 2) * F (-p.1 - p.2) (a 2)) = _
    ring
  have hI (a : Spins 3) : Integrable (G K a) := by
    have hC : 0 ≤ trialEinsteinCubicBound c := (trialEinsteinCubicBound_pos c).le
    have hBound := trialStrongShearSymbol_bound hC (trialEinsteinCubicCoefficient_bound c)
    have hM := trialStrongShearSymbol_measurable (trialEinsteinCubicCoefficient_measurable c)
    refine ((trialShearSpin_integrable_bound (hM a)
      (trialShearLegWeight_memLp.const_mul (16 * trialEinsteinCubicBound c))
      (fun k => mul_nonneg (by positivity) (trialShearLegWeight_nonneg k))
      ?_ (a 0) (a 1) (a 2) (frameRep_real u).1 (frameRep_real u).1 (frameRep_real v).1).1).congr (hCompare a)
    intro k
    simpa only [mul_ite] using hBound k a
  have hRotI (σ : Equiv.Perm (Fin 3)) (a : Spins 3) : Integrable (G (rotate K σ) a) := by
    apply ((plane_permute σ).integrable_comp_of_integrable (hI (a ∘ σ))).congr
    exact Eventually.of_forall fun p => (rotated_spinTriple K (fun _ => F) a σ p).symm
  have hRot (σ : Equiv.Perm (Fin 3)) : (∑ a, ∫ p, G (rotate K σ) a p) = ∑ a, ∫ p, G K a p :=
    integral_spinSum_rotate K (fun _ => F) hI σ
  let L := rotate K (Equiv.swap 0 2)
  let M := rotate K (Equiv.swap 1 2)
  have hsum : (∑ a, ∫ p, G K a p) + (∑ a, ∫ p, G L a p) + (∑ a, ∫ p, G M a p) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro a _
    have hL : Integrable (G L a) := hRotI (Equiv.swap 0 2) a
    have hM : Integrable (G M a) := hRotI (Equiv.swap 1 2) a
    have hAdd : (∫ p, G K a p) + (∫ p, G L a p) + (∫ p, G M a p) =
        ∫ p, (G K a + G L a + G M a) p := by
      exact (congrArg (fun z : ℂ => z + ∫ p, G M a p) (integral_add (hI a) hL).symm).trans
        (integral_add ((hI a).add hL) hM).symm
    rw [hAdd]
    refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans (integral_zero _ _)
    simp only [Pi.add_apply, G, spinTriple]
    linear_combination (F p.1 (a 0) * F p.2 (a 1) * F (-p.1 - p.2) (a 2)) *
      momentumKernel_balance c j (planeTriple p) a
  rw [hRot (Equiv.swap 0 2), hRot (Equiv.swap 1 2)] at hsum
  have hZero : (∑ a, ∫ p, G K a p) = 0 := by linear_combination hsum / 3
  have hEq : (∑ a : Spins 3, ∫ p,
      spinTriple (a 0) (a 1) (a 2) (fun k => trialEinsteinStrongSymbol c k a) F F (frameRep v) p) =
      ∑ a, ∫ p, G K a p := Finset.sum_congr rfl fun a _ => integral_congr_ae (hCompare a)
  rw [trialEinsteinStrongRiesz_inner]
  change (3 / (2 * Real.sqrt 2)) * (∑ a : Spins 3, ∫ p,
    spinTriple (a 0) (a 1) (a 2) (fun k => trialEinsteinStrongSymbol c k a) F F (frameRep v) p).re = 0
  rw [hEq, hZero, Complex.zero_re, mul_zero]

private theorem fluxProbe_configuration_zero (j : Axis) (w : realFrameSpace) :
    trialStrongWhiteInput (coordinates 2 (fluxProbe j (trialEnergyConfiguration w))) = 0 := by
  have hp := whiteInput_fluxProbe j (trialEnergyConfiguration_X w)
  rw [trialStrongWhiteInput_coordinates (trialEnergyConfiguration_X w),
    trialEnergyConfiguration_weight, shift_config] at hp
  apply Subtype.ext
  apply frameRep_ext
  simp only [Submodule.coe_zero] at hp ⊢
  exact hp.trans (realFrame_rep_zero.mono fun k hk => by simp [hk])

private theorem pair_configuration_flux (j : Axis) (w : realFrameSpace) {y : Amp} (hy : X 2 y) :
    2 * (pairAmp (trialEnergyConfiguration w) (fluxAmp j y)).re =
      ⟪w, trialStrongWhiteInput (coordinates 2 (fluxProbe j y))⟫_ℝ :=
  configuration_pair_right w (fluxAmp_bound j hy).1

/-- The quadratic term only changes the complementary canonical coordinates.
Its cross term in momentum vanishes by the exact conservation plane. -/
theorem high_cone_chart_inverse_flux (c : Constants) {y : Amp} (hy : X 2 y) :
    flux (trialEinsteinInverse c y) = flux y := by
  let u := trialStrongWhiteInput (coordinates 2 y)
  let w := trialEinsteinStrongRiesz c u u
  let d := trialEnergyConfiguration w
  have hD : X 2 d := trialEnergyConfiguration_X w
  have hY := (amplitude_norm_of_X hy).1
  have hA := (amplitude_norm_of_X hD).1
  have hZ : X 2 (y - d) := (trialEinsteinInverse_coordinates c hy).1
  ext j
  change flux (y - d) j = flux y j
  have hCross : (pairAmp d (fluxAmp j y)).re = 0 := by
    have h := pair_configuration_flux j w hy
    change 2 * (pairAmp d (fluxAmp j y)).re =
      ⟪w, trialStrongWhiteInput (coordinates 2 (fluxProbe j y))⟫_ℝ at h
    rw [momentum_inner_zero c j hy] at h
    linarith
  have hPure : (pairAmp d (fluxAmp j d)).re = 0 := by
    have h := pair_configuration_flux j w hD
    rw [fluxProbe_configuration_zero, inner_zero_right] at h
    linarith
  have hCross' : (pairAmp y (fluxAmp j d)).re = 0 := by
    rw [← pair_fluxAmp_swap j y d, pair_re_swap (fluxAmp j y) d]
    exact hCross
  have hAmp : fluxAmp j (y - d) = fluxAmp j y - fluxAmp j d := by
    funext k
    exact smul_sub _ _ _
  have hpY := (amplitude_norm_of_X (fluxAmp_bound j hy).1).1
  have hpD := (amplitude_norm_of_X (fluxAmp_bound j hD).1).1
  rw [flux_eq_pair j (lower_X (by decide : 0 ≤ 2) hZ).1,
    flux_eq_pair j (lower_X (by decide : 0 ≤ 2) hy).1,
    hAmp, pair_sub_left hpY hpD (amplitude_sub hY hA), Complex.sub_re,
    pair_re_swap (fluxAmp j y) (y - d), pair_re_swap (fluxAmp j d) (y - d),
    pair_sub_left hY hA hpY, pair_sub_left hY hA hpD, Complex.sub_re, Complex.sub_re,
    hCross, hPure, hCross', pair_re_swap y (fluxAmp j y), sub_zero, sub_zero, sub_zero]

end QG.Scalar.Fields
