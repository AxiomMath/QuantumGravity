import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearForm
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearCoordinates
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! The uncut quadratic Hamiltonian shear as a bounded real bilinear map. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.WhiteSymbol Canonical.BH.RegularFlow

private def trialRawEinsteinCubic (c : Constants) : Shell 3 → Spins 3 → ℂ :=
  (cubic_symbol c).choose

private def trialEinsteinCubicBound (c : Constants) : ℝ := (cubic_symbol c).choose_spec.choose

private theorem trialEinsteinCubicBound_pos (c : Constants) : 0 < trialEinsteinCubicBound c :=
  (cubic_symbol c).choose_spec.choose_spec.1

private theorem trialRawEinsteinCubic_measurable (c : Constants) (a : Spins 3) :
    Measurable (fun k => trialRawEinsteinCubic c k a) :=
  (cubic_symbol c).choose_spec.choose_spec.2.1 a

theorem trialRawEinsteinCubic_diagonal (c : Constants) (k : Shell 3)
    (hk : ∀ i, k i ≠ 0) (f : Amp) :
    cubicKernel c f k = ∑ a, trialRawEinsteinCubic c k a * ∏ j, f (k j) (a j) :=
  ((cubic_symbol c).choose_spec.choose_spec.2.2 k hk).1 f

/-- Symmetric polarization of the original plane-wave primitive. -/
def trialEinsteinCubicCoefficient (c : Constants) : Shell 3 → Spins 3 → ℂ :=
  WhiteSymbol.average (trialRawEinsteinCubic c)

private theorem trialEinsteinCubicCoefficient_measurable (c : Constants) (a : Spins 3) :
    Measurable (fun k => trialEinsteinCubicCoefficient c k a) :=
  measurable_average (trialRawEinsteinCubic_measurable c) a

private theorem trialEinsteinCubicCoefficient_bound (c : Constants) (k : Shell 3)
    (hk : ∀ i, k i ≠ 0) (a : Spins 3) :
    ‖trialEinsteinCubicCoefficient c k a‖ ≤
      trialEinsteinCubicBound c * (∑ i, ‖k i‖) / ∏ i, ‖k i‖ := by
  let D := trialEinsteinCubicBound c * (∑ i, ‖k i‖) / ∏ i, ‖k i‖
  have hb (σ : Equiv.Perm (Fin 3)) : ‖rotate (trialRawEinsteinCubic c) σ k a‖ ≤ D := by
    have h := ((cubic_symbol c).choose_spec.choose_spec.2.2
      (k ∘ σ) (fun i => hk (σ i))).2 (a ∘ σ)
    change ‖rotate (trialRawEinsteinCubic c) σ k a‖ ≤
      trialEinsteinCubicBound c * (∑ i, ‖k (σ i)‖) / ∏ i, ‖k (σ i)‖ at h
    rw [Equiv.sum_comp σ (fun i => ‖k i‖), Equiv.prod_comp σ (fun i => ‖k i‖)] at h
    exact h
  unfold trialEinsteinCubicCoefficient WhiteSymbol.average
  rw [norm_mul, show ‖(1 / 6 : ℂ)‖ = (1 / 6 : ℝ) by norm_num [norm_div]]
  calc
    _ ≤ (1 / 6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3), ‖rotate (trialRawEinsteinCubic c) σ k a‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ (1 / 6 : ℝ) * ∑ _σ : Equiv.Perm (Fin 3), D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hb σ) (by norm_num)
    _ = D := by norm_num [Fintype.card_perm]; ring

private def trialEinsteinStrongSymbol (c : Constants) : Shell 3 → Spins 3 → ℂ :=
  trialStrongShearSymbol (trialEinsteinCubicCoefficient c)

private def trialEinsteinStrongForm (c : Constants) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ↥realFrameSpace) ℝ := by
  let C := 16 * trialEinsteinCubicBound c
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (trialEinsteinCubicBound_pos c).le
  exact trialShearStrongForm
    (trialStrongShearSymbol_measurable (trialEinsteinCubicCoefficient_measurable c))
    (trialShearLegWeight_memLp.const_mul C)
    (fun k => mul_nonneg hC (trialShearLegWeight_nonneg k)) (fun k a => by
      simpa only [mul_ite, C] using trialStrongShearSymbol_bound
        (trialEinsteinCubicBound_pos c).le (trialEinsteinCubicCoefficient_bound c) k a)

private abbrev H := ↥realFrameSpace

private def trialRealRiesz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem trialRealRiesz_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E →L[ℝ] ℝ) (w : E) :
    ⟪trialRealRiesz F, w⟫_ℝ = F w := InnerProductSpace.toDual_symm_apply

private def trialStrongRieszOutput : (H [×1]→L[ℝ] ℝ) →L[ℝ] H :=
  trialRealRiesz ∘L (continuousMultilinearCurryFin1 ℝ H ℝ).toLinearIsometry.toContinuousLinearMap

private def trialStrongRieszBilinear (F : H [×3]→L[ℝ] ℝ) : H →L[ℝ] H →L[ℝ] H :=
  ((ContinuousLinearMap.compL ℝ H (H [×1]→L[ℝ] ℝ) H) trialStrongRieszOutput) ∘L
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => H) ℝ).toLinearIsometry.toContinuousLinearMap
    ∘L F.curryLeft

private theorem trialStrongRieszBilinear_inner (F : H [×3]→L[ℝ] ℝ) (u v w : H) :
    ⟪trialStrongRieszBilinear F u v, w⟫_ℝ = F ![u, v, w] := by
  change ⟪trialRealRiesz
    (continuousMultilinearCurryFin1 ℝ H ℝ ((F.curryLeft u).curryLeft v)), w⟫_ℝ = _
  erw [trialRealRiesz_inner, continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.curryLeft_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The strong Riesz contraction. The two input conversions and the
tested output conversion contribute the coefficient 3 / (2 * √2). -/
def trialEinsteinStrongRiesz (c : Constants) : H →L[ℝ] H →L[ℝ] H :=
  (3 / (2 * Real.sqrt 2) : ℝ) • trialStrongRieszBilinear (trialEinsteinStrongForm c)

theorem trialEinsteinStrongRiesz_inner (c : Constants) (u v w : H) :
    ⟪trialEinsteinStrongRiesz c u v, w⟫_ℝ =
      (3 / (2 * Real.sqrt 2)) * (∑ a : Spins 3,
        ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => trialEinsteinStrongSymbol c k a)
          (frameRep u) (frameRep v) (frameRep w) p).re := by
  change ⟪(3 / (2 * Real.sqrt 2) : ℝ) • trialStrongRieszBilinear
    (trialEinsteinStrongForm c) u v, w⟫_ℝ = _
  refine (real_inner_smul_left
    (trialStrongRieszBilinear (trialEinsteinStrongForm c) u v) w (3 / (2 * Real.sqrt 2))).trans ?_
  erw [trialStrongRieszBilinear_inner]
  unfold trialEinsteinStrongForm
  erw [trialShearStrongForm_apply]
  rfl

/-- One bounded real bilinear map for the quadratic part of the forward
canonical shear. The same map is subtracted in its inverse. -/
def trialEinsteinStrongShear (c : Constants) : Phase →L[ℝ] Phase →L[ℝ] Phase :=
  let B := (trialEinsteinStrongRiesz c).bilinearComp trialStrongWhiteInput trialStrongWhiteInput
  ((ContinuousLinearMap.compL ℝ Phase H Phase) trialConfigurationCoordinates) ∘L B

/-- The inverse in physical energy amplitudes. -/
def trialEinsteinInverse (c : Constants) (y : Amp) : Amp :=
  let u := trialStrongWhiteInput (coordinates 2 y)
  y - trialEnergyConfiguration (trialEinsteinStrongRiesz c u u)

theorem trialEinsteinInverse_coordinates (c : Constants) {y : Amp} (hy : X 2 y) :
    X 2 (trialEinsteinInverse c y) ∧
    coordinates 2 (trialEinsteinInverse c y) =
      coordinates 2 y - trialEinsteinStrongShear c (coordinates 2 y) (coordinates 2 y) := by
  let u := trialStrongWhiteInput (coordinates 2 y)
  obtain ⟨hX, hEq⟩ := trialShearCoordinates_sub hy
    (trialEnergyConfiguration_X (trialEinsteinStrongRiesz c u u))
  refine ⟨hX, ?_⟩
  rw [trialEinsteinInverse, hEq, trialEnergyConfiguration_coordinates]
  rfl

end QG.Scalar.Scattering
