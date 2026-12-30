import QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetry
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftSymmetry

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
namespace FittedOrderedSymmetry

open QG.Scalar.Binding CellRegion
open BindingSourceRotation (spinMix wave_boost_rest)
open private fittedLegEnergy_rotate fittedWeightedEnergy_rotate from
  QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private trialSoftSymbol from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private trialOrderedRead_borel from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedReads
open private trialOrderedGuardWeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

/-- The three physical symmetries needed by the fitted reserve splice. -/
def Physical {c : Constants} (x : Realized c) (T : Op x.H) : Prop :=
  (∀ g : VacancySO3, Commute T (unitaryOp (x.F.boost (physicalRotationLorentz g)))) ∧
  Commute T (unitaryOp x.θ.boundary.symmetry.sign) ∧
  Function.Commute T x.θ.boundary.symmetry.mate

variable {c : Constants} {x : Realized c}

/-- The exact scalar wave multiplier with real isometry-invariant weights
intertwines spin mixing, scalar parity, and conjugate reflection. -/
private theorem realDiagonal_physical (T : Op x.H) (w : ∀ n, Shell n → ℝ)
    (hWave : ∀ n v, x.F.wave n (T v) =ᵐ[volume] fun k => (w n k : ℂ) • x.F.wave n v k)
    (hInvariant : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) n (k : Shell n), w n (R ∘ k) = w n k) :
    Physical x T := by
  refine ⟨fun g => ?_, ?_, ?_⟩
  · let A := physicalRotationLorentz g
    have hA := physicalRotationLorentz_rest g
    apply ContinuousLinearMap.ext
    intro v
    change T (x.F.boost A v) = x.F.boost A (T v)
    apply wave_extensionality x.F
    intro n
    let R := (vacancyLorentzRotation A hA).val
    let J := vacancyShellIsometry R.symm n
    have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
    filter_upwards [hWave n (x.F.boost A v), wave_boost_rest x.F A hA n v,
      wave_boost_rest x.F A hA n (T v), hJ.ae (hWave n v)] with k hw hv hTv hpre
    rw [hw, funext hTv, funext hv]
    change _ = spinMix R (x.F.wave n (T v) (J k))
    change x.F.wave n (T v) (J k) = _ at hpre
    rw [hpre]
    change _ = spinMix R ((w n (J k) : ℂ) • x.F.wave n v (J k))
    have ht : w n (J k) = w n k := hInvariant R.symm n k
    rw [ht]
    funext σ
    simp only [spinMix, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply ContinuousLinearMap.ext
    intro v
    let U := x.θ.boundary.symmetry.sign
    change T (U v) = U (T v)
    apply wave_extensionality x.F
    intro n
    filter_upwards [hWave n (U v), hWave n v, RowSign.wave_sign x.θ.boundary.symmetry n v,
      RowSign.wave_sign x.θ.boundary.symmetry n (T v)] with k h₁ h₂ h₃ h₄
    funext σ
    rw [h₁, h₄ σ, h₂]
    have hsign : x.F.wave n (U v) k σ = RowSign.weight σ * x.F.wave n v k σ := h₃ σ
    simp only [Pi.smul_apply, smul_eq_mul, hsign]
    ring
  · intro v
    let J := x.θ.boundary.symmetry
    apply wave_extensionality x.F
    intro n
    have hneg : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
      volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
        (fun _ => Measure.measurePreserving_neg _)
    filter_upwards [hWave n (J.mate v), hneg.quasiMeasurePreserving.ae (hWave n v),
      vacancyFock_wave_mate x.F J v n, vacancyFock_wave_mate x.F J (T v) n]
      with k h₁ h₂ h₃ h₄
    rw [h₁, h₃, h₄]
    funext σ
    change (w n k : ℂ) * conj (x.F.wave n v (-k) σ) = conj (x.F.wave n (T v) (-k) σ)
    change x.F.wave n (T v) (-k) = _ at h₂
    rw [h₂]
    have ht : w n (-k) = w n k := hInvariant (LinearIsometryEquiv.neg ℝ) n k
    simp only [ht, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]

private theorem orderedMeasurement_rotate (F : Profiles) (j : ℕ) (q r h : ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) (k : Shell n) :
    (trialOrderedMeasurement (c := c) F j q r h).value n (R ∘ k) =
      (trialOrderedMeasurement (c := c) F j q r h).value n k := by
  have hMomentum : trialOrderedMeasuredMomentum (c := c) F j q r (R ∘ k) =
      R (trialOrderedMeasuredMomentum (c := c) F j q r k) := by
    simp [trialOrderedMeasuredMomentum, omega, unitDirection, fittedLegEnergy_rotate,
      map_sum, map_smul]
  simp only [trialOrderedMeasurement, hMomentum, R.norm_map, trialOrderedMeasuredEnergy,
    fittedWeightedEnergy_rotate]

theorem trialOrderedRead_physical (F : Profiles) (j : ℕ) (q r h : ℝ)
    {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) :
    Physical x (trialOrderedRead x F j q r h f B) := by
  let w (n : ℕ) (k : Shell n) :=
    max (-B) (min (f ((trialOrderedMeasurement (c := c) F j q r h).value n k)) B)
  apply realDiagonal_physical _ w
  · intro n v
    exact (trialOrderedMeasurement (c := c) F j q r h).spectral_bounded (realizedSectors x)
      (trialOrderedRead_borel hf hB) n v
  · intro R n k
    rw [show w n (R ∘ k) =
      max (-B) (min (f ((trialOrderedMeasurement (c := c) F j q r h).value n (R ∘ k))) B) from rfl,
      orderedMeasurement_rotate F j q r h R n k]

theorem trialOrderedStrongGuard_physical (a r : ℝ) {ζ : ℝ → ℝ} (hζ : Measurable ζ) :
    Physical x (trialOrderedStrongGuard x a r hζ) := by
  apply realDiagonal_physical _ (fun _ k => trialOrderedGuardWeight c a r ζ k)
    (trialOrderedStrongGuard_wave x a r hζ)
  intro R n k
  simp only [trialOrderedGuardWeight, fittedWeightedEnergy_rotate]

end FittedOrderedSymmetry
end QG.Scalar.Scattering
