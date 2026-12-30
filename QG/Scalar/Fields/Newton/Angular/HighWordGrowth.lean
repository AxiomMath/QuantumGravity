import QG.Scalar.Fields.Newton.Angular.HighWordEnergy
import QG.Scalar.Fields.Newton.Angular.HighRowEstimate
import QG.Scalar.Geometry.Flow.ReadingJetWords
import QG.Scalar.Geometry.Flow.CommutatorTerms

/-! Pointwise growth of the spatial word energy on a solved trajectory. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Canonical.SmallBranch (ae_eq_of_coordinates_eq coordinates_congr)
open QG.Scalar.Geometry (x_add xNorm_nonneg)
open private weakNorm weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The base derivative and the differentiated remainder may have
independent prices at the chosen time. The representatives are used only
through their almost-everywhere classes. -/
theorem high_word_growth_of_remainder {f : E → ℝ} (hp : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    {ρ T : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp} (hSol : solves ρ grad z y T)
    {t : ℝ} (ht : t ∈ Icc (-T) T)
    (hGradX : X 2 (grad (y t)))
    (hGrad : newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t)))
    {n : ℕ} (a : Fin n → Axis) {g l : Amp}
    (hg : SmoothEnergy g) (hgRep : newtonPoint g = newtonGradient f (newtonPoint (y t)))
    (hl : SmoothEnergy l)
    (hlRep : newtonPoint l =
      fderiv ℝ (newtonGradient f) (newtonPoint (y t)) (newtonPoint (spatialWord a (y t))))
    (hNear : ∀ u, weakNorm (fderiv ℝ (newtonGradient f) (newtonPoint (y t)) u) ≤
      1/2 * weakNorm u)
    {A R : ℝ}
    (hJet : ∀ u, weakNorm (iteratedFDeriv ℝ 2 (newtonGradient f) (newtonPoint (y t))
      ![newtonPoint (vectorField (grad (y t))), u]) ≤ A * weakNorm u)
    (hRem : normAmp (vectorField (spatialWord a g - l)) ≤ R) :
    ∃ d, HasDerivAt (fun s => newtonWordEnergy f a (y s)) d t ∧
      |d| ≤ 2 * A * normAmp (spatialWord a (y t)) ^ 2 + 6 * normAmp (spatialWord a (y t)) * R := by
  have hy : SmoothEnergy (y t) := (hSol.2 t ht).2.1
  let w := spatialWord a (y t)
  let u := spatialWord a g
  have hw : SmoothEnergy w := smooth_spatialWord hy a
  have hu : SmoothEnergy u := smooth_spatialWord hg a
  have hSum : SmoothEnergy (y t + g) := fun j => x_add (hy j) (hg j)
  have hGradAE : grad (y t) =ᵐ[volume] y t + g := by
    have hPoint : newtonPoint (grad (y t)) = newtonPoint (y t + g) := by
      rw [hGrad, newton_point_add (hy 2) (hg 2), hgRep]
    rw [newton_point_eq hGradX, newton_point_eq (hSum 2)] at hPoint
    exact ae_eq_of_coordinates_eq hGradX (hSum 2) (congrArg Subtype.val hPoint)
  have hVelocityAE :
      spatialWord a (vectorField (grad (y t))) =ᵐ[volume] vectorField (w + u) := by
    rw [spatialWord_vectorField]
    have hWord := spatialWord_ae_congr a hGradAE
    rw [spatialWord_add] at hWord
    filter_upwards [hWord] with k hk
    change vectorField (spatialWord a (grad (y t))) k =
      vectorField (spatialWord a (y t) + spatialWord a g) k
    funext i
    simp only [vectorField, hk]
  have hVelocityX : X 2 (spatialWord a (vectorField (grad (y t)))) :=
    (spatialWord_bound 2 a ((hSol.2 t ht).2.2 (2 + n)).1).1
  have hSumVelocityX : X 2 (vectorField (w + u)) :=
    newton_vector_smooth (fun j => x_add (hw j) (hu j)) 2
  have hVelocity : newtonPoint (spatialWord a (vectorField (grad (y t)))) =
      newtonPoint (vectorField (w + u)) := by
    rw [newton_point_eq hVelocityX, newton_point_eq hSumVelocityX]
    exact Subtype.ext (coordinates_congr hVelocityX hSumVelocityX hVelocityAE)
  have hxDeriv := newton_point_derivative (solves_coordinates_hasDerivAt hSol 2 t ht)
  have hwDeriv := newton_point_derivative (solves_spatialWord_hasDerivAt hSol ht a 2)
  rw [hVelocity] at hwDeriv
  have hCancel := newton_word_cancellation hw hu hl
  rw [hlRep] at hCancel
  obtain ⟨d, hd, hBound⟩ := high_word_derivative hxDeriv hwDeriv hp hSmooth hNear hJet hCancel
  refine ⟨d, hd, ?_⟩
  have hW : weakNorm (newtonPoint w) = normAmp w := by
    rw [newton_point_eq (hw 2), weakNorm_physical]
  have hDiff : SmoothEnergy (u - l) := fun j => x_sub (hu j) (hl j)
  have hR : weakNorm (newtonPoint (vectorField (u - l))) = normAmp (vectorField (u - l)) := by
    rw [newton_point_eq (newton_vector_smooth hDiff 2), weakNorm_physical]
  change |d| ≤ 2 * A * normAmp w ^ 2 + 6 * normAmp w * R
  rw [show spatialWord a (y t) = w from rfl, hW, hR] at hBound
  exact hBound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRem
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))

/-- The quadratic differentiated remainder and the velocity Hessian price
give a cubic bound, uniformly across the words through order `m`. -/
theorem high_word_growth (m : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ C > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f → ContDiff ℝ ∞ (newtonGradient f) →
      ∀ {ρ T : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, solves ρ grad z y T →
      ∀ {t : ℝ}, t ∈ Icc (-T) T → X 2 (grad (y t)) →
      newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t)) →
      HighRowWords m (y t) D (newtonGradient f) →
      (∀ u, weakNorm (fderiv ℝ (newtonGradient f) (newtonPoint (y t)) u) ≤ 1/2 * weakNorm u) →
      (∀ u, weakNorm (iteratedFDeriv ℝ 2 (newtonGradient f) (newtonPoint (y t))
        ![newtonPoint (vectorField (grad (y t))), u]) ≤ D * xNorm m (y t) * weakNorm u) →
      ∀ {n : ℕ}, n ≤ m → ∀ a : Fin n → Axis,
        ∃ d, HasDerivAt (fun s => newtonWordEnergy f a (y s)) d t ∧
          |d| ≤ C * xNorm m (y t) ^ 3 := by
  refine ⟨8 * D, by positivity, ?_⟩
  intro f hp hSmooth ρ T y z grad hSol t ht hGradX hGrad hRows hNear hJet n hn a
  obtain ⟨g, hg, hgRep, _, _, hWords⟩ := hRows
  obtain ⟨l, hl, hlRep, hRem⟩ := hWords hn a
  obtain ⟨d, hd, hBound⟩ := high_word_growth_of_remainder hp hSmooth hSol ht hGradX hGrad
    a hg hgRep hl hlRep hNear hJet hRem
  refine ⟨d, hd, hBound.trans ?_⟩
  have hW := spatialWord_norm_le (hSol.2 t ht).2.1 hn a
  let S := xNorm m (y t)
  have hS : 0 ≤ S := xNorm_nonneg m (y t)
  calc
    _ ≤ 2 * (D * S) * S ^ 2 + 6 * S * (D * S ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hW 2) (by positivity))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hW (by norm_num)) (by positivity))
    _ = _ := by dsimp only [S]; ring

end QG.Scalar.Fields
