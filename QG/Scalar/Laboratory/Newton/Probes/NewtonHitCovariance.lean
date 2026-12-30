import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAction
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLower

/-! Covariance of the clipped lowering under coherent unitary actions. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition

set_option autoImplicit false

variable (U : Unitary completedHilbert completedHilbert)
  (hQ : ∀ n v, U (newtonHitQ n v) = newtonHitQ n (U v))
  {F : Amp → Amp} (hAmp : ∀ {f}, Amplitude f → Amplitude (F f))
  (hExp : ∀ {f}, Amplitude f → U (completedSectors.expVec f) = completedSectors.expVec (F f))
  (hPair : ∀ {f g}, Amplitude f → Amplitude g → pairAmp (F f) (F g) = pairAmp f g)

include hQ hAmp hExp hPair

/-- The one-particle change of variables conjugates the lowering at every
input cut, including the zero cut. -/
theorem newtonHitLower_unitary_covariance (n : ℕ) {f : Amp} (hf : Amplitude f) :
    U.conjStarAlgEquiv (newtonHitLower n hf) = newtonHitLower n (hAmp hf) := by
  let S := completedSectors
  have hIntertwine :
      unitaryOp U * newtonHitLower n hf = newtonHitLower n (hAmp hf) * unitaryOp U := by
    cases n with
    | zero => simp [newtonHitLower]
    | succ n =>
      apply onTotal S.total
      rintro ⟨g, hg⟩
      change U (newtonHitLower (n + 1) hf (S.expVec g)) =
        newtonHitLower (n + 1) (hAmp hf) (U (S.expVec g))
      rw [newtonHitLower_coherent n hf hg, map_smul, hQ, hExp hg,
        newtonHitLower_coherent n (hAmp hf) (hAmp hg), hPair hf hg]
  apply ContinuousLinearMap.ext
  intro v
  have h := DFunLike.congr_fun hIntertwine (U.symm v)
  change U (newtonHitLower n hf (U.symm v)) = newtonHitLower n (hAmp hf) (U (U.symm v)) at h
  rw [U.apply_symm_apply] at h
  exact h

/-- A coherent unitary carrying band-supported labels back into the band
acts on every polynomial approximation on every count square. -/
theorem NewtonHitAction.of_coherent_unitary {V : Set Space3}
    (hSupport : ∀ {f}, Amplitude f → (∀ᵐ k ∂volume, k ∉ V → f k = 0) →
      ∀ᵐ k ∂volume, k ∉ V → F f k = 0) :
    NewtonHitAction V U.conjStarAlgEquiv.toStarRingEquiv := by
  apply NewtonHitAction.unitary U hQ
  intro f hf hV
  exact ⟨F f, hAmp hf, hSupport hf hV, fun n =>
    newtonHitLower_unitary_covariance U hQ hAmp hExp hPair n hf⟩

end QG.Scalar.Laboratory
