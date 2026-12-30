import QG.Scalar.Geometry.Normalization.Difference

/-! The finite prior leaves an isometric tangent's vacuum covariance unchanged. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Boson QG.Canonical.BH.Calibration
open DifferenceProof

private theorem part_pythagorean (p : Prior) (n : ℕ) {z : Amp} (hz : Amplitude z) :
    normAmp (part p n z)^2 + normAmp (z - part p n z)^2 = normAmp z^2 := by
  classical
  have hv (i : ℕ) : Amplitude (p.e i) := (p.modes.1.1 i).1
  have hs (i : ℕ) (_ : i ∈ Finset.range (p.count n)) :
      Amplitude (pairAmp (p.e i) z • p.e i) := amplitude_smul _ (hv i)
  have hp : Amplitude (part p n z) := amplitudeSum _ hs
  have hcoord (i : ℕ) (hi : i ∈ Finset.range (p.count n)) :
      pairAmp (p.e i) (part p n z) = pairAmp (p.e i) z := by
    rw [Composite.part, pairSumRight _ hs (hv i)]
    simp only [pair_smul_right, p.modes.1.2.1, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · exact fun h => (h hi).elim
  have hcross : pairAmp (part p n z) z = pairAmp (part p n z) (part p n z) := by
    conv_lhs => rw [Composite.part, pairSumLeft _ hs hz]
    rw [show pairAmp (part p n z) (part p n z) = _ from pairSumLeft _ hs hp]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pair_smul_left, pair_smul_left, hcoord i hi]
  rw [normSubSq hz hp, hcross, pairSelfRe hp]
  ring

/-- If the tangent preserves the incoming amplitude norm, the finite prior
and the returned complement give exactly the incoming vacuum variance. -/
theorem gaussian_eq_norm_of_isometric (p : Prior) (n : ℕ) (S : Tangent)
    (h : ∀ f, Amplitude f → normAmp (S.direct f) = normAmp f)
    (f : Amp) (hf : Amplitude f) :
    gaussian p n S f = normAmp f ^ 2 := by
  have hinv (u : Amp) (hu : Amplitude u) : normAmp (S.inverse u) = normAmp u :=
    (h _ (mapValid S.continuous.2 hu)).symm.trans (normCongr (S.onto u hu).1)
  have hd := mapValid S.continuous.1 hf
  have hp : Amplitude (part p n (S.direct f)) :=
    amplitudeSum _ fun i _ => amplitude_smul _ (p.modes.1.1 i).1
  change normAmp (part p n (S.direct f))^2 +
    normAmp (S.inverse (S.direct f - part p n (S.direct f)))^2 = _
  rw [hinv _ (amplitude_sub hd hp), part_pythagorean p n hd, h f hf]

/-- An isometric tangent admits the size-zero covariance difference. -/
def isometricCovarianceDifference (p : Prior) (n : ℕ) (S : Tangent)
    (h : ∀ f, Amplitude f → normAmp (S.direct f) = normAmp f) : Difference p n S :=
  zeroCovarianceDifference p n S (gaussian_eq_norm_of_isometric p n S h)

end QG.Scalar.Geometry
