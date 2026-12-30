import QG.Scalar.Measurements.Stations.Ward.StationWardCoreSum
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Boson.AmpSpace
import QG.Scalar.Measurements.Stations.Waves.StationWaveQuadratures

/-! Physical representatives for the two quadratures of finite Ward sums. -/

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (x_zero x_add x_smul)
open QG.Scalar.Geometry.DifferenceProof (mapValid mapZero)

set_option autoImplicit false

/-- Each annular column and its reflection give two physical quadratures.
The second quadrature has smooth energy. -/
def StationWardPhysical (F : Tangent) (K : StationWardColumns) : Prop :=
  ∀ i y, StationWaveAnnular y → ∃ a u : Amp,
    Amplitude a ∧ Amplitude u ∧ SmoothEnergy u ∧
    K i y = ampLp (F.direct a) + Complex.I • ampLp (F.direct u) ∧
    K (i.1,-i.2) (stationWaveConj y) =
      ampLp (F.direct a) - Complex.I • ampLp (F.direct u)

/-- Sum the physical representatives with the compact-cut pairing signs. -/
theorem StationWardPhysical.list {F : Tangent} {K : StationWardColumns}
    (physical : StationWardPhysical F K)
    (I : Finset (ModeIndex × ℤ)) (y : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ))
    (hy : ∀ i, StationWaveAnnular (y i)) :
    let A := ∑ i ∈ I, K i (y i)
    let B := ∑ i ∈ I, K (i.1,-i.2) (stationWaveConj (y i))
    ∃ a u : Amp, Amplitude a ∧ Amplitude u ∧ SmoothEnergy u ∧
      (∀ f : Amp, Amplitude f →
        (⟪ampLp (F.direct f), A+B⟫_ℂ).im = -2 * (pairAmp f a).im ∧
        (⟪ampLp (F.direct f), -Complex.I • (A-B)⟫_ℂ).im = -2 * (pairAmp f u).im) ∧
      ‖A‖^2 - ‖B‖^2 = -4 * (pairAmp a u).im := by
  classical
  intro A B
  have valid {f : Amp} (hf : Amplitude f) : Amplitude (F.direct f) :=
    mapValid F.continuous.1 hf
  have directAdd {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      ampLp (F.direct (f + g)) = ampLp (F.direct f) + ampLp (F.direct g) := by
    rw [← ampLp_add (valid hf) (valid hg)]
    apply ampLp_congr (valid (amplitude_add hf hg)) (amplitude_add (valid hf) (valid hg))
    simpa only [one_smul] using (F.continuous.1.choose_spec f hf).2.2 g hg (1 : ℝ)
  have directZero : ampLp (F.direct 0) = 0 := by
    rw [ampLp_congr (valid zero_amplitude) zero_amplitude (mapZero F.continuous.1), ampLp_zero]
  have sumPhysical (J : Finset (ModeIndex × ℤ)) :
      ∃ a u : Amp, Amplitude a ∧ Amplitude u ∧ SmoothEnergy u ∧
        (∑ i ∈ J, K i (y i)) = ampLp (F.direct a) + Complex.I • ampLp (F.direct u) ∧
        (∑ i ∈ J, K (i.1,-i.2) (stationWaveConj (y i))) =
          ampLp (F.direct a) - Complex.I • ampLp (F.direct u) := by
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨0, 0, zero_amplitude, zero_amplitude, x_zero, by simp [directZero],
        by simp [directZero]⟩
    | insert i J hi ih =>
      obtain ⟨a, u, ha, hu, hSmooth, hA, hB⟩ := physical i (y i) (hy i)
      obtain ⟨p, q, hp, hq, hSmooth', hA', hB'⟩ := ih
      refine ⟨a + p, u + q, amplitude_add ha hp, amplitude_add hu hq,
        fun m => x_add (hSmooth m) (hSmooth' m), ?_, ?_⟩
      · rw [Finset.sum_insert hi, hA, hA', directAdd ha hp, directAdd hu hq, smul_add]
        abel
      · rw [Finset.sum_insert hi, hB, hB', directAdd ha hp, directAdd hu hq, smul_add]
        abel
  obtain ⟨a, u, ha, hu, hSmooth, hA, hB⟩ := sumPhysical I
  change A = _ at hA
  change B = _ at hB
  have hSum : A + B = (2 : ℂ) • ampLp (F.direct a) := by
    rw [hA, hB, two_smul]
    abel
  have hDiff : A - B = Complex.I • ((2 : ℂ) • ampLp (F.direct u)) := by
    rw [hA, hB, two_smul, smul_add]
    abel
  have hSecond : -Complex.I • (A - B) = (2 : ℂ) • ampLp (F.direct u) := by
    rw [hDiff, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hSymp {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      (⟪ampLp (F.direct f), ampLp (F.direct g)⟫_ℂ).im = (pairAmp f g).im := by
    rw [ampLp_inner (valid hf) (valid hg), F.symplectic _ _ hf hg]
  have hPairNeg (f g : Amp) : pairAmp f (-g) = -pairAmp f g := by
    simpa only [neg_one_smul, neg_mul, one_mul] using pair_smul_right (-1 : ℂ) f g
  have hRead {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      (⟪ampLp (F.direct f), (2 : ℂ) • ampLp (F.direct g)⟫_ℂ).im =
        -2 * (pairAmp f (-g)).im := by
    rw [two_smul, inner_add_right, Complex.add_im, hSymp hf hg, hPairNeg, Complex.neg_im]
    ring
  refine ⟨-a, -u, amplitude_neg ha, amplitude_neg hu, ?_, ?_, ?_⟩
  · intro m
    simpa only [neg_one_smul] using x_smul (-1 : ℝ) (hSmooth m)
  · intro f hf
    rw [hSum, hSecond]
    exact ⟨hRead hf ha, hRead hf hu⟩
  · have hCross : (⟪A+B,A-B⟫_ℂ).re = ‖A‖^2 - ‖B‖^2 := by
      have hComm : (⟪B,A⟫_ℂ).re = (⟪A,B⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) B A
      have hSelf (z : RealFrameAmbient) : (⟪z,z⟫_ℂ).re = ‖z‖^2 :=
        (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
      simp only [inner_add_left, inner_sub_right, Complex.add_re, Complex.sub_re, hSelf, hComm]
      ring
    have hBothNeg : pairAmp (-a) (-u) = pairAmp a u := by
      rw [hPairNeg]
      simpa only [neg_one_smul, map_neg, map_one, neg_mul, one_mul, neg_neg] using
        congrArg Neg.neg (pair_smul_left (-1 : ℂ) a u)
    rw [hBothNeg, ← hCross, hSum, hDiff, inner_smul_right, Complex.I_mul_re]
    simp only [two_smul, inner_add_left, inner_add_right, Complex.add_im, hSymp ha hu]
    ring

end QG.Scalar.Measurements.Stations
