import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinFormGerm
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotation
import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorColumnSymmetryAmplitude
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedEinsteinSetup
import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Scalar.Laboratory.NewtonMomentumReversal

/-! Form laws for the selected ordered Einstein Taylor terms. -/

noncomputable section
open Filter MeasureTheory Metric
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow Canonical.CellRegion
open QG.Scalar.Binding QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Fields
open FittedEinsteinForm FittedEinsteinShearRotation FittedTaylorWickSymmetry
open private transform_at from QG.Boson.Boost
open private inverse_rest from QG.Scalar.Geometry.Normalization.Blocks
open private inBall_mate smooth_mate x_mate reverseAux stationary_mate action_mate smallAux_reverse
  mate_smul_real from QG.Scalar.Laboratory.NewtonMomentumReversal

private theorem reflect_eq_sign (y : Amp) : ScalarParity.reflect y = signAmp y := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩ <;> simp [ScalarParity.reflect, signAmp, sc]

private theorem stationaryEnergy_sign (c : Constants) {y : Amp}
    (hs : SmoothEnergy y) (hy : inBall (einsteinStationary c).radius y) :
    (einsteinStationary c).E (signAmp y) = (einsteinStationary c).E y := by
  rw [← reflect_eq_sign]
  let B := einsteinStationary c
  have h := B.constrained y hy hs
  have hr := B.constrained (ScalarParity.reflect y)
    (ScalarParity.inBall_reflect hy) (ScalarParity.smooth_reflect hs)
  have hlift := B.stationaryBranch.unique _ (ScalarParity.inBall_reflect hy)
    (ScalarParity.smooth_reflect hs) _ (ScalarParity.stationary_reflect h.1)
      (B.stationaryBranch.chosen y hy hs)
  change B.lift y = B.lift (ScalarParity.reflect y) at hlift
  change B.E (ScalarParity.reflect y) = B.E y
  calc
    _ = Canonical.Energy.action c (ScalarParity.reflect y) 0 (B.lift (ScalarParity.reflect y)) :=
      hr.2.2.1
    _ = Canonical.Energy.action c y 0 (B.lift y) := by rw [← hlift, ScalarParity.action_reflect]
    _ = _ := h.2.2.1.symm

private theorem stationaryEnergy_mate (c : Constants) {y : Amp}
    (hs : SmoothEnergy y) (hy : inBall (einsteinStationary c).radius y) :
    (einsteinStationary c).E (realMate y) = (einsteinStationary c).E y := by
  let B := einsteinStationary c
  have h := B.constrained y hy hs
  have hr := B.constrained (realMate y) (inBall_mate hy) (smooth_mate hs)
  have hlift := B.stationaryBranch.unique _ (inBall_mate hy) (smooth_mate hs) _
    (stationary_mate h.1) (smallAux_reverse (B.stationaryBranch.chosen y hy hs))
  change reverseAux (B.lift y) = B.lift (realMate y) at hlift
  change B.E (realMate y) = B.E y
  calc
    _ = Canonical.Energy.action c (realMate y) 0 (B.lift (realMate y)) := hr.2.2.1
    _ = Canonical.Energy.action c y 0 (B.lift y) := by rw [← hlift, action_mate]
    _ = _ := h.2.2.1.symm

private theorem sign_X {y : Amp} (hy : X 2 y) : X 2 (signAmp y) := by
  rw [← reflect_eq_sign]
  exact ScalarParity.x_reflect hy

private theorem supported_sign {R : ℝ} {y : Amp} (hs : Supported R y) :
    Supported R (signAmp y) := by
  filter_upwards [hs] with k hk
  intro hout
  funext a
  simp [signAmp, hk hout]

private theorem supported_mate {R : ℝ} {y : Amp} (hs : Supported R y) :
    Supported R (realMate y) := by
  filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hs] with k hk
  intro hout
  have hn : -k ∉ closedBall (0 : Space3) R := by
    simpa only [mem_closedBall_zero_iff, norm_neg] using hout
  funext a
  simp [realMate, hk hn]

private theorem rotation_X (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) {y : Amp} (hy : X 2 y) :
    X 2 (transformAmp A y) := by
  have hw : xWeight 2 (transformAmp A y) = transformAmp A (xWeight 2 y) :=
    rotation_weight A hA _ (fun k => by simp [bracket]) y
  change Amplitude (xWeight 2 (transformAmp A y))
  rw [hw]
  exact transform_valid A hy

private theorem supported_rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    {R : ℝ} {y : Amp} (hs : Supported R y) : Supported R (transformAmp A y) := by
  filter_upwards [(momentum_quasiMeasurePreserving (inverseBoost A)).ae hs] with k hk
  intro hout
  have hpre : momentumMap (inverseBoost A) k ∉ closedBall (0 : Space3) R := by
    rwa [mem_closedBall_zero_iff, rest_momentum_norm _ (inverse_rest A hA), ← mem_closedBall_zero_iff]
  have hz : transformAmp A (0 : Amp) k = 0 :=
    congrFun ((transformAmpLinear A).map_zero) k
  rw [transform_at] at hz ⊢
  simpa only [hk hpre, Pi.zero_apply] using hz

private def mateLinearReal : Amp →ₗ[ℝ] Amp where
  toFun := realMate
  map_add' := realMateSemilinear.map_add
  map_smul' := mate_smul_real

private theorem differentiated_formLaws (c : Constants) {R : ℝ} (hR : 0 ≤ R)
    (hC : ∀ g, CubicRotation (physicalRotationLorentz_rest g) c)
    (hE : ∀ g : VacancySO3, ∃ r > (0 : ℝ), ∀ z : Amp, SmoothEnergy z → inBall r z →
      (einsteinStationary c).E (transformAmp (physicalRotationLorentz g) z) =
        (einsteinStationary c).E z) (n : ℕ) :
    FormLaws R (trialDifferentiatedTerm (remainder c R) n).form := by
  constructor
  · intro y hy hs g
    let A := physicalRotationLorentz g
    let hA := physicalRotationLorentz_rest g
    obtain ⟨r, hr, he⟩ := hE g
    exact differentiated_invariant c hR hr ((transformAmpLinear A).restrictScalars ℝ)
      (rotation_X A hA) (supported_rotation A hA)
      (trialEinsteinInverse_rotation g (hC g)) he
      (fun h => congrArg Complex.re (transform_pair A (amplitude_norm_of_X h).1
        (amplitude_norm_of_X h).1)) y hy hs
  · intro y hy hs
    exact differentiated_invariant c hR (einsteinStationary c).positive
      (signAmpLinear.restrictScalars ℝ) sign_X supported_sign (trialEinsteinInverse_sign c)
      (fun _ => stationaryEnergy_sign c)
      (fun {y} _ => congrArg Complex.re (sign_pair y y)) y hy hs
  · intro y hy hs
    have he := differentiated_invariant c hR (einsteinStationary c).positive
      mateLinearReal (fun h => x_mate h) supported_mate (trialEinsteinInverse_mate c)
      (fun _ => stationaryEnergy_mate c)
      (fun {y} _ => by
        change (pairAmp (realMate y) (realMate y)).re = _
        rw [mate_pair, Complex.conj_re]) y hy hs
    exact he.trans ((trialDifferentiatedTerm (remainder c R) n).realValue _).symm

/-- Every member of the actual ordered Taylor list satisfies the physical form
laws at its stage support radius. The two rotation identities are the only
additional premises. -/
theorem trialOrderedEinsteinTerms_formLaws (c : Constants) (j : ℕ)
    (hC : ∀ g, CubicRotation (physicalRotationLorentz_rest g) c)
    (hE : ∀ g : VacancySO3, ∃ r > (0 : ℝ), ∀ z : Amp, SmoothEnergy z → inBall r z →
      (einsteinStationary c).E (transformAmp (physicalRotationLorentz g) z) =
        (einsteinStationary c).E z)
    (p : TrialRealTaylorTerm) (hp : p ∈ trialOrderedEinsteinTerms c j) :
    FormLaws (2 * bandScale j ^ 16 / c.length) p.form := by
  unfold trialOrderedEinsteinTerms trialEinsteinTaylorTerms at hp
  obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hp
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  exact differentiated_formLaws c (by positivity) hC hE n.val

end QG.Scalar.Scattering
