import QG.Scalar.Measurements.Stations.QuantumFields.StationWickPolynomial
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickConjugate
import QG.Scalar.Measurements.Stations.Writing.StationWriterCut
import QG.Scalar.Measurements.Stations.QuantumFields.StationGaussianEndpoints
import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointTensorGram

/-! Three Gaussian averages on the actual rectangular writer, with the same two energy cuts. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Scalar.Laboratory GaussianPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1100000

open private amplify_idleAxis from QG.Scalar.Integration.Calibration.NormalWeylState
open private ampLp_sum_real from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointTensorGram

variable {H : Hilbert} {ι : Type} [Fintype ι] {n : ℕ}

def stationWickTerm (A : FaceWickCubic) (h : ℝ) (S : Sectors H) (b : WhiteBasis)
    (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (i : ι) : H.E →L[ℂ] Idle H ℕ :=
  a i • (idleAxis H (r i)).comp (unitaryOp (A.weyl h S b (f i)))

theorem stationWickTerm_sum (A : FaceWickCubic) (h : ℝ) (S : Sectors H) (b : WhiteBasis)
    (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (v : H.E) :
    ∑ i, stationWickTerm A h S b r f a i v = stationWickPolynomial A h S b r f a v := by
  rw [stationWickPolynomial, stationWriterPolynomial, sum_apply]
  rfl

/-- The common probing Weyl conjugates the rectangular sum, also when
different summands occupy the same row. -/
theorem stationWickTerm_conjugate (A : FaceWickCubic) (h : ℝ) (S : Sectors H) (b : WhiteBasis)
    (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (hf : ∀ i, Amplitude (f i))
    (g : Fin n → Amp) (hg : ∀ j, Amplitude (g j)) (t : Fin n → ℝ) (v : H.E) :
    let U := A.weyl h S b (stationWickProbe g t)
    (∑ i, gaussChar (fun j => (pairAmp (g j) (f i)).re) t • stationWickTerm A h S b r f a i v) =
      amplify ℕ (unitaryOp U) (stationWickPolynomial A h S b r f a (U.symm v)) := by
  intro U
  rw [← stationWickTerm_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [stationWickTerm, smul_apply, ContinuousLinearMap.comp_apply, map_smul, amplify_idleAxis]
  change _ = a i • idleAxis H (r i) (U (A.weyl h S b (f i) (U.symm v)))
  rw [show U (A.weyl h S b (f i) (U.symm v)) = _ from
    stationWickProbe_conjugate A h S b g hg t (hf i) v, map_smul, smul_comm]
  rfl

/-- A character twist costs at most the norm of the original polynomial
at any other cubic. -/
theorem stationWickTerm_norm (A B : FaceWickCubic) (h : ℝ) (S : Sectors H) (b : WhiteBasis)
    (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (hf : ∀ i, Amplitude (f i))
    (g : Fin n → Amp) (hg : ∀ j, Amplitude (g j)) (t : Fin n → ℝ) (v : H.E) :
    ‖∑ i, gaussChar (fun j => (pairAmp (g j) (f i)).re) t • stationWickTerm A h S b r f a i v‖ ≤
      ‖stationWickPolynomial B h S b r f a‖ * ‖v‖ := by
  let U := A.weyl h S b (stationWickProbe g t)
  let T := stationWickPolynomial A h S b r f a
  rw [stationWickTerm_conjugate A h S b r f a hf g hg t v]
  calc
    _ = ‖T (U.symm v)‖ := amplifyUnit U _
    _ ≤ ‖T‖ * ‖U.symm v‖ := T.le_opNorm _
    _ = _ := by rw [U.symm.norm_map, stationWickPolynomial_norm A B h S b r f a hf]

def stationWickAverage (A : FaceWickCubic) (h : ℝ) (S : Sectors H) (b : WhiteBasis)
    (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (p : ι → Fin n → ℝ) (v : H.E) : Idle H ℕ :=
  ∑ i, envelope (p i) ^ 3 • stationWickTerm A h S b r f a i v

attribute [local instance] InnerProductSpace.complexToReal

/-- The endpoint error only sees the square sum of the weighted probes.
The single-label estimate is applied before the Gaussian integration. -/
theorem stationWickAverage_error (A : FaceWickCubic) (h : ℝ) (S : Sectors H) (b : WhiteBasis)
    (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (hf : ∀ i, Amplitude (f i))
    (P : Op H) (hP : IsStarProjection P) (W : Space3 → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hCut : ∀ u : Amp, Amplitude u → Amplitude (weightAmp W u) → ∀ z : H.E,
      ‖A.weyl h S b u (P z) - P z‖ ≤ K * normAmp (weightAmp W u) * ‖z‖)
    (g : Fin n → Amp) (hg : ∀ j, Amplitude (g j)) (hw : ∀ j, Amplitude (weightAmp W (g j)))
    (v : H.E) :
    let p := fun i j => (pairAmp (g j) (f i)).re
    let T := stationWickPolynomial A h S b r f a
    let Q := amplify ℕ P
    ‖Q (stationWickAverage A h S b r f a p (P v)) - Q (T (P v))‖ ≤
      3 * K * Real.sqrt (∑ j, normAmp (weightAmp W (g j)) ^ 2) * ‖T‖ * ‖v‖ := by
  intro p T Q
  let w := fun j => ampLp (weightAmp W (g j))
  let a' := fun i => Q (stationWickTerm A h S b r f a i (P v))
  have hBound (t : Fin n → ℝ) :
      ‖(∑ i, gaussChar (p i) t • a' i) - ∑ i, a' i‖ ≤ (K * ‖T‖ * ‖v‖) * ‖∑ j, t j • w j‖ := by
    let u := stationWickProbe g t
    obtain ⟨hs,hLp⟩ := ampLp_sum_real Finset.univ _ hw t
    have hu : Amplitude (weightAmp W u) := by
      rw [show u = stationWickProbe g t from rfl, stationWickProbe_weightAmp]
      exact amplitude_smul _ hs
    have hnorm : normAmp (weightAmp W u) = 1 / 2 * ‖∑ j, t j • w j‖ := by
      rw [stationWickProbe_weighted_norm W g t, ← ampLp_norm hs, hLp]
      simp only [w, Complex.coe_smul]
      rfl
    have herr := stationWriterCut_norm_le P hP (A.weyl h S b u)
      (mul_nonneg hK (show 0 ≤ normAmp (weightAmp W u) from Real.sqrt_nonneg _))
      (hCut u (stationWickProbe_valid g hg t) hu) T v
    have hχ := congrArg Q (stationWickTerm_conjugate A h S b r f a hf g hg t (P v))
    have h₀ := congrArg Q (stationWickTerm_sum A h S b r f a (P v))
    simp only [map_sum, map_smul] at hχ h₀
    dsimp only [p,a']
    rw [hχ, h₀]
    exact herr.trans_eq (by rw [hnorm]; ring)
  have hAvg := stationGaussianEndpoint_norm_le w p a'
    (show 0 ≤ K * ‖T‖ * ‖v‖ by positivity) hBound
  have hSum : (∑ j, ‖w j‖ ^ 2) = ∑ j, normAmp (weightAmp W (g j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (ampLp_norm (hw j))
  rw [hSum] at hAvg
  have h₀ : Q (T (P v)) = ∑ i, a' i := by
    rw [← stationWickTerm_sum A h S b r f a (P v), map_sum]
  rw [h₀, stationWickAverage, map_sum]
  simp only [map_smul]
  exact hAvg.trans_eq (by ring)

end QG.Scalar.Measurements.Stations
