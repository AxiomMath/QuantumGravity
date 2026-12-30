import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRegisteredPayment
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

/-! Unit energy-transfer support and the lower spectral floor on the
bounded prefix generators used in the homogeneous energy estimate. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay QG.Spectral
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

theorem einsteinGenerator_compressedSupport {c : Constants} (x : Realized c)
    (W : Windows) (start cap : ℝ) (first i m N : ℕ) (L : ℕ → ℝ) (hL : ∀ j, 0 < L j)
    (hLate : ∀ d ≥ first, Late c W d) :
    let E := x.F.energy
    let Q := E.P (Ico 0 (N : ℝ))
    let T := generator (dyad x W start cap first (einsteinTable c L hL)) i m
    let A := Q * T * Q
    IsSelfAdjoint A ∧ E.P (Icc 1 (N : ℝ)) * A = A := by
  intro E Q T A
  let U := Ico (0 : ℝ) (N : ℝ)
  let V := Icc (1 : ℝ) (N : ℝ)
  let B := E.P V
  let P := E.P (Ioi (1 : ℝ))
  have hQ : IsSelfAdjoint Q := E.symm _ measurableSet_Ico
  have hP : IsSelfAdjoint P := E.symm _ measurableSet_Ioi
  have hT : IsSelfAdjoint T :=
    generator_self (fun d => dyad_row x W start cap first (einsteinTable c L hL) hLate d) i m
  refine ⟨?_, ?_⟩
  · change star (Q * T * Q) = Q * T * Q
    rw [star_mul, star_mul, hQ.star_eq, hT.star_eq, mul_assoc]
  have hTP : T * P = T := by
    ext v
    change T (P v) = T v
    have h := congrArg T (response_projection_complement (x := x) (Iic 1) measurableSet_Iic v)
    rw [map_add, einsteinGenerator_low_energy_zero x W start cap first i m L hL hLate, zero_add] at h
    rwa [compl_Iic] at h
  have hPT : P * T = T := by
    simpa only [star_mul, hT.star_eq, hP.star_eq] using congrArg star hTP
  have hBQP : B * (Q * P) = Q * P := by
    change E.P V * (E.P U * E.P (Ioi 1)) = E.P U * E.P (Ioi 1)
    rw [← E.inter _ _ measurableSet_Ico measurableSet_Ioi,
      ← E.inter _ _ measurableSet_Icc (measurableSet_Ico.inter measurableSet_Ioi)]
    congr 1
    ext t
    constructor
    · exact And.right
    · intro ht
      exact ⟨⟨ht.2.le, ht.1.2.le⟩, ht⟩
  change B * (Q * T * Q) = Q * T * Q
  calc
    _ = B * (Q * (P * T) * Q) := by rw [hPT]
    _ = (B * (Q * P)) * T * Q := by simp only [mul_assoc]
    _ = _ := by rw [hBQP, mul_assoc Q P T, hPT]

theorem einsteinGenerator_compressedSeparated {c : Constants} (x : Realized c)
    (W : Windows) (start cap : ℝ) (first i m N : ℕ) (L : ℕ → ℝ) (hL : ∀ j, 0 < L j)
    (hLate : ∀ d ≥ first, Late c W d)
    (hWidth : ∀ d ≥ first, 7 * c.hbar * width (W.stage ((2 : ℝ)^d)) ≤ (2 : ℝ)^d)
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hsep : ∀ a ∈ U, ∀ b ∈ V, 1 < |b-a|) (v w : x.H.E) :
    let E := x.F.energy
    let Q := E.P (Ico 0 (N : ℝ))
    let A := Q * generator (dyad x W start cap first (einsteinTable c L hL)) i m * Q
    ⟪E.P V w, A (E.P U v)⟫_ℂ = 0 := by
  intro E Q A
  let R := Ico (0 : ℝ) (N : ℝ)
  have hR : MeasurableSet R := measurableSet_Ico
  have hQ : Q.adjoint = Q := E.symm _ hR
  have hProj (S : Set ℝ) (hS : MeasurableSet S) (z : x.H.E) :
      Q (E.P S z) = E.P (R ∩ S) z := by
    rw [← mul_apply_eq_comp, ← E.inter R S hR hS]
  simp only [A, mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_left Q, hQ, hProj U hU, hProj V hV]
  exact einsteinGenerator_energy_separated x W start cap first i m L hL hLate hWidth
    (hR.inter hU) (hR.inter hV) (fun a ha b hb => hsep a ha.2 b hb.2) v w

private theorem calibration_projected_pair_le {H : Hilbert} (E : Spectrum H) (N : ℕ) (u : H.E) :
    let Q := E.P (Ico 0 (N : ℝ))
    let D := E.bounded (responseCalibrationRowEnergySymbol N)
    (⟪Q u,D (Q u)⟫_ℂ).re ≤ ‖u‖ * ‖D u‖ := by
  intro Q D
  have hCut : Q (D u) = D (Q u) :=
    wickVertexDyadic_event_multiplier E measurableSet_Ico
      (responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg N)) u
  rw [← hCut]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul ((fromSpectral E).toEvents.contract measurableSet_Ico u)
      ((fromSpectral E).toEvents.contract measurableSet_Ico (D u)) (norm_nonneg _) (norm_nonneg _)))

/-- The bounded operators and uniform inputs for the integer commutator
on the registered motion. -/
theorem einsteinGenerator_registeredCompressed {c : Constants} (x : Realized c)
    (W : Windows) (start cap : ℝ) (first i m N : ℕ) (L : ℕ → ℝ) (hL : ∀ j, 0 < L j)
    (hLate : ∀ d ≥ first, Late c W d)
    (hWidth : ∀ d ≥ first, 7 * c.hbar * width (W.stage ((2 : ℝ)^d)) ≤ (2 : ℝ)^d)
    {C : ℝ} (hC : 0 ≤ C)
    (hPrice : ∀ u : x.H.E,
      let E := x.F.energy
      let Q := E.P (Ico 0 (N : ℝ))
      let D := E.bounded (responseCalibrationRowEnergySymbol N)
      let A := Q * generator (dyad x W start cap first (einsteinTable c L hL)) i m * Q
      ‖⟪u,(D * A - A * D) u⟫_ℂ‖ ≤ C * (⟪Q u,D (Q u)⟫_ℂ).re) :
    let E := x.F.energy
    let Q := E.P (Ico 0 (N : ℝ))
    let D := E.bounded (responseCalibrationRowEnergySymbol N)
    let A := Q * generator (dyad x W start cap first (einsteinTable c L hL)) i m * Q
    IsSelfAdjoint A ∧ E.P (Icc 1 (N : ℝ)) * A = A ∧
      (∀ (U V : Set ℝ), MeasurableSet U → MeasurableSet V →
        (∀ a ∈ U, ∀ b ∈ V, 1 < |b-a|) → ∀ v w : x.H.E,
          ⟪E.P V w,A (E.P U v)⟫_ℂ = 0) ∧
      ∀ u : x.H.E, ‖⟪u,(D * A - A * D) u⟫_ℂ‖ ≤ C * (‖u‖ * ‖D u‖) := by
  intro E Q D A
  obtain ⟨hSelf, hFloor⟩ := einsteinGenerator_compressedSupport x W start cap first i m N L hL hLate
  refine ⟨hSelf, hFloor, fun U V hU hV hsep =>
    einsteinGenerator_compressedSeparated x W start cap first i m N L hL hLate hWidth hU hV hsep,
    fun u => (hPrice u).trans (mul_le_mul_of_nonneg_left (calibration_projected_pair_le E N u) hC)⟩

end QG.Scalar.Scattering.ParticleCalibration
