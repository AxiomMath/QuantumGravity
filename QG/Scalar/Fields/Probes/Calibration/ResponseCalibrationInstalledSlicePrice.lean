import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledFiniteRow
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationSelectedCommutator

/-! Transfer the fixed-shift estimate to the literal installed Einstein slice. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition FittedTaylorWickSymmetry Canonical.RadialDelay
  Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-- The literal slice commutator, including its selected-list scalar and
its exterior factor (r), obeys the original endpoint price on any
finite sharp decomposition of the two gated slice endpoints. -/
theorem einsteinKernel_gatedSlice_originalAnnular_le
    (c : Constants) {L₀ H₀ : ℝ} (hL₀ : 0 < L₀) (hH₀ : 0 ≤ H₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {j : ℕ} (B : Assignment j) (L : ℝ) (σ : Equiv.Perm (Fin 3))
      (hL : 0 < L) (e : {e // e ∈ terms c B}),
      L₀ ≤ radius (B.2.2 (σ 0)) → 2 * radius (B.2.2 (σ 0)) ≤ H₀ →
      L₀ ≤ radius (B.2.2 (σ 1)) → 2 * radius (B.2.2 (σ 1)) ≤ H₀ → radius (B.2.2 (σ 2)) ≤ H₀ →
      ∀ (η M : ℝ), 0 < η → 1 ≤ M →
      ∀ {I : ℝ → Type*}, (∀ a, HilbertBasis (I a) ℂ
        (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))) →
      ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (d : ℕ), r₀ ≤ (2 : ℝ)^d →
        ∀ (x : Realized c) (W : Windows) (start cap D : ℝ), 0 ≤ D →
        ∀ (s q : ℕ) (v w : x.H.E)
          (A : Finset (Index j → ℕ)) (u t : (Index j → ℕ) → x.H.E),
        let r := (2 : ℝ)^d
        let S := fockCoordinates x.F
        let ε := e.val.1
        let G := gated x W start cap d
        let C (p : ℕ) := trialAnnularProjection x.F (unitBand_measurable j) (s+(p+2)) q
        let E := x.F.energy.bounded (responseCalibrationRowEnergySymbol D)
        let P := x.F.energy.P (Icc 0 D)
        (∑ n ∈ A, u n) = C (Fintype.card (TrialPositiveSlots ε)) (G v) →
        (∑ n ∈ A, t n) = C (Fintype.card (TrialNegativeSlots ε)) (G w) →
        (∀ n ∈ A, responseCalibrationSharp S n (u n)) →
        (∀ n ∈ A, responseCalibrationSharp S n (t n)) →
        (∀ n ∈ A, ∀ a, ((n a + 5 : ℕ) : ℝ) ≤ (M*r)^2) →
        ‖((r^2 : ℝ) : ℂ) *
          (⟪G (P (E w)), (einsteinKernel c B hL e).slice x d (s,q) (G (P v))⟫_ℂ -
            ⟪G (P w), (einsteinKernel c B hL e).slice x d (s,q) (G (P (E v)))⟫_ℂ)‖ ≤
          responseCalibrationSelectedWeight c B e * r * ∑ n ∈ A, (K * (1 + radius B.1 + radius B.2.1) *
            responseCalibrationOriginalRowMain B (σ 2) r n + η) * (‖u n‖^2 + ‖t n‖^2) := by
  classical
  obtain ⟨K, hK, hUse⟩ := installedPositionRow_signed_fixedShift_sum c hL₀ hH₀
  refine ⟨K, hK, ?_⟩
  intro j B L σ hL e h₀ h₀H h₁ h₁H h₂H η M hη hM I basis
  obtain ⟨r₀, hR₀, hSum⟩ := hUse B e.val.1 L σ hL h₀ h₀H h₁ h₁H h₂H η M hη hM basis
  refine ⟨r₀, hR₀, ?_⟩
  intro d hR x W start cap D hD s q v w A u t r S ε G C E P hu ht huc htc hCap
  have hr : 0 < r := zero_lt_one.trans_le (hR₀.trans hR)
  have hComm := einsteinKernel_gatedSlice_selectedCommutator
    B hL e x W start cap hD d
  obtain ⟨_, hRow⟩ := installedPolarizedKernel_positionRowBounds S c B L r D ε (s+q) hL hr
  have hEndpoint := hComm s q hRow v w
  dsimp only at hEndpoint
  rw [hEndpoint]
  let ω := responseCalibrationInstalledSlots ε
  let F (p : ResponseCalibrationSevenSlots) :=
    responseCalibrationPositionRow (m := s+q) S c r D ω
      (installedPolarizedKernel c B L r ε) (some p)
  have hMark (p : ResponseCalibrationSevenSlots) :
      responseCalibrationPolarizedRow (m := s+q) S c j (dyadicCut 0).rho step (patch L) r
        (radius B.1) (radius B.2.1) D (unitBand j) (radius ∘ B.2.2) ω
        (responseCalibrationSevenMark (responseCalibrationRowSigns ω) p)
        (C (Fintype.card (TrialPositiveSlots ε)) (G v))
        (C (Fintype.card (TrialNegativeSlots ε)) (G w)) =
      ∑ z ∈ A ×ˢ A, F p (u z.1) (t z.2) := by
    rw [responseCalibration_polarizedRow_mark, ← hu, ← ht]
    exact installedPositionRow_sum_product c B L r D ε S (s+q) hL hr (some p) A u t
  have hID : (∑ p : ResponseCalibrationSevenSlots,
      responseCalibrationPolarizedRow (m := s+q) S c j (dyadicCut 0).rho step (patch L) r
        (radius B.1) (radius B.2.1) D (unitBand j) (radius ∘ B.2.2) ω
        (responseCalibrationSevenMark (responseCalibrationRowSigns ω) p)
        (C (Fintype.card (TrialPositiveSlots ε)) (G v))
        (C (Fintype.card (TrialNegativeSlots ε)) (G w))) =
      ∑ p : ResponseCalibrationSevenSlots, ∑ z ∈ A ×ˢ A, F p (u z.1) (t z.2) :=
    Finset.sum_congr rfl (fun p _ => hMark p)
  let a := responseCalibrationSelectedWeight c B e
  change ‖(a : ℂ) * (r : ℂ) * _‖ ≤ a * r * _
  rw [hID, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr]
  rw [abs_of_nonneg (responseCalibration_selectedWeight_nonneg c B e)]
  exact mul_le_mul_of_nonneg_left (hSum hR D S (s+q) A u t hCap huc htc)
    (mul_nonneg (responseCalibration_selectedWeight_nonneg c B e) hr.le)

end QG.Scalar.Scattering.ParticleCalibration
