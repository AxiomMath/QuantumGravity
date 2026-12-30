import QG.Scalar.Fields.Newton.Readings.HighPhaseLegs
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeTruncation

/-! One incoming frequency cutoff for the activation and the dilated center mass. -/

noncomputable section

open MeasureTheory Metric Set

namespace QG.Scalar.Fields

open ScalarModel Geometry.Dirichlet Scattering QG.Scalar.Laboratory Canonical.CellRegion Canonical.RadialDelay
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private norm_le_of_omega_le from QG.Scalar.Fields.Newton.Activation.HighReadingSupport
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private cutoff_dilatedEnergy_cutoff from QG.Scalar.Laboratory.Newton.Flow.NewtonDilationTruncation
open private realMultiplier_physical pair_weight_move from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private intensity localDensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem activation_frequency_bound (c : Constants) (F : Profiles) {j : ℕ} (hj : 3 ≤ j)
    (r : ℝ) (p : Fin 7) {k : Space3}
    (hk : newtonActivationLeg c F j r (trialPrimeTheta j) p k ≠ 0) :
    omega c r k ≤ max (j : ℝ) (2 * bandScale j ^ 16) := by
  let C := max (j : ℝ) (2 * bandScale j ^ 16)
  by_contra! hLarge
  have hTheta : theta F j (omega c r k) = 0 := by
    by_contra hn
    have hUpper := (trialTheta_support F hj
      (subset_tsupport _ (Function.mem_support.mpr hn))).2
    have hBound : bandScale j ^ 16 ≤ C :=
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans
        (le_max_right ..)
    exact hLarge.not_ge (hUpper.trans hBound)
  have hLambda : F.lambda j (omega c r k) = 0 := by
    by_contra hn
    exact hLarge.not_ge ((F.lambdaSupport j hj
      (subset_tsupport _ (Function.mem_support.mpr hn))).2.le.trans (le_max_left ..))
  have hPrime : trialPrimeTheta j (omega c r k) = 0 := by
    by_contra hn
    exact hLarge.not_ge ((trialPrimeTheta_support j
      (subset_tsupport _ (Function.mem_support.mpr hn))).2.le.trans (le_max_right ..))
  apply hk
  fin_cases p <;> simp [newtonActivationLeg, hTheta, hLambda, hPrime]

/-- The exact reading only uses the ball containing its pulled support. -/
private theorem strong_reading_cut {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {N : ℕ} (hN : ∀ k, w (L⁻¹ • k) ≠ 0 → ‖k‖ < (N : ℝ))
    {y : Amp} (hy : X 2 y) :
    newtonStrongReading hL hr hκ hw hW (newtonCut N (trialStrongPoint hy)) =
      newtonStrongReading hL hr hκ hw hW (trialStrongPoint hy) := by
  rw [newtonCut_apply]
  simp only [newtonStrongReading, newtonEnergyMultiplier, realMultiplier_physical,
    trialWeakPhasePair_physical, pair_weight_move, window_weight_pair]
  apply congrArg (fun v : ℝ => (2 : ℝ)⁻¹ * (2 * v))
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  by_cases hk : w (L⁻¹ • k) = 0
  · simp only [newtonEnergyReadingSymbol, newtonPulledWeight, hk, zero_div, mul_zero, zero_mul]
  · have hBall : k ∈ ball (0 : Space3) (N : ℝ) := mem_ball_zero_iff.mpr (hN k hk)
    simp only [ScalarModel.sq, energyCutoff, Set.indicator_of_mem hBall]

/-- A single incoming cutoff, chosen from the constants, stage and upper
dilation bound, preserves all activation readings and the center mass.
The center mass identity is uniform in width, Taylor degree and bias. -/
theorem high_angular_cut (c : Constants) (j : ℕ) (hj : 3 ≤ j) (S : ℝ) (hS : 0 < S) :
    ∃ N : ℕ, (1 ≤ N ∧ 2 * c.length * ((j:ℝ) + Real.exp ((j:ℝ)^4)) ≤ N) ∧
      ∀ {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ),
      d.windows.stage (scale i) = j → ∀ {L : ℝ} (hL : 0 < L), L / scale i ≤ S →
      let T := newtonPhaseDilation (div_pos hL (show 0 < scale i by unfold scale; positivity))
      ∀ z : ↥freeSpace,
        (∀ p, highPhaseActivation d F i hL p (newtonCut N z) =
          highPhaseActivation d F i hL p z) ∧
        ∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (β : ℝ) (n : ℕ),
          let Z := newtonEdgeOperators c F j hj (q := 1) le_rfl ℓ hℓ
          trialEinsteinCenterMass Z c n β (T (newtonCut N z)) =
            trialEinsteinCenterMass Z c n β (T z) := by
  let C := max (j : ℝ) (2 * bandScale j ^ 16)
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  obtain ⟨K, hK⟩ := exists_nat_gt (C / c.length)
  have hEdge : 2 * bandScale j ^ 16 / c.length < (K : ℝ) :=
    (div_le_div_of_nonneg_right (le_max_right ..) hLength.le).trans_lt hK
  obtain ⟨N, hMax⟩ := exists_nat_gt (max (1 + S * (K : ℝ))
    (2 * c.length * ((j:ℝ) + Real.exp ((j:ℝ)^4))))
  obtain ⟨hN,hLow⟩ := max_lt_iff.mp hMax
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) :=
    (le_add_of_nonneg_right (mul_nonneg hS.le (Nat.cast_nonneg K))).trans hN.le
  refine ⟨N, ⟨by exact_mod_cast hN₁,hLow.le⟩, ?_⟩
  intro M d F i hi L hL hLS T z
  let s := L / scale i
  have hr : 0 < scale i := by unfold scale; positivity
  have hs : 0 < s := div_pos hL hr
  have hIncoming : s * (K : ℝ) ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hLS (Nat.cast_nonneg K)).trans ((le_add_of_nonneg_left zero_le_one).trans hN.le)
  obtain ⟨y, hy, hyz⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext hyz : trialStrongPoint hy = z)]
  constructor
  · intro p
    unfold highPhaseActivation
    refine strong_reading_cut _ _ _ _ _ (fun k hk => ?_) hy
    change newtonActivationLeg c F (d.windows.stage (scale i)) (scale i)
      (trialPrimeTheta (d.windows.stage (scale i))) p (L⁻¹ • k) ≠ 0 at hk
    rw [hi] at hk
    have hLab := norm_le_of_omega_le c hr (activation_frequency_bound c F hj (scale i) p hk)
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le] at hLab
    calc
      ‖k‖ ≤ L * (C / (scale i * c.length)) := (inv_mul_le_iff₀ hL).mp hLab
      _ = s * (C / c.length) := by unfold s; field_simp
      _ < s * (K : ℝ) := mul_lt_mul_of_pos_left hK hs
      _ ≤ N := hIncoming
  · intro ℓ hℓ β n Z
    change trialEinsteinCenterMass Z c n β
        (newtonPhaseDilation hs (newtonCut N (trialStrongPoint hy))) =
      trialEinsteinCenterMass Z c n β (newtonPhaseDilation hs (trialStrongPoint hy))
    rw [newtonCut_apply, newtonPhaseDilation_apply, newtonPhaseDilation_apply]
    let hCut := (dilatedEnergy_X_of_pos hs (cutoff_order_bound N hy).1).1
    let hFull := (dilatedEnergy_X_of_pos hs hy).1
    have hEq : trialStrongPoint (cutoff_order_bound K hCut).1 =
        trialStrongPoint (cutoff_order_bound K hFull).1 :=
      Subtype.ext (congrArg (coordinates 2) (cutoff_dilatedEnergy_cutoff hs hIncoming y))
    have hMass {a : Amp} (ha : X 2 a) :
        trialEinsteinCenterMass Z c n β (trialStrongPoint (cutoff_order_bound K ha).1) =
          trialEinsteinCenterMass Z c n β (trialStrongPoint ha) := by
      unfold trialEinsteinCenterMass
      apply integral_congr_ae
      refine ae_of_all _ fun b => ?_
      obtain ⟨hWave, hLocal⟩ :=
        newton_edge_operator_truncation c F j hj (q := 1) le_rfl hℓ hEdge ha b
      simp only [trialEinsteinCenterIntegrand, intensity, localDensity, Z, hWave, hLocal]
    exact (hMass hCut).symm.trans
      ((congrArg (trialEinsteinCenterMass Z c n β) hEq).trans (hMass hFull))

end QG.Scalar.Fields
