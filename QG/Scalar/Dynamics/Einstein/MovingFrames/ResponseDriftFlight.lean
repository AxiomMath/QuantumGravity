import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreeExpansion
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadDriftLipschitz
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

/-! Uniform energy-coordinate control of the shear contribution to the flight difference. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub normAmp_sub_le_add)
open QG.Scalar.Laboratory (newton_energy_label newton_lower_label)
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private normAmp_add_bound weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private closingJet_flight_sub from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

set_option autoImplicit false

/-- Both drift evaluations contribute the same weighted estimate, since
free flight is an isometry in each label norm. -/
theorem response_drift_flight_bound {c : Constants} (A : Shear c) (T : ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {x y : Amp},
      Amplitude x → Amplitude y →
      (∀ i, Amplitude (weightAmp (labelWeight i) x)) →
      (∀ i, Amplitude (weightAmp (labelWeight i) y)) →
      let F := fun u => toEnergy c (freeFlight T (broadFreeDrift A l u) -
        broadFreeDrift A l (freeFlight T u))
      let N := fun u => normAmp (weightAmp (labelWeight 4) u)
      X 0 (F x) ∧ ‖coordinates 0 (F x) - coordinates 0 (F y)‖ ≤ K * (N x + N y) * N (x-y) := by
  obtain ⟨C, hC, hLip⟩ := broad_drift_lipschitz A 1
  obtain ⟨_, _, hDrift⟩ := kick_drift_weight A 1
  refine ⟨2 * Real.sqrt c.hbar * C, by positivity, ?_⟩
  intro l hl x y hx hy hwx hwy F N
  let d := broadFreeDrift A l
  let G (u : Amp) := freeFlight T (d u) - d (freeFlight T u)
  let M (u : Amp) := normAmp (weightAmp (labelWeight 3) u)
  let W := weightAmp (labelWeight 1)
  have hl₀ := zero_lt_one.trans_le hl
  have hdEq (u : Amp) : d u = responseLargeKickCenterLabel A hl₀ u - u := by
    have hScale (s : ℝ) (hs : 0 < s) (hsl : s = l) :
        responseLargeKickCenterLabel A hs u = responseLargeKickCenterLabel A hl₀ u := by
      subst s
      rfl
    exact congrArg (· - u) (hScale (max 1 l) (zero_lt_one.trans_le (le_max_left 1 l)) (max_eq_right hl))
  have hFlightW {i : ℕ} {u : Amp} (hu : Amplitude (weightAmp (labelWeight i) u)) :
      Amplitude (weightAmp (labelWeight i) (freeFlight T u)) := by
    rw [softBall_weight_flight]
    exact freeFlight_valid T hu
  have hFlightM (u : Amp) : M (freeFlight T u) = M u := by
    simp only [M, softBall_weight_flight, normAmp_flight]
  have hdValid {u : Amp} (hu : Amplitude u) (huW : Amplitude (weightAmp (labelWeight 3) u)) :
      Amplitude (d u) ∧ Amplitude (W (d u)) := by
    rw [hdEq]
    have h := hDrift hl₀ hu huW
    exact ⟨h.1, h.2.1⟩
  have hxD := hdValid hx (hwx 3)
  have hyD := hdValid hy (hwy 3)
  have hxDF := hdValid (freeFlight_valid T hx) (hFlightW (hwx 3))
  have hyDF := hdValid (freeFlight_valid T hy) (hFlightW (hwy 3))
  have hGValid {u : Amp} (hu : Amplitude (d u) ∧ Amplitude (W (d u)))
      (huF : Amplitude (d (freeFlight T u)) ∧ Amplitude (W (d (freeFlight T u)))) :
      Amplitude (G u) ∧ Amplitude (W (G u)) := by
    refine ⟨amplitude_sub (freeFlight_valid T hu.1) huF.1, ?_⟩
    dsimp only [W, G]
    rw [weightAmp_sub]
    exact amplitude_sub (hFlightW hu.2) huF.2
  have hxG := hGValid hxD hxDF
  have hyG := hGValid hyD hyDF
  have hxE : X 0 (F x) := (newton_energy_label c 0 hxG.1 hxG.2).1
  have hyE : X 0 (F y) := (newton_energy_label c 0 hyG.1 hyG.2).1
  have hDiffW : Amplitude (W (G x - G y)) := by
    dsimp only [W]
    rw [weightAmp_sub]
    exact amplitude_sub hxG.2 hyG.2
  have hDiffE := newton_energy_label c 0 (amplitude_sub hxG.1 hyG.1) hDiffW
  have hSubE : toEnergy c (G x - G y) = F x - F y := by
    funext k
    exact smul_sub _ _ _
  have hLipM {u v : Amp} (hu : Amplitude u) (hv : Amplitude v)
      (huW : ∀ i, Amplitude (weightAmp (labelWeight i) u))
      (hvW : ∀ i, Amplitude (weightAmp (labelWeight i) v)) :
      normAmp (W (d u - d v)) ≤ C * (M u + M v) * M (u-v) := by
    have hSum : M (u+v) ≤ M u + M v := by
      dsimp only [M]
      rw [weighted_amp_add]
      exact normAmp_add_bound (huW 3) (hvW 3)
    calc
      _ ≤ C * M (u+v) * M (u-v) := by
        rw [hdEq, hdEq]
        exact hLip hl₀ hu hv huW hvW
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hC) (Real.sqrt_nonneg _)
  let p := d x - d y
  let q := d (freeFlight T x) - d (freeFlight T y)
  have hpW : Amplitude (W p) := by
    dsimp only [W, p]
    rw [weightAmp_sub]
    exact amplitude_sub hxD.2 hyD.2
  have hqW : Amplitude (W q) := by
    dsimp only [W, q]
    rw [weightAmp_sub]
    exact amplitude_sub hxDF.2 hyDF.2
  have hpBound : normAmp (W p) ≤ C * (M x + M y) * M (x-y) := hLipM hx hy hwx hwy
  have hqBound : normAmp (W q) ≤ C * (M x + M y) * M (x-y) := by
    have h := hLipM (freeFlight_valid T hx) (freeFlight_valid T hy)
      (fun i => hFlightW (hwx i)) (fun i => hFlightW (hwy i))
    simpa only [q, ← closingJet_flight_sub, hFlightM] using h
  have hMono {u : Amp} (hu : Amplitude u) (huW : Amplitude (weightAmp (labelWeight 4) u)) :
      M u ≤ N u := (newton_lower_label (by decide : (3 : ℕ) ≤ 4) hu huW).2
  have hSubW : Amplitude (weightAmp (labelWeight 4) (x-y)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hwx 4) (hwy 4)
  have hDom : C * (M x + M y) * M (x-y) ≤ C * (N x + N y) * N (x-y) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hMono hx (hwx 4)) (hMono hy (hwy 4))) hC)
      (hMono (amplitude_sub hx hy) hSubW) (Real.sqrt_nonneg _)
      (mul_nonneg hC (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hSplit : G x - G y = freeFlight T p - q := by
    dsimp only [G, p, q]
    rw [closingJet_flight_sub]
    abel
  have hNorm : normAmp (W (G x - G y)) ≤ 2 * (C * (N x + N y) * N (x-y)) := by
    rw [hSplit]
    dsimp only [W]
    rw [weightAmp_sub, softBall_weight_flight, two_mul]
    refine (normAmp_sub_le_add (freeFlight_valid T hpW) hqW).trans (add_le_add ?_ (hqBound.trans hDom))
    rw [normAmp_flight]
    exact hpBound.trans hDom
  refine ⟨hxE, ?_⟩
  rw [← coordinates_sub hxE hyE, ← hSubE]
  calc
    _ ≤ xNorm 0 (toEnergy c (G x - G y)) := coordinates_norm_le_xNorm hDiffE.1
    _ ≤ Real.sqrt c.hbar * normAmp (W (G x - G y)) := hDiffE.2
    _ ≤ Real.sqrt c.hbar * (2 * (C * (N x + N y) * N (x-y))) :=
      mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)
    _ = _ := by ring

end QG.Scalar.Fields
