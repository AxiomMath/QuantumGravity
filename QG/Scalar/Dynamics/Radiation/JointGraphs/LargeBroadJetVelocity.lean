import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftSpeed
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

/-! The rescaled unprofiled middle velocity as a weighted jet coefficient. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The scaled middle velocity, extended by zero outside its admissible inputs. -/
def broadJetVelocity {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (I : Finset ℕ) (l : ℝ) (u : Amp) : Amp := by
  classical
  exact if hl : 1 ≤ l then
    if hu : Amplitude u then l⁻¹ • middleSpeed C w I hl hu else 0
  else 0

theorem broad_jet_velocity_eq {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (I : Finset ℕ) {l : ℝ} (hl : 1 ≤ l)
    {u : Amp} (hu : Amplitude u) :
    broadJetVelocity C w I l u = l⁻¹ • middleSpeed C w I hl hu := by
  rw [broadJetVelocity, dite_eq_left hl, dite_eq_left hu]

/-- The velocity coefficient has one-eighth stage growth in every fixed label norm. -/
theorem broad_jet_velocity {c : Constants} {N j₀ : ℕ} {W : Windows} {L : ℕ → ℝ}
    {w : SplittingWindows N c} (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (hL : Tendsto L atTop atTop) (I : ℕ → Finset ℕ) {u : Amp} (hu : Annular u) :
    MiddleInput (fun n => (1 + (W.stage ((L n)^5) : ℝ))^(1/8 : ℝ))
      (fun n => broadJetVelocity C w (I n) (L n) u) := by
  have hValid (n : ℕ) :
      Amplitude (broadJetVelocity C w (I n) (L n) u) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (broadJetVelocity C w (I n) (L n) u)) := by
    by_cases hl : 1 ≤ L n
    · rw [broad_jet_velocity_eq C w (I n) hl hu.1]
      have h := middle_support C w (I n) hl hu.1
      refine ⟨line_valid h.1 _, fun m => ?_⟩
      rw [weightAmp_real_smul]
      exact line_valid (h.2.1 m) _
    · rw [broadJetVelocity, dite_eq_right hl]
      refine ⟨zero_amplitude, fun m => ?_⟩
      have hZero : weightAmp (labelWeight m) (0 : Amp) = 0 := by
        funext k
        exact smul_zero _
      rw [hZero]
      exact zero_amplitude
  refine ⟨fun n => (hValid n).1, fun n m => (hValid n).2 m, ?_⟩
  intro m
  let K := normAmp (weightAmp (labelWeight m) u) * normAmp (weightAmp (labelWeight 2) u)
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually (broad_soft_speed_polar C hw m)]
    with n hl hPolar
  let S := (1 + (W.stage ((L n)^5) : ℝ))^(1/8 : ℝ)
  have hl₀ := zero_lt_one.trans_le hl
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hSpeed := middle_speed_price C w (I n) hl m (mul_nonneg hl₀.le hS) (hPolar (I n) hl)
    hu.1 (response_annular_label_weight hu m) (response_annular_label_weight hu 2)
  rw [broad_jet_velocity_eq C w (I n) hl hu.1, weightAmp_real_smul,
    normAmp_real_smul _ ((middle_support C w (I n) hl hu.1).2.1 m),
    abs_of_nonneg (inv_nonneg.mpr hl₀.le)]
  calc
    _ ≤ (L n)⁻¹ * (L n * S * normAmp (weightAmp (labelWeight m) u) *
        normAmp (weightAmp (labelWeight 2) u)) :=
      mul_le_mul_of_nonneg_left hSpeed (inv_nonneg.mpr hl₀.le)
    _ = ((L n)⁻¹ * L n) * (K * S) := by dsimp only [K]; ring
    _ = _ := by rw [inv_mul_cancel₀ hl₀.ne', one_mul]

end QG.Scalar.Dynamics.Radiation
