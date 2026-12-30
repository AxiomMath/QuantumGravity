import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreeExpansion
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJetVelocity

/-! Weighted stage bounds for the quadratic velocity at a smooth linear label. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The middle velocity has the same cost in every fixed label norm for a
linear direction in the domain of all the label weights. -/
theorem response_entry_velocity {c : Constants} {N j₀ : ℕ} {W : Windows} {L : ℕ → ℝ}
    {w : SplittingWindows N c} (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    (hL : Tendsto L atTop atTop) (I : ℕ → Finset ℕ) {u : Amp}
    (hu : Amplitude u ∧ ∀ m, Amplitude (weightAmp (labelWeight m) u)) :
    MiddleInput (broadJetCost W L) (fun n => broadJetVelocity C w (I n) (L n) u) := by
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
  let S := broadJetCost W L n
  have hl₀ := zero_lt_one.trans_le hl
  have hS : 0 ≤ S := zero_le_one.trans (broad_jet_cost W L n)
  have hSpeed := middle_speed_price C w (I n) hl m (mul_nonneg hl₀.le hS) (hPolar (I n) hl)
    hu.1 (hu.2 m) (hu.2 2)
  rw [broad_jet_velocity_eq C w (I n) hl hu.1, weightAmp_real_smul,
    normAmp_real_smul _ ((middle_support C w (I n) hl hu.1).2.1 m),
    abs_of_nonneg (inv_nonneg.mpr hl₀.le)]
  calc
    _ ≤ (L n)⁻¹ * (L n * S * normAmp (weightAmp (labelWeight m) u) *
        normAmp (weightAmp (labelWeight 2) u)) :=
      mul_le_mul_of_nonneg_left hSpeed (inv_nonneg.mpr hl₀.le)
    _ = ((L n)⁻¹ * L n) * (K * S) := by dsimp only [K]; ring
    _ = _ := by rw [inv_mul_cancel₀ hl₀.ne', one_mul]

end QG.Scalar.Fields
