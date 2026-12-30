import QG.Scalar.Dynamics.Radiation.Shares.BroadShareCost
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSharePolar
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJetPartition

/-! The profiled middle velocity in fixed weighted label norms. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The shared cutoff multiplies the stage cost of the retained cubic velocity. -/
theorem broad_share_velocity {c : Constants} {N j₀ : ℕ} {W : Windows}
    {L b : ℕ → ℝ} {w : SplittingWindows N c} (C : WickVertexCubeFamily N)
    (hw : Scheduled W j₀ w) (hW : TrialOnsets W) (δ a : ℝ) (hL : Tendsto L atTop atTop)
    (z : Bool) {u : Amp} (hu : Annular u) :
    MiddleInput (broadShareCost W δ a L b)
      (fun n => broadShare W δ a (L n) (b n) •
        broadJetVelocity C w (broadJetIndices w.d z (L n)) (L n) u) := by
  let I (n : ℕ) := broadJetIndices w.d z (L n)
  let v (n : ℕ) := broadJetVelocity C w (I n) (L n) u
  let q (n : ℕ) := broadShare W δ a (L n) (b n)
  have hv := broad_jet_velocity C hw hL I hu
  change MiddleInput (broadShareCost W δ a L b) (fun n => q n • v n)
  refine ⟨fun n => line_valid (hv.valid n) _, ?_, ?_⟩
  · intro n m
    rw [weightAmp_real_smul]
    exact line_valid (hv.weighted n m) _
  intro m
  let K := normAmp (weightAmp (labelWeight m) u) * normAmp (weightAmp (labelWeight 2) u)
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually (broad_share_polar C hw hW m)]
    with n hl hPolar
  let S := (broadShareStage W (L n))^(1/128:ℝ)
  have hl₀ := zero_lt_one.trans_le hl
  have hS : 0 ≤ S := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hBand (i : ℕ) (hi : i ∈ I n) : (L n)^(98/100:ℝ) ≤ r (w.d+i) ∧
      r (w.d+i) ≤ (L n)^32 := ((broad_jet_indices w.d z hl i).mp hi).2
  have hSpeed := middle_speed_price C w (I n) hl m (mul_nonneg hl₀.le hS)
    (hPolar (I n) hBand hl) hu.1 (response_annular_label_weight hu m)
    (response_annular_label_weight hu 2)
  have hRescale : normAmp (weightAmp (labelWeight m) (v n)) ≤ K*S := by
    change normAmp (weightAmp (labelWeight m) (broadJetVelocity C w (I n) (L n) u)) ≤ _
    rw [broad_jet_velocity_eq C w (I n) hl hu.1, weightAmp_real_smul,
      normAmp_real_smul _ ((middle_support C w (I n) hl hu.1).2.1 m),
      abs_of_nonneg (inv_nonneg.mpr hl₀.le)]
    calc
      _ ≤ (L n)⁻¹ * (L n * S * normAmp (weightAmp (labelWeight m) u) *
          normAmp (weightAmp (labelWeight 2) u)) :=
        mul_le_mul_of_nonneg_left hSpeed (inv_nonneg.mpr hl₀.le)
      _ = ((L n)⁻¹ * L n) * (K*S) := by dsimp only [K]; ring
      _ = _ := by rw [inv_mul_cancel₀ hl₀.ne', one_mul]
  have hq : 0 ≤ q n := (broad_share_unit W δ a (L n) (b n)).1
  rw [weightAmp_real_smul, normAmp_real_smul _ (hv.weighted n m), abs_of_nonneg hq]
  calc
    _ ≤ q n * (K*S) := mul_le_mul_of_nonneg_left hRescale hq
    _ = K * (q n*S) := by ring
    _ ≤ K * (1 + q n*S) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK
    _ = _ := rfl

end QG.Scalar.Dynamics.Radiation
