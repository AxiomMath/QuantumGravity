import QG.Scalar.Fields.Flight.Corrections.FlightFrameRow
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogColumn

noncomputable section

open MeasureTheory
open scoped Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "Block" => Matrix Component Component Op

private theorem momentum_zero : flightFrameMomentumOp (fun _ : Space3 => (0:ℂ)) = 0 :=
  norm_le_zero_iff.mp ((flight_frame_momentum_op measurable_const (M := 0) (fun _ => by simp)).1)

theorem flight_frame_screen_sector {j : Component} (hj : j ≠ sc) :
    flightFrameScreenOp sc j = 0 ∧ flightFrameScreenOp j sc = 0 := by
  rcases j with ⟨i,j⟩ | ⟨⟩
  · exact ⟨momentum_zero, momentum_zero⟩
  · exact (hj rfl).elim

private theorem log_entry_sector (p : Function3) {j : Component} (hj : j ≠ sc) :
    flightFrameLogEntry p sc j = 0 := by
  classical
  have hP : flightFrameMomentumOp (fun k => screenCoordinate j k sc) = 0 :=
    (flight_frame_screen_sector hj).1
  simp only [flightFrameLogEntry, ite_eq_right (Ne.symm hj), hP,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, sub_zero]

private theorem log_blocks_sector (p q : Function3) (v : Doubled)
    (hv : ∀ b : Bool, v (b,sc) = 0) (b : Bool) :
    flightFrameLogBlocks p q v (b,sc) = 0 := by
  rw [flightFrameLogBlocks, flight_frame_blocks_apply]
  apply Finset.sum_eq_zero
  rintro ⟨a,j⟩ _
  by_cases hj : j = sc
  · subst j
    rw [hv, map_zero]
  · simp [flightFrameTangentBlocks, log_entry_sector p hj, log_entry_sector q hj]

private theorem exp_sector (B : JointOp)
    (hB : ∀ v : Doubled, (∀ b : Bool, v (b,sc) = 0) → ∀ b : Bool, B v (b,sc) = 0)
    (v : Doubled) (hv : ∀ b : Bool, v (b,sc) = 0) (b : Bool) :
    NormedSpace.exp B v (b,sc) = 0 := by
  have hPow (n : ℕ) (a : Bool) : (B ^ n) v (a,sc) = 0 := by
    induction n generalizing a with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hv a
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hB ((B ^ n) v) ih a
  let read : (Doubled) →L[ℂ] FourierLp := ContinuousLinearMap.proj (b,sc)
  have hSum := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL
    (ContinuousLinearMap.apply ℂ (Doubled) v)).mapL read
  have hZero : HasSum (fun _ : ℕ => (0 : FourierLp)) (NormedSpace.exp B v (b,sc)) := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, smul_apply, read,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, hPow, smul_zero] using hSum
  exact hZero.unique hasSum_zero

theorem flight_frame_log_sector (p q : Function3) (a s : Bool) {j : Component} (hj : j ≠ sc) :
    flightFrameRow (flightFrameLogColumn p q) a s sc j = 0 := by
  let B := flightFrameLogBlocks p q
  let S := flightFrameScreenOp
  let C : Block := Matrix.of fun i j => flightFrameBlock (flightFrameLogColumn p q s) (a,i) (false,j)
  have hNeg (v : Doubled) (hv : ∀ b : Bool, v (b,sc) = 0) (b : Bool) :
      (-B) v (b,sc) = 0 := by
    simp only [neg_apply, Pi.neg_apply, B, log_blocks_sector p q v hv b, neg_zero]
  have hColumn (m : Component) (hm : m ≠ sc) : C sc m = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change flightFrameBlock (flightFrameLogColumn p q s) (a,sc) (false,m) z = 0
    rw [flight_frame_block_apply]
    let v := flightFrameInject (false,m) z
    have hv (b : Bool) : v (b,sc) = 0 := by
      have hne : (b,sc) ≠ (false,m) := fun he => hm (congrArg Prod.snd he).symm
      change flightFrameInject (false,m) z (b,sc) = 0
      rw [flight_frame_inject_apply, ite_eq_right hne]
    have hMinus := exp_sector (-B) hNeg v hv a
    have hPlus := exp_sector B (log_blocks_sector p q) v hv a
    change ((2:ℂ)⁻¹ • (NormedSpace.exp (-B) + (if s then (-1:ℂ) else 1) • NormedSpace.exp B))
      v (a,sc) = 0
    simp only [smul_apply, add_apply, Pi.smul_apply, Pi.add_apply, hMinus, hPlus, smul_zero, add_zero]
  have hScreen (m : Component) (hm : m ≠ sc) : S sc m = 0 :=
    (flight_frame_screen_sector hm).1
  have hRight : (C * S) sc j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : m = sc
    · subst m
      rw [hScreen j hj, mul_zero]
    · rw [hColumn m hm, zero_mul]
  change (S * C * S) sc j = 0
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : m = sc
  · subst m
    rw [hRight, mul_zero]
  · rw [hScreen m hm, zero_mul]

end QG.Scalar.Fields
