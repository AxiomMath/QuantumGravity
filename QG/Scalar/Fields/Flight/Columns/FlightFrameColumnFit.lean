import QG.Scalar.Fields.Flight.Columns.FlightFrameColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameWordFit

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {n m : ℕ}

variable {J : Mate} {X Y : E → (Slots) → FourierLp}

theorem flight_frame_column_fit {U : Out} {V : In} (hV : ∀ u, V (U u) = u)
    (hJ : FlightFrameReflection J) (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {A : E → (Slots) → amplitudeSpace}
    (hA : ∀ i, FlightFrameColumn I K J n (fun t v => U (A t v) i)) (m : ℕ) :
    ∃ F : Bool → Component → Component → E → ℝ → Op,
      (∀ s i j, FlightFrameLeftForm I K (F s i j)) ∧
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {B : ℝ}, 0 ≤ B →
      (∀ j, FlightFrameMoment l p N (u j) B) →
      let v := fun s i => ∑ j, F s i j t l (u j)
      ‖A t u - V (fun i => v false i + J (v true i))‖ ≤ C*B*(l⁻¹)^m := by
  classical
  choose W hW hEq using hA
  choose F hF hApprox using fun q : Bool × Component × Component =>
    (hW q.2.1 q.1 q.2.2).fit hI hK hKI m
  choose N C hC hErr using hApprox
  let M := ∑ q, N q
  let R (s : Bool) (i : Component) := ∑ j, C (s, i, j)
  let D := ∑ i, (R false i + R true i)
  have hR (s : Bool) (i : Component) : 0 ≤ R s i := Finset.sum_nonneg fun j _ => hC (s, i, j)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => add_nonneg (hR false i) (hR true i)
  refine ⟨fun s i j => F (s, i, j), fun s i j => hF (s, i, j),
    M, ‖V‖ * D, mul_nonneg V.opNorm_nonneg hD, ?_⟩
  intro t ht l hl p hp hp' u B hB hu v
  have hOrder (q : Bool × Component × Component) : N q ≤ M :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have hBudget (i : Component) : R false i + R true i ≤ D :=
    Finset.single_le_sum (fun j _ => add_nonneg (hR false j) (hR true j)) (Finset.mem_univ i)
  have hInv : 0 ≤ l⁻¹ := inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 2).trans hl)
  have hPower := pow_nonneg hInv m
  have hRow (s : Bool) (i : Component) :
      ‖(∑ j, W i s j t (u j)) - v s i‖ ≤ R s i * B * (l⁻¹)^m := by
    dsimp only [v]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, ‖W i s j t (u j) - F (s, i, j) t l (u j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, C (s, i, j) * B * (l⁻¹)^m :=
        Finset.sum_le_sum fun j _ =>
          hErr (s, i, j) t ht hl p hp hp' ((hu j).lower (hOrder (s, i, j)))
      _ = _ := by simp only [R, Finset.sum_mul]
  let approx : Slots := fun i => v false i + J (v true i)
  have hSlots : ‖U (A t u) - approx‖ ≤ D * B * (l⁻¹)^m := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hD hB) hPower)).mpr ?_
    intro i
    have he : (U (A t u) - approx) i =
        ((∑ j, W i false j t (u j)) - v false i) +
          J ((∑ j, W i true j t (u j)) - v true i) := by
      change U (A t u) i - (v false i + J (v true i)) = _
      have hEval := hEq i t ht u
      dsimp only at hEval
      rw [hEval, map_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖(∑ j, W i false j t (u j)) - v false i‖ +
          ‖J ((∑ j, W i true j t (u j)) - v true i)‖ := norm_add_le _ _
      _ ≤ R false i * B * (l⁻¹)^m + R true i * B * (l⁻¹)^m := by
        rw [hJ.2.2.2]
        exact add_le_add (hRow false i) (hRow true i)
      _ = (R false i + R true i) * B * (l⁻¹)^m := by simp only [add_mul]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hBudget i) hB) hPower
  change ‖A t u - V approx‖ ≤ _
  rw [← hV (A t u), ← map_sub]
  calc
    _ ≤ ‖V‖ * ‖U (A t u) - approx‖ := V.le_opNorm _
    _ ≤ ‖V‖ * (D * B * (l⁻¹)^m) := mul_le_mul_of_nonneg_left hSlots V.opNorm_nonneg
    _ = _ := by simp only [mul_assoc]

end QG.Scalar.Fields
