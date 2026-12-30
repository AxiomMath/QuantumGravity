import QG.Scalar.Fields.Flight.Columns.FlightFrameColumn
import QG.Scalar.Fields.Flight.Columns.FlightFrameWordPrice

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

theorem FlightFrameColumn.price (h : FlightFrameColumn I K J n X) (hJ : FlightFrameReflection J)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {B : ℝ}, 0 ≤ B →
      (∀ j, FlightFrameMoment l p N (u j) B) → ‖X t u‖ ≤ C*B*(l⁻¹)^(2*n) := by
  classical
  obtain ⟨A, hA, hEq⟩ := h
  choose N C hC hPrice using fun q : Bool × Component => (hA q.1 q.2).price hI hK hKI 0
  let M := ∑ q, N q
  let S (s : Bool) := ∑ j, C (s, j)
  have hS (s : Bool) : 0 ≤ S s := Finset.sum_nonneg fun j _ => hC (s, j)
  refine ⟨M, S false + S true, add_nonneg (hS false) (hS true), ?_⟩
  intro t ht l hl p hp hp' u B hB hu
  have hOrder (q : Bool × Component) : N q ≤ M :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have hRow (s : Bool) :
      ‖∑ j, A s j t (u j)‖ ≤ S s * B * (l⁻¹)^(2*n) := by
    calc
      _ ≤ ∑ j, ‖A s j t (u j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, C (s, j) * B * (l⁻¹)^(2*n) :=
        Finset.sum_le_sum fun j _ =>
          (hPrice (s, j) t ht hl p hp hp' ((hu j).lower (hOrder (s, j)))).norm
      _ = _ := by simp only [S, Finset.sum_mul]
  rw [hEq t ht u]
  calc
    _ ≤ ‖∑ j, A false j t (u j)‖ + ‖J (∑ j, A true j t (u j))‖ := norm_add_le _ _
    _ ≤ S false * B * (l⁻¹)^(2*n) + S true * B * (l⁻¹)^(2*n) := by
      rw [hJ.2.2.2]
      exact add_le_add (hRow false) (hRow true)
    _ = _ := by simp only [add_mul]

theorem flight_frame_column_price {U : Out} {V : In} (hV : ∀ u, V (U u) = u)
    (hJ : FlightFrameReflection J)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {A : E → (Slots) → amplitudeSpace}
    (hA : ∀ i, FlightFrameColumn I K J n (fun t v => U (A t v) i)) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {B : ℝ}, 0 ≤ B →
      (∀ j, FlightFrameMoment l p N (u j) B) → ‖A t u‖ ≤ C*B*(l⁻¹)^(2*n) := by
  classical
  choose N C hC hPrice using fun i => (hA i).price hJ hI hK hKI
  let M := ∑ i, N i
  let S := ∑ i, C i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hC i
  refine ⟨M, ‖V‖ * S, mul_nonneg V.opNorm_nonneg hS, ?_⟩
  intro t ht l hl p hp hp' u B hB hu
  have hOrder (i : Component) : N i ≤ M :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hConst (i : Component) : C i ≤ S :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  have hInv : 0 ≤ l⁻¹ := inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 2).trans hl)
  have hPower := pow_nonneg hInv (2*n)
  have hSlots : ‖U (A t u)‖ ≤ S * B * (l⁻¹)^(2*n) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hS hB) hPower)).mpr ?_
    intro i
    exact (hPrice i t ht hl p hp hp' hB (fun j => (hu j).lower (hOrder i))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hConst i) hB) hPower)
  calc
    ‖A t u‖ = ‖V (U (A t u))‖ := congrArg norm (hV _).symm
    _ ≤ ‖V‖ * ‖U (A t u)‖ := V.le_opNorm _
    _ ≤ ‖V‖ * (S * B * (l⁻¹)^(2*n)) := mul_le_mul_of_nonneg_left hSlots V.opNorm_nonneg
    _ = _ := by simp only [mul_assoc]

end QG.Scalar.Fields
