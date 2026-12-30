import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpIntertwine
import QG.Scalar.Fields.Flight.Corrections.FlightFrameBlocks
import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximation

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


variable {ι : Type*} [Fintype ι]
local notation "Vec" => ι → FourierLp
local notation "Blocks" => ι → ι → Op


variable [DecidableEq ι] {E : Type*} {K : Set E}

theorem flight_frame_block_duhamel {A : E → Blocks}
    {V D : ι → E × ℝ → ℝ → Op} (j : ι) (m : ℕ)
    {C : ℝ} (hA : ∀ t ∈ K, ‖flightFrameBlocks (A t)‖ ≤ C)
    (hV : ∀ i, ∀ t ∈ K, ∀ l : ℝ, 2 ≤ l → ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun r : ℝ => V i (t,r) l) (D i (t,s) l) s)
    (h₀ : ∀ i, FlightFrameApproximation K m
      (fun _ _ => if i = j then ContinuousLinearMap.id ℂ FourierLp else 0)
      (fun t => V i (t,0)))
    (hD : ∀ i, FlightFrameApproximation (K ×ˢ Icc (0:ℝ) 1) m
      (fun t l => ∑ k, A t.1 i k ∘L V k t l) (D i)) (i : ι) :
    FlightFrameApproximation K m
      (fun t _ => flightFrameBlock (NormedSpace.exp (flightFrameBlocks (A t))) i j)
      (fun t => V i (t,1)) := by
  choose N₀ C₀ hC₀ hInit using h₀
  choose N₁ C₁ hC₁ hResidual using hD
  let N : ℕ := ∑ k, (N₀ k + N₁ k)
  let B₀ : ℝ := ∑ k, C₀ k
  let B₁ : ℝ := ∑ k, C₁ k
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun k _ => hC₀ k
  have hB₁ : 0 ≤ B₁ := Finset.sum_nonneg fun k _ => hC₁ k
  refine ⟨N, Real.exp C * (B₀+B₁), mul_nonneg (Real.exp_pos C).le (add_nonneg hB₀ hB₁), ?_⟩
  intro t ht l hl p hp hp' u R hu
  let P := flightFrameBlocks (A t)
  let v (s : ℝ) : Vec := fun k => V k (t,s) l u
  let w (s : ℝ) : Vec := fun k => D k (t,s) l u
  have hN (k : ι) : N₀ k + N₁ k ≤ N :=
    Finset.single_le_sum (f := fun q => N₀ q + N₁ q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hPower : 0 ≤ (l⁻¹)^m :=
    pow_nonneg (inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 2).trans hl)) _
  have hB₀R : 0 ≤ B₀*R*(l⁻¹)^m := mul_nonneg (mul_nonneg hB₀ hu.nonneg) hPower
  have hB₁R : 0 ≤ B₁*R*(l⁻¹)^m := mul_nonneg (mul_nonneg hB₁ hu.nonneg) hPower
  have hv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt v (w s) s := by
    apply hasDerivAt_pi.mpr
    intro k
    exact ((ContinuousLinearMap.apply ℂ FourierLp u).restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt s (hV k t ht l hl s hs)
  have hStart : ‖flightFrameInject j u - v 0‖ ≤ B₀*R*(l⁻¹)^m := by
    refine (pi_norm_le_iff_of_nonneg hB₀R).mpr fun k => ?_
    have hCoeff : C₀ k ≤ B₀ := Finset.single_le_sum (fun q _ => hC₀ q) (Finset.mem_univ k)
    have hOrder : N₀ k ≤ N := (Nat.le_add_right _ _).trans (hN k)
    have hEntry : (if k = j then ContinuousLinearMap.id ℂ FourierLp else 0) u =
        flightFrameInject j u k := by
      rw [flight_frame_inject_apply]
      split_ifs <;> rfl
    change ‖flightFrameInject j u k - V k (t,0) l u‖ ≤ _
    rw [← hEntry]
    exact (hInit k t ht hl p hp hp' (hu.lower hOrder)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hu.nonneg) hPower)
  have hDefect (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ‖w s - (P.restrictScalars ℝ) (v s)‖ ≤ B₁*R*(l⁻¹)^m := by
    refine (pi_norm_le_iff_of_nonneg hB₁R).mpr fun k => ?_
    have hCoeff : C₁ k ≤ B₁ := Finset.single_le_sum (fun q _ => hC₁ q) (Finset.mem_univ k)
    have hOrder : N₁ k ≤ N := (Nat.le_add_left _ _).trans (hN k)
    change ‖D k (t,s) l u - flightFrameBlocks (A t) (v s) k‖ ≤ _
    rw [flight_frame_blocks_apply, norm_sub_rev]
    have hEntry := hResidual k (t,s) ⟨ht,hs⟩ hl p hp hp' (hu.lower hOrder)
    simp only [sum_apply, ContinuousLinearMap.comp_apply] at hEntry
    exact hEntry.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hu.nonneg) hPower)
  have hFull := flight_frame_duhamel (P.restrictScalars ℝ) (flightFrameInject j u) hv hB₁R hDefect
  have hExp : NormedSpace.exp (P.restrictScalars ℝ) (flightFrameInject j u) =
      NormedSpace.exp P (flightFrameInject j u) := flight_frame_exp_real P _
  rw [hExp, ContinuousLinearMap.norm_restrictScalars] at hFull
  change ‖flightFrameBlock (NormedSpace.exp P) i j u - V i (t,1) l u‖ ≤ _
  rw [flight_frame_block_apply]
  calc
    _ ≤ ‖NormedSpace.exp P (flightFrameInject j u) - v 1‖ := norm_le_pi_norm _ i
    _ ≤ Real.exp ‖P‖ * (‖flightFrameInject j u - v 0‖ + B₁*R*(l⁻¹)^m) := hFull
    _ ≤ Real.exp C * (B₀*R*(l⁻¹)^m + B₁*R*(l⁻¹)^m) :=
      mul_le_mul (Real.exp_le_exp.mpr (hA t ht)) (add_le_add hStart le_rfl)
        (add_nonneg (norm_nonneg _) hB₁R) (Real.exp_pos _).le
    _ = _ := by ring

end QG.Scalar.Fields
