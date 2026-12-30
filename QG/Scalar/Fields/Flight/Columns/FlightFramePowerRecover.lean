import QG.Scalar.Fields.Flight.Columns.FlightFramePowerAlgebra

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
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

open scoped Topology

open scoped Matrix

variable {ι κ ν : Type*}

theorem flight_frame_power_recover :
    ∃ C ≥ (1:ℝ), ∀ {l L : ℝ}, 2 ≤ l → 0 ≤ L → ∀ u v : FourierLp,
    (∀ s : Bool,
      ‖(if s then -Complex.I else Complex.I) • flightFrameP l u +
        ((l:ℂ)⁻¹)^2 • flightFrameQ l v‖ ≤ L) →
    ‖flightFrameBandCut l u‖ ≤ C*l^4*L ∧ ‖flightFrameBandCut l v‖ ≤ C*l^4*L := by
  obtain ⟨ha, haHom, hb, hbHom⟩ := flight_frame_half_power
  obtain ⟨C₁, _, hCutP⟩ := flight_frame_cut_power ha haHom (by norm_num)
  obtain ⟨C₂, _, hCutQ⟩ := flight_frame_cut_power hb hbHom (by norm_num)
  let C := max 1 (max C₁ C₂)
  have hC : 1 ≤ C := le_max_left _ _
  have hC₁ : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right _ _)
  have hC₂ : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro l L hl hL u v h
  have hlPos : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have hlSq : 0 ≤ l^2 := sq_nonneg l
  have hCnonneg : 0 ≤ C * l^2 := mul_nonneg (zero_le_one.trans hC) hlSq
  obtain ⟨hPMeas, hPBound, _⟩ := hCutP l hl
  obtain ⟨hQMeas, hQBound, _⟩ := hCutQ l hl
  have hOP : ‖flightFrameP l‖ ≤ C * l^2 :=
    (flight_frame_momentum_op hPMeas hPBound).1.trans (mul_le_mul_of_nonneg_right hC₁ hlSq)
  have hOQ : ‖flightFrameQ l‖ ≤ C * l^2 :=
    (flight_frame_momentum_op hQMeas hQBound).1.trans (mul_le_mul_of_nonneg_right hC₂ hlSq)
  let ε : ℂ := ((l : ℂ)⁻¹)^2
  let p := Complex.I • flightFrameP l u
  let q := ε • flightFrameQ l v
  have hPos : ‖p + q‖ ≤ L := h false
  have hNeg : ‖-p + q‖ ≤ L := by
    have hTrue := h true
    change ‖(-Complex.I) • flightFrameP l u + q‖ ≤ L at hTrue
    rwa [neg_smul] at hTrue
  have hDiff : (p + q) - (-p + q) = (2 : ℂ) • p := by
    rw [two_smul]
    abel
  have hSum : (p + q) + (-p + q) = (2 : ℂ) • q := by
    rw [two_smul]
    abel
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hp : ‖p‖ ≤ L := by
    have ht := (norm_sub_le (p + q) (-p + q)).trans (add_le_add hPos hNeg)
    rw [hDiff, norm_smul, hTwo] at ht
    linarith
  have hq : ‖q‖ ≤ L := by
    have ht := (norm_add_le (p + q) (-p + q)).trans (add_le_add hPos hNeg)
    rw [hSum, norm_smul, hTwo] at ht
    linarith
  have hPu : ‖flightFrameP l u‖ ≤ L := by
    simpa only [p, norm_smul, Complex.norm_I, one_mul] using hp
  have hReset : (l : ℂ)^2 • q = flightFrameQ l v := by
    have hlNe : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlPos.ne'
    simp only [q, ε, smul_smul, ← mul_pow, mul_inv_cancel₀ hlNe, one_pow, one_smul]
  have hQv : ‖flightFrameQ l v‖ ≤ l^2 * L := by
    rw [← hReset, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlPos.le]
    exact mul_le_mul_of_nonneg_left hq hlSq
  obtain ⟨_, _, _, _, _, hPQ, hQP, _, _, _⟩ := flight_frame_power_algebra hl
  have hu : flightFrameQ l (flightFrameP l u) = flightFrameBandCut l u :=
    congrArg (fun A : Op => A u) hQP
  have hv : flightFrameP l (flightFrameQ l v) = flightFrameBandCut l v :=
    congrArg (fun A : Op => A v) hPQ
  have hPow : l^2 ≤ l^4 := pow_le_pow_right₀ (by linarith) (by decide)
  constructor
  · rw [← hu]
    calc
      _ ≤ ‖flightFrameQ l‖ * ‖flightFrameP l u‖ := (flightFrameQ l).le_opNorm _
      _ ≤ (C * l^2) * L := mul_le_mul hOQ hPu (norm_nonneg _) hCnonneg
      _ ≤ C * l^4 * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (zero_le_one.trans hC)) hL
  · rw [← hv]
    calc
      _ ≤ ‖flightFrameP l‖ * ‖flightFrameQ l v‖ := (flightFrameP l).le_opNorm _
      _ ≤ (C * l^2) * (l^2 * L) := mul_le_mul hOP hQv (norm_nonneg _) hCnonneg
      _ = C * l^4 * L := by ring

end QG.Scalar.Fields
