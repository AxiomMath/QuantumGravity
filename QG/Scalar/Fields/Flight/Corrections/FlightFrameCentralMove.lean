import QG.Scalar.Fields.Flight.Corrections.FlightFrameCentral

/-! The logarithmic change preserves central cancellation in both
columns. Its slope enters before the outer inverse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {A B : E → ℝ → Block} {F : E → Space3 → Space3 → Mat} {a : Space3 → Mat}

private theorem move_scaled (P Z R : Split) {l : ℝ} (hl : 2 ≤ l) :
    (l:ℂ)^2 • flightFrameMove P Z R l =
      mix (flightFrameTurn P) (mix ((l:ℂ)^2 • R) P - Z) := by
  let z := (l:ℂ)^2
  have hNe : (l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hR (C D : Split) : mix C (z • D) = z • mix C D := by
    have hScale (M : Block) : (z • M).map flightFrameFlip = z • M.map flightFrameFlip := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply,Matrix.smul_apply,flight_frame_flip_scale,
        z,map_pow,Complex.conj_ofReal]
    funext s
    simp only [flightFrameRealMul,Pi.smul_apply,hScale,flight_frame_mul_scale]
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_add]
  have hL : mix (z • R) P = z • mix R P := by
    funext s
    simp only [flightFrameRealMul,Pi.smul_apply,flight_frame_scale_mul]
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_add]
  rw [flightFrameMove,← hR,hL]
  congr 1
  funext s
  apply Matrix.ext
  intro i j
  have hinv : z * ((l:ℂ)⁻¹)^2 = 1 := by rw [← mul_pow,mul_inv_cancel₀ hNe,one_pow]
  simp only [Pi.smul_apply,Pi.sub_apply,Matrix.smul_apply,Matrix.sub_apply,
    smul_sub,smul_smul,hinv,one_smul]

theorem flight_frame_central_move {P Z : E → Split} {R : E → ℝ → Split}
    (hI : IsOpen I)
    (hP : ∀ s, ∃ F a, FlightFrameMatrix I 0 (fun t _ => P t s) F a)
    (hp : ∀ t ∈ I, ∀ s j, j ≠ sc → P t s sc j = 0)
    (hz : ∀ t ∈ I, ∀ s j, j ≠ sc → Z t s sc j = 0)
    (hR : ∀ s, FlightFrameCentral I (fun t l => (l:ℂ)^2 • R t l s)) (s : Bool) :
    FlightFrameCentral I (fun t l => (l:ℂ)^2 • flightFrameMove (P t) (Z t) (R t l) l s) := by
  let B := fun t (l : ℝ) => mix ((l:ℂ)^2 • R t l) (P t) - Z t
  have hB (b) : FlightFrameCentral I (fun t l => B t l b) := by
    obtain ⟨_,_,g⟩ := hP b
    obtain ⟨_,_,g'⟩ := hP (!b)
    have h₁ := (hR false).right hI g (fun t ht _ => hp t ht b)
    have h₂ := (hR true).right hI (g'.flip hI)
      (fun t ht _ j hj => by rw [Matrix.map_apply,hp t ht (!b) j hj,map_zero])
    exact (h₁.add h₂ hI).sub (FlightFrameCentral.zero hI
      (fun t ht _ _ => hz t ht b)) hI
  obtain ⟨_,_,g⟩ := hP false
  obtain ⟨_,_,g'⟩ := hP true
  have h₁ := (hB s).left hI g (fun t ht _ => hp t ht false)
  have h₂ := ((hB (!s)).flip hI).left hI g' (fun t ht _ => hp t ht true)
  refine (h₁.sub h₂ hI).congr ?_
  intro t _ l hl j _
  rw [← Pi.smul_apply,move_scaled _ _ _ hl]
  change (P t false * B t l s + (-P t true) * (B t l (!s)).map flightFrameFlip) sc j = _
  rw [Matrix.neg_mul,← sub_eq_add_neg]

end QG.Scalar.Fields
