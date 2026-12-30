import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogQuadrature

/-! The linear and reflected columns of the leading normalization.
The nondecaying part is the identity on the direct column. -/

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

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {p q : E → Function3}

def flightFrameLogColumn (p q : Function3) (h : Bool) : JointOp :=
  let A := flightFrameLogBlocks p q
  (2:ℂ)⁻¹ • (NormedSpace.exp (-A) + (if h then (-1:ℂ) else 1) • NormedSpace.exp A)

theorem flight_frame_log_column [FiniteDimensional ℝ E] (hI : IsOpen I)
    (hp : FlightFrameCoefficient I p) (hq : FlightFrameCoefficient I q) (h : Bool) (i j : Ix) :
    let D := fun s : ℝ => flightFrameTangentEnd (fun b => (s * flightFrameScale b) • p)
      (fun b => (s * flightFrameScale b) • q)
    let v := fun b : Ix => if b = j then (1:ℂ) else 0
    ∃ H : ℕ → E → Symbol, FlightFrameExpansion I 0
      (fun t _ => flightFrameBlock (flightFrameLogColumn (p t) (q t) h) i j)
      H (fun _ => if h then 0 else v i) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → H 0 t x k = (2:ℂ)⁻¹ *
        (D (-1) t x v i + (if h then (-1:ℂ) else 1) * D 1 t x v i) := by
  intro D v
  let c := if h then (-1:ℂ) else 1
  obtain ⟨U,hU,h₀⟩ := flight_frame_log_quadrature hI hp hq (-1) i j
  obtain ⟨V,hV,h₁⟩ := flight_frame_log_quadrature hI hp hq 1 i j
  have hA := (hU.add (hV.scale hI c) hI).scale hI (2:ℂ)⁻¹
  let H := fun n t x k => (2:ℂ)⁻¹ * (U n t x k + c * V n t x k)
  refine ⟨H,hA.congr ?_ (fun _ _ _ _ _ _ => rfl) ?_,?_⟩
  · intro t ht l hl
    apply ContinuousLinearMap.ext
    intro u
    have hNeg : (-1:ℂ) • flightFrameLogBlocks (p t) (q t) =
        -flightFrameLogBlocks (p t) (q t) := by
      apply ContinuousLinearMap.ext
      intro z
      simp only [smul_apply,neg_apply,neg_one_smul]
    simp only [flight_frame_block_apply,flightFrameLogColumn,smul_apply,add_apply,Pi.smul_apply,
      Pi.add_apply,Complex.ofReal_neg,Complex.ofReal_one,one_smul,hNeg,c]
  · intro k hk
    change (if h then 0 else v i) = (2:ℂ)⁻¹ * (v i + c * v i)
    cases h <;> simp only [c,ite_true,Bool.false_eq_true,ite_false] <;> ring
  intro t ht x k hk
  dsimp only [H]
  rw [h₀ t ht x k hk,h₁ t ht x k hk]

theorem flight_frame_log_columns {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    (hq : FlightFrameCoefficient I q) {t : E} (ht : t ∈ I) {Y Z : FrameOp}
    (hY : FlightFrameLogKernel (p t) Y) (hZ : FlightFrameLogKernel (q t) Z) (u : Doubled) :
    let A := flightFrameLogColumn (p t) (q t)
    NormedSpace.exp (flightFrameTangentOp (-Y) (-Z)) (flightFrameProjectPair V u) =
      flightFrameProjectPair V (A false u + A true (fun i => flightFrameJ (u i))) := by
  intro A
  rw [flight_frame_log_pair hU hV hVU hI hp hq ht hY hZ]
  apply congrArg (flightFrameProjectPair V)
  simp only [A,flightFrameLogColumn,Bool.false_eq_true,ite_false,ite_true,add_apply,
    smul_apply,one_smul,neg_one_smul,map_add,map_sub,← smul_add]
  congr 1
  abel

end QG.Scalar.Fields
