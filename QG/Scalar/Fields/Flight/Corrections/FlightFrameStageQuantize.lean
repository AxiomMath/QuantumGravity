import QG.Scalar.Fields.Flight.Corrections.FlightFrameStageNext
import QG.Scalar.Fields.Flight.Corrections.FlightFrameAdjustRow
import QG.Scalar.Fields.Flight.Corrections.FlightFrameAntiInverse
import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedStrip
import QG.Scalar.Fields.Flight.Corrections.FlightFrameAntiSymbol
import QG.Scalar.Fields.Flight.Corrections.FlightFrameChange
import QG.Scalar.Fields.Flight.Corrections.FlightFrameStageChoice

/-! At each step we use the actual quantized matrix on the
entire open chart. The projected inverse rows retain all signed
tangent and symbol identities on it. -/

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


local notation "Mask" => flightFrameProjector
local notation "Model" => Space3 → Plane


open QG.Geometry.Hamiltonian Metric
local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)
local notation "Pair" => amplitudeSpace × amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3

attribute [local instance] flightFrameTopology frameTangentTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I K : Set (E × ℝ)} {R : E × ℝ → ℝ → Split} {H : E × ℝ → Space3 → DensityValues}
  {G C : E × ℝ → Space3 → Space3 → Mat} {n : ℕ} {U : Out} {V : In}

local notation "Time" => E × ℝ

theorem FlightFrameStage.quantize
    (h : FlightFrameStage I n R H G C)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hr : ∀ t ∈ I, ∀ x, 0 < flightFrameInverseSpeed (H t x))
    (hs : FlightFrameAtInfinity I (fun t x => flightFrameInverseSpeed (H t x)) 1) :
    ∃ (g : E → ℝ → Factor) (P Z : Time → Split) (D : Time → Space3 → Space3 → Mat),
      FlightFrameQuantizedMatrix I I (n+1)
      (fun t x k => flightFrameAntiSymbol (flightFrameInverseSpeed (H t x)) (C t x k)) g ∧
      (∀ t ∈ I, FlightFrameChange U V (flightFrameAdjustTangent (g t.1) t.2) (P t) (Z t)) ∧
      (∀ s, ∃ F a, FlightFrameMatrix I 0 (fun t _ => P t s) F a) ∧
      (∀ θ t, (θ,t) ∈ K →
        DifferentiableAt ℝ (fun s => (g θ s).1) t ∧
        DifferentiableAt ℝ (fun s => (g θ s).2) t ∧
        ((∀ (O : Rot) x, flightFrameInverseSpeed (H (θ,t) (O x)) =
          flightFrameInverseSpeed (H (θ,t) x)) → FlightFrameRadial (C (θ,t)) →
        ∀ (O : Rot) (P : FrameOp), (∀ u, frameRep (P u).val =ᵐ[volume]
          QG.Scalar.Laboratory.facePastRotateAmp O (frameRep u.val)) →
        ∀ u, flightFramePart (g θ t) (P u) = P (flightFramePart (g θ t) u))) ∧
      FlightFrameStage I (n+1) (fun t l => flightFrameMove (P t) (Z t) (R t l) l) H G D := by
  have hA := h.2.2.2
  obtain ⟨hSym,hC⟩ := flight_frame_reflected_symmetric (A := fun t l => R t l true) hI hA
    (fun t ht l hl => ⟨(h.1 t ht l hl).1 true,(h.1 t ht l hl).2.2⟩)
  have hc (i j) : FlightFrameDegree I (-(n:ℝ)) (fun t x k => C t x k i j) 0 := (hA i j).degree
  have hn : 1 ≤ n+1 := Nat.succ_pos n
  obtain ⟨g,hg,hChoice⟩ := flight_frame_stage_choice (C := C) hI hK hKI hs
    (fun i j => (hc i j).sep) n
  obtain ⟨L,hT,hL⟩ := hg.inverse_columns hI hc hSym hC
  let B := fun t x k => flightFramePlaneAnti (H t x) (C t x) k true
  have hMask (t) (ht : t ∈ I) (x k : Space3) (hk : k ≠ 0) :
      Mask k * B t x k * Mask k = B t x k :=
    (flight_frame_plane_anti (H t x) (hr t ht x) _ hk (hC t ht x k hk)).1
  have hRows := flight_frame_adjust_row (L := L) (n := n+1) hI hMask (by
    intro s i j D
    obtain ⟨Y,hY,hy⟩ := hL s i j
    refine ⟨Y,hY,?_⟩
    intro t ht x k hk
    obtain ⟨hf,hu,ha⟩ := hy t ht x k hk
    refine ⟨hf,hu,fun hb he => ?_⟩
    rw [ha hb he]
    simp only [B,flightFramePlaneAnti,ite_true,Matrix.smul_apply,smul_eq_mul,neg_mul])
  let P := fun t => flightFrameRow (L t) false
  let Z := fun t => flightFrameRow (L t) true
  have hP : FlightFrameSplit I (-((n+1:ℕ):ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • (P t - flightFrameUnit))
      (fun t x => flightFramePlaneAnti (H t x) (C t x)) 0 := by
    intro s
    cases s
    · exact (hRows false).1
    exact (hRows true).1
  choose W hW using fun s => (hRows s).2
  have hD : FlightFrameSplit I (-((n+1:ℕ):ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • Z t) (fun t x k s => W s t x k) 0 := fun s => hW s
  have hZ (t) (_ : t ∈ I) (s) : S * Z t s * S = Z t s := by
    unfold Z flightFrameRow
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,flight_frame_screen_op_exact.2.2,
      Matrix.mul_assoc _ S S,flight_frame_screen_op_exact.2.2]
  have hChange : ∀ t ∈ I, FlightFrameChange U V (flightFrameAdjustTangent (g t.1) t.2) (P t) (Z t) := by
    rintro ⟨θ,t⟩ ht
    have hPair := hT hU hV hVU θ t ht
    exact ⟨hg.transport hU hV hVU hI hn ht hPair,
      flight_frame_row hU hV hVU hPair⟩
  obtain ⟨D,hStep⟩ := h.next hI hr hC hZ hP hD
    (fun t ht l hl => ((hChange t ht).1.2 _ (h.1 t ht l hl) l).1)
  exact ⟨g,P,Z,D,hg,hChange,(flight_frame_unit_split hI hn hP hD).1.operator,hChoice,hStep⟩

end QG.Scalar.Fields
