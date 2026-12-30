import QG.Scalar.Fields.Flight.Corrections.FlightFrameStageQuantize
import QG.Scalar.Fields.Flight.Corrections.FlightFrameCovariantStep
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateTangent

/-! Quantization follows the elimination order. Application to
the incoming pair follows the reverse order, including all slope
terms before or after the central date. -/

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

def flightFrameWalk {E : Type} {n : ℕ} (g : Fin n → E → ℝ → Factor)
    (t : E × ℝ) (u : Pair) : Pair :=
  ((List.finRange n).reverse.map (fun i => g i t.1)).foldl
    (fun v q => flightFrameAdjustTangent q t.2 v) u

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem walk_snoc (g : Fin n → E → ℝ → Factor) (a : E → ℝ → Factor)
    (t : Time) (u : Pair) :
    flightFrameWalk (Fin.snoc g a) t u =
      flightFrameWalk g t (flightFrameAdjustTangent (a t.1) t.2 u) := by
  unfold flightFrameWalk
  rw [List.finRange_succ_last,List.reverse_append,← List.map_reverse,
    List.map_append,List.map_map]
  simp only [List.reverse_singleton,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,List.foldl_cons,Function.comp_def,Fin.snoc_last,Fin.snoc_castSucc]

theorem FlightFrameStage.iterate
    (h : FlightFrameStage I 0 R H G C)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hr : ∀ t ∈ I, ∀ x, 0 < flightFrameInverseSpeed (H t x))
    (hs : FlightFrameAtInfinity I (fun t x => flightFrameInverseSpeed (H t x)) 1)
    {Ω : Set (E × ℝ)} (hΩ : Ω ⊆ K)
    (hNear : ∀ t ∈ Ω, ∀ᶠ s in 𝓝 t.2, (t.1,s) ∈ Ω)
    (hSpeed : ∀ t ∈ Ω, ∀ (O : Rot) x, flightFrameInverseSpeed (H t (O x)) =
      flightFrameInverseSpeed (H t x))
    (hCov : ∀ t ∈ Ω, FlightFrameCovariant R t) (n : ℕ) (hn : n ≤ 20) :
    ∃ (B : Time → ℝ → Split) (D : Time → Space3 → Space3 → Mat)
      (g : Fin n → E → ℝ → Factor) (M : Fin n → Time → Space3 → Space3 → Mat),
      FlightFrameStage I n B H G D ∧ (∀ t ∈ Ω, FlightFrameCovariant B t) ∧
      (∀ i, ∀ t ∈ Ω, FlightFrameRadial (M i t)) ∧
      (∀ i, FlightFrameQuantizedMatrix I I (i.val+1)
        (fun t x k => flightFrameAntiSymbol (flightFrameInverseSpeed (H t x)) (M i t x k)) (g i)) ∧
      ∀ {m : ℕ} {v : Time → ℝ → (Slots) → Pair}, FlightFrameMarch K U B m v →
        FlightFrameMarch K U R m (fun t l u => flightFrameWalk g t (v t l u)) := by
  induction n with
  | zero =>
    refine ⟨R,C,Fin.elim0,Fin.elim0,h,hCov,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro m v hv
    exact hv
  | succ n ih =>
    have hlt : n < 20 := hn
    obtain ⟨B,D,g,M,hB,hRot,hM,hg,hReturn⟩ := ih hlt.le
    obtain ⟨a,P,Z,F,ha,hChange,hP,hDiff,hStep⟩ :=
      hB.quantize hU hV hVU hI hK hKI hr hs
    have hD (t) (ht : t ∈ Ω) : FlightFrameRadial (D t) :=
      (hRot t ht).radial hI (hKI (hΩ ht)) hlt hB.2.2.2
    let L := fun t l => flightFrameMove (P t) (Z t) (B t l) l
    refine ⟨L,F,Fin.snoc g a,Fin.snoc M D,hStep,?_,?_,?_,?_⟩
    · intro t ht
      have htI := hKI (hΩ ht)
      refine (hRot t ht).step hU hV hI htI hP (hChange t htI) ?_
      intro O Q hQ
      obtain ⟨h₁,h₂,_⟩ := hDiff t.1 t.2 (hΩ ht)
      apply flight_frame_rotate_adjust Q (a t.1) h₁ h₂
      filter_upwards [hNear t ht] with s hs'
      exact (hDiff _ _ (hΩ hs')).2.2 (hSpeed _ hs') (hD _ hs') O Q hQ
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hD
      simpa only [Fin.snoc_castSucc] using hM j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last,Fin.val_last] using ha
      simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using hg j
    intro m v hv
    have hp := FlightFrameMarch.step (G := B) (C := P) (D := Z) (U := U)
      (T := fun t => flightFrameAdjustTangent (a t.1) t.2) (n := m) (v := v)
      hI hK hKI hB.1 (fun t ht => (hChange t ht).1) hP hv
    exact (hReturn hp).congr fun t _ l _ u => walk_snoc g a t (v t l u)

end QG.Scalar.Fields
