import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogOrdered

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

local notation "Symbol" => Space3 → Space3 → ℂ
local notation "direct" => flightFramePlaneDirect

open QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
variable {c : Constants} {z : E × ℝ → Space3 → Jet} {p q : E × ℝ → Function3}

open private choose_kernel from QG.Scalar.Fields.Flight.Corrections.FlightFrameLogOrdered
open private walk_snoc from QG.Scalar.Fields.Flight.Corrections.FlightFrameStageIterate

private theorem time_iterate
    (h : FlightFrameStage I 0 R H G C)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hr : ∀ t ∈ I, ∀ x, 0 < flightFrameInverseSpeed (H t x))
    (hs : FlightFrameAtInfinity I (fun t x => flightFrameInverseSpeed (H t x)) 1)
    (n : ℕ) :
    ∃ (B : Time → ℝ → Split) (D : Time → Space3 → Space3 → Mat)
      (g : Fin n → E → ℝ → Factor) (M : Fin n → Time → Space3 → Space3 → Mat),
      FlightFrameStage I n B H G D ∧
      (∀ i, FlightFrameQuantizedMatrix I I (i.val+1)
        (fun t x k => flightFrameAntiSymbol (flightFrameInverseSpeed (H t x)) (M i t x k)) (g i)) ∧
      ∀ {m : ℕ} {v : Time → ℝ → (Slots) → Pair}, FlightFrameMarch K U B m v →
        FlightFrameMarch K U R m (fun t l u => flightFrameWalk g t (v t l u)) := by
  induction n with
  | zero =>
    refine ⟨R,C,Fin.elim0,Fin.elim0,h,fun i => Fin.elim0 i,?_⟩
    intro m v hv
    exact hv
  | succ n ih =>
    obtain ⟨B,D,g,M,hB,hg,hReturn⟩ := ih
    obtain ⟨a,P,Z,F,ha,hChange,hP,_,hStep⟩ :=
      hB.quantize hU hV hVU hI hK hKI hr hs
    let L := fun t l => flightFrameMove (P t) (Z t) (B t l) l
    refine ⟨L,F,Fin.snoc g a,Fin.snoc M D,hStep,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last,Fin.val_last] using ha
      simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using hg j
    intro m v hv
    have hp := FlightFrameMarch.step (G := B) (C := P) (D := Z) (U := U)
      (T := fun t => flightFrameAdjustTangent (a t.1) t.2) (n := m) (v := v)
      hI hK hKI hB.1 (fun t ht => (hChange t ht).1) hP hv
    exact (hReturn hp).congr fun t _ l _ u => walk_snoc g a t (v t l u)

theorem flight_frame_time_ordered (n depth : ℕ)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hs : FlightFrameAtInfinity I (fun t x => flightFrameInverseSpeed (H t x)) 1)
    (hF : FlightFrameDegree I 1 (fun t x => flightFrameCone (H t x))
      (fun k => (‖k‖:ℂ)))
    (hValue : ∀ t ∈ I, ∀ x, 0 < flightFrameRoot (H t x) ∧
      (H t x).metric = flightFrameRoot (H t x)^4 • (1:Mat3) ∧
      0 < 1+(H t x).lapseCorrection)
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    (hp : FlightFrameCoefficient I p) (hq : FlightFrameCoefficient I q)
    (hpH : ∀ t ∈ I, ∀ x, p t x = Real.log ((H t x).metric 0 0)) :
    let R := fun t => flightFrameNormalized c (z t) (H t) depth
    ∃ T : Time → PairOp,
      (∀ t ∈ I, ∀ A B : FrameOp, FlightFrameLogKernel (p t) A →
        FlightFrameLogKernel (q t) B → T t = NormedSpace.exp (flightFrameTangentOp (-A) (-B))) ∧
    ∃ (M : Fin n → Time → Space3 → Space3 → Mat) (g : Fin n → E → ℝ → Factor)
      (F : Component → Component → Fin (n+1) → Time → Symbol),
      (∀ i, FlightFrameQuantizedMatrix I I (i.val+1)
        (fun t x k => flightFrameAntiSymbol (flightFrameInverseSpeed (H t x)) (M i t x k)) (g i)) ∧
      (∀ i j r, FlightFrameSeparable I (F i j r) 0) ∧
      ∀ m : ℕ, m ≤ 2*(n+1) → FlightFrameMarch K U R m (fun t l u =>
        T t (flightFrameWalk g t
          (V u,-Complex.I • V (flightFrameGeneratorOp l (fun x => flightFrameCone (H t x))
            (fun i j r => F i j r t) u)))) := by
  intro R
  let L := fun t => flightFrameLogColumn (p t) (q t)
  let P := fun t => flightFrameRow (L t) false
  let Z := fun t => flightFrameRow (L t) true
  obtain ⟨A,hA'⟩ := choose_kernel hI hp
  obtain ⟨B,hB'⟩ := choose_kernel hI hq
  let T := fun t => NormedSpace.exp (flightFrameTangentOp (-(A t)) (-(B t)))
  refine ⟨T,?_,?_⟩
  · intro t ht a b ha hb
    rw [flight_frame_log_unique hU hV hI hp ht ha (hA' t ht),
      flight_frame_log_unique hU hV hI hq ht hb (hB' t ht)]
  have hH (t) (ht : t ∈ I) (x) : ∃ r > (0:ℝ), (H t x).metric = r^4 • (1:Mat3) :=
    ⟨_,(hValue t ht x).1,(hValue t ht x).2.1⟩
  have hr (t) (ht : t ∈ I) (x) : 0 < flightFrameInverseSpeed (H t x) :=
    div_pos (pow_pos (hValue t ht x).1 _) (hValue t ht x).2.2
  have hHam (t) (ht : t ∈ I) (l) (hl : 2 ≤ l) : FlightFrameHamiltonian (R t l) :=
    flight_frame_normalized hI hH hz hA hN depth t ht hl
  have hLog (t) (ht : t ∈ I) (x) : 0 < flightFrameRoot (H t x) ∧
      p t x = Real.log (flightFrameRoot (H t x) ^ 4) := by
    refine ⟨(hValue t ht x).1,?_⟩
    rw [hpH t ht x,(hValue t ht x).2.1]
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  have hP (s) : ∃ F a, FlightFrameMatrix I 0 (fun t _ => P t s) F a :=
    ⟨_,_,(flight_frame_log_row hI hp hq hLog s).1⟩
  have hCh (t) (ht : t ∈ I) : FlightFrameChange U V (T t) (P t) (Z t) :=
    flight_frame_log_change hU hV hVU hI hp hq ht (hA' t ht) (hB' t ht)
  let moved := fun t l => flightFrameMove (P t) (Z t) (R t l) l
  have hMoved (t) (ht : t ∈ I) (l) (hl : 2 ≤ l) : FlightFrameHamiltonian (moved t l) :=
    ((hCh t ht).1.2 _ (hHam t ht l hl) l).1
  obtain ⟨G,C,hInit⟩ := flight_frame_stage (R := moved) (H := H) hI hF hMoved
    (flight_frame_log_move hI hValue hz hA hN hp hq hpH depth)
  obtain ⟨_,_,g,M,hEnd,hg,hReturn⟩ := time_iterate hInit hU hV hVU hI hK hKI hr hs n
  obtain ⟨F,hSep,_,hMarch⟩ := hEnd.terminal hU hV hI hK hKI
  refine ⟨M,g,F,hg,hSep,?_⟩
  intro m hm
  exact FlightFrameMarch.step (T := T) (G := R) (C := P) (D := Z)
    hI hK hKI hHam (fun t ht => (hCh t ht).1) hP (hReturn (hMarch m hm))

end QG.Scalar.Fields
