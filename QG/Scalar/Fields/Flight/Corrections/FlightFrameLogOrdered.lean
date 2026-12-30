import QG.Scalar.Fields.Flight.Corrections.FlightFrameCentralRead
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogMove
import QG.Scalar.Fields.Flight.Corrections.FlightFrameOrdered
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateLog

/-! Select the logarithmic tangent from the physical kernels.
The first coefficient is retained before the twenty adjustments. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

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

private theorem choose_kernel {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} {f : X → Function3} (hO : IsOpen O) (hf : FlightFrameCoefficient O f) :
    ∃ A : X → FrameOp, ∀ t ∈ O, FlightFrameLogKernel (f t) (A t) := by
  classical
  have h (t : X) : ∃ A : FrameOp, t ∈ O → FlightFrameLogKernel (f t) A := by
    by_cases ht : t ∈ O
    · obtain ⟨A,hA⟩ := (flight_frame_log_symmetry hO hf ht).1
      exact ⟨A,fun _ => hA⟩
    exact ⟨0,fun h => (ht h).elim⟩
  exact Classical.axiomOfChoice h

theorem flight_frame_log_ordered
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hs : FlightFrameAtInfinity I (fun t x => flightFrameInverseSpeed (H t x)) 1)
    {Ω : Set (E × ℝ)} (hΩ : Ω ⊆ K)
    (hNear : ∀ t ∈ Ω, ∀ᶠ s in 𝓝 t.2, (t.1,s) ∈ Ω)
    (hSpeed : ∀ t ∈ Ω, ∀ (O : Rot) x, flightFrameInverseSpeed (H t (O x)) =
      flightFrameInverseSpeed (H t x))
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
    (hpH : ∀ t ∈ I, ∀ x, p t x = Real.log ((H t x).metric 0 0))
    (hpRad : ∀ t ∈ Ω, ∀ (O : Rot) x, p t (O x) = p t x)
    (hqRad : ∀ t ∈ Ω, ∀ (O : Rot) x, q t (O x) = q t x) :
    let R := fun t => flightFrameNormalized c (z t) (H t) 159
    (∀ t ∈ Ω, FlightFrameCovariant R t) →
    (∀ s, FlightFrameCentral I (fun t l => (l:ℂ)^2 • R t l s)) →
    ∃ T : Time → PairOp,
      (∀ t ∈ I, ∀ A B : FrameOp, FlightFrameLogKernel (p t) A →
        FlightFrameLogKernel (q t) B → T t = NormedSpace.exp (flightFrameTangentOp (-A) (-B))) ∧
    ∃ (M : Fin 20 → Time → Space3 → Space3 → Mat) (g : Fin 20 → E → ℝ → Factor)
      (F : Component → Component → Fin (20+1) → Time → Symbol),
      (∀ i, ∀ t ∈ Ω, FlightFrameRadial (M i t)) ∧
      (∀ i, FlightFrameQuantizedMatrix I I (i.val+1)
        (fun t x k => flightFrameAntiSymbol (flightFrameInverseSpeed (H t x)) (M i t x k)) (g i)) ∧
      (∀ i j r, FlightFrameSeparable I (F i j r) 0) ∧
      (∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ j, j ≠ sc → F sc j 0 t x k = 0) ∧
      ∀ m : ℕ, m ≤ 42 → FlightFrameMarch K U R m (fun t l u =>
        T t (flightFrameWalk g t
          (V u,-Complex.I • V (flightFrameGeneratorOp l (fun x => flightFrameCone (H t x))
            (fun i j r => F i j r t) u)))) := by
  intro R hCov hCentral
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
    flight_frame_normalized hI hH hz hA hN 159 t ht hl
  have hLog (t) (ht : t ∈ I) (x) : 0 < flightFrameRoot (H t x) ∧
      p t x = Real.log (flightFrameRoot (H t x) ^ 4) := by
    refine ⟨(hValue t ht x).1,?_⟩
    rw [hpH t ht x,(hValue t ht x).2.1]
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  have hP (s) : ∃ F a, FlightFrameMatrix I 0 (fun t _ => P t s) F a :=
    ⟨_,_,(flight_frame_log_row hI hp hq hLog s).1⟩
  have hCh (t) (ht : t ∈ I) : FlightFrameChange U V (T t) (P t) (Z t) :=
    flight_frame_log_change hU hV hVU hI hp hq ht (hA' t ht) (hB' t ht)
  have hRot (t) (ht : t ∈ Ω) (O : Rot) (Q : FrameOp)
      (hQ : ∀ u, frameRep (Q u).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp O (frameRep u.val)) :
      ∀ u : Pair, T t (Q u.1,Q u.2) = (Q (T t u).1,Q (T t u).2) := by
    have hti := hKI (hΩ ht)
    exact flight_frame_rotate_tangent Q
      (flight_frame_rotate_log hU hV hI hp hti O (hpRad t ht O) hQ (hA' t hti))
      (flight_frame_rotate_log hU hV hI hq hti O (hqRad t ht O) hQ (hB' t hti))
  obtain ⟨M,g,F,hM,hg,hF,hLead,hMarch⟩ :=
    flight_frame_ordered (P := P) (Z := Z) (T := T) (R := R) (H := H)
      hU hV hVU hI hK hKI hr hs hΩ hNear hSpeed hF hHam hCov hP hCh hRot
      (flight_frame_log_move hI hValue hz hA hN hp hq hpH 159)
  refine ⟨M,g,F,hM,hg,hF,?_,hMarch⟩
  exact flight_frame_central_read (P := P) (Z := Z) (R := R)
    (F := fun t x => flightFrameCone (H t x)) (G := fun t x k => Matrix.of fun i j => F i j 0 t x k)
    hI hP (fun t _ s _ hj => flight_frame_log_sector (p t) (q t) false s hj)
    (fun t _ s _ hj => flight_frame_log_sector (p t) (q t) true s hj) hCentral hLead

end QG.Scalar.Fields
