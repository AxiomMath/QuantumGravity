import QG.Scalar.Fields.Flight.Corrections.FlightFrameStageIterate
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTerminalMarch

/-! Twenty corrections suffice for the moving test at power
forty-one. The constant coefficient of the same series is read
directly from the generator before the first correction. -/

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

theorem flight_frame_ordered
    {P Z : E × ℝ → Split} {T : E × ℝ → PairOp}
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
    (hF : FlightFrameDegree I 1 (fun t x => flightFrameCone (H t x))
      (fun k => (‖k‖:ℂ)))
    (hHam : ∀ t ∈ I, ∀ l, 2 ≤ l → FlightFrameHamiltonian (R t l))
    (hCov : ∀ t ∈ Ω, FlightFrameCovariant R t)
    (hP : ∀ s, ∃ F a, FlightFrameMatrix I 0 (fun t _ => P t s) F a)
    (hCh : ∀ t ∈ I, FlightFrameChange U V (T t) (P t) (Z t))
    (hRot : ∀ t ∈ Ω, ∀ (O : Rot) (Q : FrameOp), (∀ u, frameRep (Q u).val =ᵐ[volume]
      QG.Scalar.Laboratory.facePastRotateAmp O (frameRep u.val)) →
      ∀ u : Pair, T t (Q u.1,Q u.2) = (Q (T t u).1,Q (T t u).2))
    (hMove : FlightFrameSplit I 1 (fun t l => flightFrameMove (P t) (Z t) (R t l) l)
      (fun t x => direct (flightFrameCone (H t x))) (direct (fun k => (‖k‖:ℂ)))) :
    ∃ (M : Fin 20 → Time → Space3 → Space3 → Mat) (g : Fin 20 → E → ℝ → Factor)
      (F : Component → Component → Fin (20+1) → Time → Symbol),
      (∀ i, ∀ t ∈ Ω, FlightFrameRadial (M i t)) ∧
      (∀ i, FlightFrameQuantizedMatrix I I (i.val+1)
        (fun t x k => flightFrameAntiSymbol (flightFrameInverseSpeed (H t x)) (M i t x k)) (g i)) ∧
      (∀ i j r, FlightFrameSeparable I (F i j r) 0) ∧
      FlightFrameMatrix I 0 (fun t l => (l:ℂ)^2 •
        (Complex.I • flightFrameMove (P t) (Z t) (R t l) l false -
          flightFrameFrequencyOp (fun x => flightFrameCone (H t x)) l))
        (fun t x k => Matrix.of fun i j => F i j 0 t x k) 0 ∧
      ∀ m : ℕ, m ≤ 42 → FlightFrameMarch K U R m (fun t l u =>
        T t (flightFrameWalk g t
          (V u,-Complex.I • V (flightFrameGeneratorOp l (fun x => flightFrameCone (H t x))
            (fun i j r => F i j r t) u)))) := by
  let B := fun t l => flightFrameMove (P t) (Z t) (R t l) l
  have hB (t) (ht : t ∈ I) (l) (hl : 2 ≤ l) : FlightFrameHamiltonian (B t l) :=
    ((hCh t ht).1.2 _ (hHam t ht l hl) l).1
  have hQ (t) (ht : t ∈ Ω) : FlightFrameCovariant B t :=
    (hCov t ht).step hU hV hI (hKI (hΩ ht)) hP (hCh t (hKI (hΩ ht))) (hRot t ht)
  obtain ⟨G,C,hInit⟩ := flight_frame_stage (R := B) (H := H) hI hF hB hMove
  obtain ⟨A,D,g,M,hEnd,_,hM,hg,hReturn⟩ :=
    hInit.iterate hU hV hVU hI hK hKI hr hs hΩ hNear hSpeed hQ 20 le_rfl
  obtain ⟨F,hSep,hLeading,hMarch⟩ := hEnd.terminal hU hV hI hK hKI
  refine ⟨M,g,F,hM,hg,hSep,?_,?_⟩
  · exact hInit.2.2.1.congr (fun _ _ _ _ => rfl)
      (fun t ht x k hk => Matrix.ext fun i j => hLeading i j t ht x k hk)
      (fun _ _ => rfl)
  intro m hm
  exact FlightFrameMarch.step (T := T) (G := R) (C := P) (D := Z)
    hI hK hKI hHam (fun t ht => (hCh t ht).1) hP (hReturn (hMarch m hm))

end QG.Scalar.Fields
