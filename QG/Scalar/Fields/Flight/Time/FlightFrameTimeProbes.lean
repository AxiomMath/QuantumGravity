import QG.Scalar.Fields.Flight.Time.FlightFrameTimeUndoFit
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeResponseFit
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePrimitive
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScreen

/-! Every scalar gradient test along the signed solution is a real
cut pairing against the same inverse as the optical screen, up to
a prescribed power of the width. Its preimage is approximable by
moving polynomial Gaussian sums in both covector directions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4100000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Poly" => MvPolynomial Axis ℂ
open scoped InnerProductSpace

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

def flightFrameTimeProbe (a : Axis) (l : ℝ) (y k : Space3) (P : Poly) (z : ℂ) : FourierLp :=
  flightFrameTimePrimitiveOp a l (z • flightFrameTimeCarrier l y k P)

def FlightFrameTimeProbes (F : EinsteinFlow c) (K : Set (Time)) (y : Time → Amp)
    (V : In) (W : Param → ℝ → FrameOp) : Prop :=
  ∀ (n : ℕ) (i : Config) (a : Axis) (P : Poly) (z : ℂ),
    ∃ X : Time → ℝ → Space3 → Space3 → Slots,
      (∀ j, FlightFrameTimeFit K (fun t l r k => X t l r k j)) ∧
    ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ l ≥ (2:ℝ), ∀ r k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 →
    ∀ v, AmpCore c v →
      let b := Real.sqrt c.hbar / Real.sqrt 2
      let w := W t.1 t.2 (V (X t l r k))
      let f := flightFrameTimeProbe a l r k P z
      |(⟪f,flightFrameTimeGradient F.base i (y t) a (coordinates 2 v)⟫_ℂ).re +
        c.hbar / b * l * (⟪ampLp (toAmp c v),flightFrameTimeCut c l w⟫_ℂ).im| ≤
        C * (xNorm 2 v + normAmp (toAmp c v)) * (l⁻¹)^n

theorem flight_frame_time_probes (F : EinsteinFlow c) (hτ : 0 < τ)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) :
    ∃ cap₀ > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O Q},
      StationOpticalPair B (2*b) ε cap O Q → cap ≤ cap₀ →
      e.flow = F.flow → e.lift = F.base.lift →
    let K := closedBall center B.r ×ˢ Icc (-(τ/2)) (τ/2)
    let y := fun t : Time => F.flow (energyData c (seedLabel c χ t.1)) t.2
    ∃ I : Set (Time), IsOpen I ∧ K ⊆ I ∧
      (∀ t ∈ I, inBall F.base.radius (y t) ∧ SmoothEnergy (y t)) ∧
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) ∧
    ∀ {m : ℕ} {J : Set (Time)} {p : Time → Function3} {N : ℕ}
      {g : Fin N → Param → ℝ → Factor}
      {G : Component → Component → Fin (N+1) → Time → Symbol},
      FlightFrameTimeScreen F V B Q m J p g G →
      FlightFrameTimeProbes F K y V (flightFrameTimeUndo p (pilotGrazingCorrections g)) := by
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨d,hd,price⟩ := (hpos.and
    (flight_frame_time_response_price (E := Time) F.base hU hV)).exists
  obtain ⟨d₀,hd₀,chart⟩ := pilotGrazingThickData F hτ (lt_min hd F.base.positive)
  refine ⟨d₀,hd₀,?_⟩
  intro x e χ hχ b center B ε cap O Q A hCap hFlow hLift K y
  let Z := closedBall center B.r
  have hZ : cthickening 0 Z = Z := (cthickening_zero _).trans isClosed_closedBall.closure_eq
  have hIn : Z ⊆ B.V ∩ {θ : Param | 0 < θ.1} := fun _ hθ => ⟨B.covers hθ,B.pilot_positive hθ⟩
  have hSmall (θ) (hθ : θ ∈ Z) : xNorm 6 (energyData c (seedLabel c χ θ)) < d₀ := by
    rw [← B.label θ (B.covers hθ)]
    exact (A.small.size θ hθ).trans_le hCap
  have hData := chart B hFlow hLift (ρ := 0)
  rw [hZ] at hData
  obtain ⟨O',_,_,_,hData⟩ := hData hIn hSmall
  let I := O' ×ˢ Ioo (-τ) τ
  let H := fun t => baseDensityValues c (y t) (F.base.lift (y t))
  let u := fun t => flightFrameBase c (y t) (F.base.lift (y t))
  obtain ⟨hI,hK,hKI,hy,hc,_,hValue,_,_,_,_,hJet,_,hInv,_⟩ := hData
  have hy' (t) (ht : t ∈ I) : SmoothEnergy (y t) ∧ xNorm 2 (y t) < min d F.base.radius :=
    ⟨(hy t ht).1,(lower_X (by decide : 2 ≤ 6) ((hy t ht).1 6)).2.trans_lt (hy t ht).2⟩
  refine ⟨I,hI,hKI,fun t ht => ⟨⟨(hy t ht).1 2,(lt_min_iff.mp (hy' t ht).2).2⟩,(hy t ht).1⟩,hc,?_⟩
  have hH (t) (ht : t ∈ I) (a) : ∃ v > (0:ℝ), (H t a).metric = v^4 • (1:Mat3) :=
    ⟨_,(hValue t ht a).1,(hValue t ht a).2.1⟩
  have hu (t) (_ : t ∈ I) (a) : ∃ D : DensityRates, u t a = ((H t a).coords,D.entry) :=
    ⟨baseDensityRates c (y t) (F.base.lift (y t)) a,rfl⟩
  have hA (i j) : FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (u t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0) :=
    hJet (flightFrameJetSlot c j) (flightFrameJetSlot c i)
  have hN (i j) : FlightFrameSeparable I (fun t a k => flightFramePlaneN c (H t a) k i j)
      (fun k => flightFramePlaneN c flatValues k i j) := hInv i j
  intro m J p N g G h n i a P z
  obtain ⟨hJ,hSub,_,_,hp,⟨T,hg⟩,_⟩ := h
  have hKJ : K ⊆ J := fun _ ht =>
    hSub ⟨ht.1,abs_lt.mp ((abs_le.mpr ht.2).trans_lt (by linarith only [hτ]))⟩
  have hf := ((FlightFrameTimeModes.forward (K := K) P).fit.width (fun _ => z)
    (D := ‖z‖) (fun _ _ => le_rfl)).expand hI hK hKI (flight_frame_time_primitive hI a)
  obtain ⟨Y,hY,hResponse⟩ := flight_frame_time_response_fit hI hK hKI hH hu hA hN (5*n+4) V i a hf
  obtain ⟨X,hX,hUndo⟩ := flight_frame_time_undo_fit hU hV hVU hJ hK hKJ hp hg hY
  have hPacket := (FlightFramePacket.slot (K := K) sc).operate (flight_frame_time_primitive hI a)
    hI hK hKI
  obtain ⟨L,C,hC,read⟩ := price (y := y) hI hK hKI
    (fun t ht => ⟨(hy' t ht).1,(lt_min_iff.mp (hy' t ht).2).1.le⟩) hc hH hN n i a hPacket
  obtain ⟨M,hM,carrier⟩ := flight_frame_time_carrier_moment P L
  have hZM := mul_nonneg (norm_nonneg z) (zero_le_one.trans hM)
  refine ⟨X,hX,C*(‖z‖*M),mul_nonneg hC hZM,?_⟩
  intro t ht l hl r k hk hk' v hv
  dsimp only
  rw [hUndo t ht,hResponse]
  exact read t ht hl k hk hk' (u := fun _ => z • flightFrameTimeCarrier l r k P) hZM
    (fun _ => (carrier (one_le_two.trans hl) r k).smul z) v hv

end QG.Scalar.Fields
