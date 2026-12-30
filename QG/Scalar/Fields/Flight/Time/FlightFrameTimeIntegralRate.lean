import QG.Scalar.Fields.Flight.Time.FlightFrameTimeOscillatory
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBasisRate

/-! One constant for every slot, normalized direction and polynomial
in a fixed degree and coefficient ball, with the physical test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Measurements.Stations Metric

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

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Width" => Matrix Axis Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}


local notation "View" => Param × ℝ × Space3 × Space3
local notation "Phase" => Space3 × Space3
local notation "Readout" => (Slots) →L[ℂ] ℂ
open Records


theorem FlightFrameTimeScreen.integral_rate_band (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimeViews (closedBall center B.r) b
    ∃ δ > (0:ℝ), ∀ (N : ℕ) {R : ℝ}, 0 ≤ R →
      ∀ f : View × ℝ → ℂ, (∀ t ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ f t) →
      (∀ q ∈ K, tsupport (fun s => f (q,s)) ⊆ Ioo 0 T) →
      ∃ C ≥ (0:ℝ), ∀ q ∈ K, ∀ l ≥ (2:ℝ), ∀ z : ℝ, z^2 ≤ 3*l^2+10 →
      ∀ k : ℤ, FlightFrameWardBand δ T k z l →
      ∀ {u : Amp}, AmpCore c u → normAmp (toAmp c u) ≤ M →
      ∀ P : Poly, P.totalDegree ≤ N → (∀ i, ‖coeff i P‖ ≤ R) →
      ∀ a : Component,
      let Z := flightFrameTimeListen F (energyData c (B.z q.1)) u V (W q.1) Q q T l k
      let w := fun s => Pi.single a (flightFrameTimeCarrier l
        (flightFrameTimeFocus Q (q,s)).2.1 q.2.2.2 P)
      ContinuousOn (fun s => Z s (w s)) (Icc 0 T) ∧
        ‖∫ s in (0:ℝ)..T, f (q,s) * Z s (w s)‖ ≤ C * (l⁻¹)^m := by
  intro W K
  obtain ⟨δ,hδ,osc⟩ := h.oscillatory_band hτ A hT hM
  refine ⟨δ,hδ,?_⟩
  intro N R hR f hf hs
  let Ξ := {x : View × ℝ × ℝ × ℤ × Amp × Poly //
    x.1 ∈ K ∧ 2 ≤ x.2.1 ∧ x.2.2.1^2 ≤ 3*x.2.1^2+10 ∧
    FlightFrameWardBand δ T x.2.2.2.1 x.2.2.1 x.2.1 ∧
    AmpCore c x.2.2.2.2.1 ∧ normAmp (toAmp c x.2.2.2.2.1) ≤ M ∧
    x.2.2.2.2.2.totalDegree ≤ N ∧ ∀ i, ‖coeff i x.2.2.2.2.2‖ ≤ R}
  let q := fun x : Ξ => x.val.1
  let l := fun x : Ξ => x.val.2.1
  let z := fun x : Ξ => x.val.2.2.1
  let k := fun x : Ξ => x.val.2.2.2.1
  let u := fun x : Ξ => x.val.2.2.2.2.1
  let P := fun x : Ξ => x.val.2.2.2.2.2
  let p₀ := fun (x : Ξ) (_ : ℝ) => (q x).2.2.2
  let y := fun (x : Ξ) (s : ℝ) => (flightFrameTimeFocus Q (q x,s)).2.1
  let Z := fun x => flightFrameTimeListen F (energyData c (B.z (q x).1)) (u x)
    V (W (q x).1) Q (q x) T (l x) (k x)
  have test := osc q l z k u (fun x => x.property.1) (fun x => x.property.2.1)
    (fun x => x.property.2.2.1) (fun x => x.property.2.2.2.1)
    (fun x => x.property.2.2.2.2.1) (fun x => x.property.2.2.2.2.2.1)
  let read := fun a x s => Z x s
    (Pi.single a (flightFrameTimeCarrier (l x) (y x s) (p₀ x s) (P x)))
  have rate (a) : FlightFrameTimeRate K q l T m (read a) :=
    FlightFrameTimeRate.basis (fun x => x.property.1) hT.1
      (fun x => one_le_two.trans x.property.2.1) y p₀
      (fun x s => (Z x s).comp (ContinuousLinearMap.single ℂ (fun _ => FourierLp) a))
      (fun P => test P a) hR P (N := N)
      (fun x => x.property.2.2.2.2.2.2.1) (fun x => x.property.2.2.2.2.2.2.2)
  choose C hC price using fun a => (rate a).2 f hf hs
  refine ⟨∑ a, C a,Finset.sum_nonneg fun i _ => hC i,?_⟩
  intro q' hq l' hl z' hz k' hk u' hu hU P' hP hR' a Z' w
  let x : Ξ := ⟨(q',l',z',k',u',P'),hq,hl,hz,hk,hu,hU,hP,hR'⟩
  have hCa : C a ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ a)
  have hl₀ : 0 ≤ l' := by linarith only [hl]
  exact ⟨(rate a).1 x,(price a x).trans (mul_le_mul_of_nonneg_right hCa
    (pow_nonneg (inv_nonneg.mpr hl₀) _))⟩

theorem FlightFrameTimeScreen.integral_rate (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimeViews (closedBall center B.r) b
    ∃ δ > (0:ℝ), ∀ (N : ℕ) {R : ℝ}, 0 ≤ R →
      ∀ f : View × ℝ → ℂ, (∀ t ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ f t) →
      (∀ q ∈ K, tsupport (fun s => f (q,s)) ⊆ Ioo 0 T) →
      ∃ C ≥ (0:ℝ), ∀ q ∈ K, ∀ l ≥ (2:ℝ), ∀ z : ℝ, z^2 ≤ 3*l^2+10 →
      ∀ k : ℤ, 0 ≤ k ∨ |dialCenteredFreq T k| < δ*(1+z^2) →
      ∀ {u : Amp}, AmpCore c u → normAmp (toAmp c u) ≤ M →
      ∀ P : Poly, P.totalDegree ≤ N → (∀ i, ‖coeff i P‖ ≤ R) →
      ∀ a : Component,
      let Z := flightFrameTimeListen F (energyData c (B.z q.1)) u V (W q.1) Q q T l k
      let w := fun s => Pi.single a (flightFrameTimeCarrier l
        (flightFrameTimeFocus Q (q,s)).2.1 q.2.2.2 P)
      ContinuousOn (fun s => Z s (w s)) (Icc 0 T) ∧
        ‖∫ s in (0:ℝ)..T, f (q,s) * Z s (w s)‖ ≤ C * (l⁻¹)^m := by
  obtain ⟨δ,hδ,test⟩ := h.integral_rate_band hτ A hT hM
  refine ⟨δ,hδ,?_⟩
  intro N R hR f hf hs
  obtain ⟨C,hC,price⟩ := test N hR f hf hs
  refine ⟨C,hC,?_⟩
  intro q hq l hl z hz k hk
  exact fun hu => price q hq l hl z hz k (Or.inl hk) hu

end QG.Scalar.Fields
