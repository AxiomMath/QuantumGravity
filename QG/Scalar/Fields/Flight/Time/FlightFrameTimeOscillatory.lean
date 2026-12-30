import QG.Scalar.Fields.Flight.Time.FlightFrameTimeOptics
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeIteration
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardBand

/-! Direct-wave time integration on the physical pair. The normalized
frequency fractions range in one compact set for every index in the
positive half-line and both excluded frequency regions. -/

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
set_option maxHeartbeats 3800000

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


/-- The time estimates also test weights independent of the
auxiliary normalized frequency coordinates. -/
theorem FlightFrameTimeRate.forget {E A Ξ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K : Set E} {D : Set A} {q : Ξ → E} {r : Ξ → A} {l : Ξ → ℝ} {b : ℝ}
    {u : Ξ → ℝ → ℂ} (h : FlightFrameTimeRate (K ×ˢ D) (fun x => (q x,r x)) l b m u) :
    FlightFrameTimeRate K q l b m u := by
  refine ⟨h.1,?_⟩
  intro f hf hs
  let pull := fun p : (E × A) × ℝ => (p.1.1,p.2)
  have hp : ContDiff ℝ ∞ pull := contDiff_fst.fst.prodMk contDiff_snd
  exact h.2 (fun p => f (pull p))
    (fun p hp' => (hf (pull p) ⟨hp'.1.1,hp'.2⟩).comp p hp.contDiffAt)
    (fun p hp' => hs p.1 hp'.1)

def flightFrameTimeListen (F : EinsteinFlow c) (x v : Amp) (V : In)
    (W : ℝ → FrameOp) (Q : Param × QuotientPoint → QuotientPoint)
    (q : View) (T l : ℝ) (k : ℤ) (s : ℝ) : Readout :=
  (fourier k (s : AddCircle T) : ℂ) •
    flightFrameTimeTest F x v (flightFrameTimeCut c l) V W (Q (q.1,s,q.2.1)).1

theorem FlightFrameTimeScreen.oscillatory_band (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let S := closedBall center B.r
    let K := flightFrameTimeViews S b
    ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → View) (l z : Ξ → ℝ) (k : Ξ → ℤ) (u : Ξ → Amp),
      (∀ x, q x ∈ K) → (∀ x, 2 ≤ l x) → (∀ x, (z x)^2 ≤ 3*(l x)^2+10) →
      (∀ x, FlightFrameWardBand δ T (k x) (z x) (l x)) →
      (∀ x, AmpCore c (u x)) → (∀ x, normAmp (toAmp c (u x)) ≤ M) →
      let Z := fun x => flightFrameTimeListen F (energyData c (B.z (q x).1)) (u x)
        V (W (q x).1) Q (q x) T (l x) (k x)
      ∀ (P : Poly) (a : Component), FlightFrameTimeRate K q l T m (fun x s =>
        Z x s (Pi.single a (flightFrameTimeCarrier (l x)
          (flightFrameTimeFocus Q (q x,s)).2.1 (q x).2.2.2 P))) := by
  intro W S K
  obtain ⟨hK,δ,hδ,R,hR,curve⟩ := h.optics hτ A
  let γ := flightFrameTimeGap (flightFrameFrequency F χ) Q
  have hg : ContinuousOn γ (K ×ˢ Icc 0 b) := fun u hu =>
    (curve u hu).2.2.1.continuousAt.continuousWithinAt
  obtain ⟨N,upper⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hg
  obtain ⟨ν,hν,D,hD,away,fraction⟩ := flight_frame_ward_band hδ (le_max_right N 0)
  obtain ⟨hI,hSub,hF,hG,_,_,_,_,⟨M₀,L,hL,flow⟩,_⟩ := h
  refine ⟨ν,hν,?_⟩
  intro Ξ q l z k u hq hl hz hk hu hM' Z
  let X := K ×ˢ D
  let B₀ := S ×ˢ Icc (-(τ/2)) (τ/2)
  have hB : IsCompact B₀ := (isCompact_closedBall ..).prod isCompact_Icc
  have hBI : B₀ ⊆ I :=
    fun a ha => hSub ⟨ha.1,abs_lt.mp ((abs_le.mpr ha.2).trans_lt (by linarith only [hτ]))⟩
  let w := fun x => dialCenteredFreq T (k x)
  let d := fun x => (l x)^2 + |w x|
  let r := fun x => ((l x)^2/d x,w x/d x)
  let j := fun x => (q x,r x)
  have hfrac (x) := fraction hT.1 (hl x) (hz x) (k x) (hk x)
  have hj (x) : j x ∈ X := ⟨hq x,(hfrac x).1⟩
  have hd (x) : (l x)^2 ≤ d x := le_add_of_nonneg_right (abs_nonneg _)
  let proj := fun t : (View × (ℝ × ℝ)) × ℝ => (t.1.1,t.2)
  let J := fun t => flightFrameTimeFocus Q (proj t)
  let v := fun t => flightFrameTimeSpeed Q (proj t)
  let gap := fun t => flightFrameTimeGap (flightFrameFrequency F χ) Q (proj t)
  let H := fun t : (View × (ℝ × ℝ)) × ℝ => t.1.2.2 + t.1.2.1 * gap t
  have hproj : ContDiff ℝ ∞ proj := contDiff_fst.fst.prodMk contDiff_snd
  have smooth (t) (ht : t ∈ X ×ˢ Icc 0 T) :=
    curve (proj t) ⟨ht.1.1,ht.2.1,ht.2.2.trans hT.2⟩
  have hH (t) (ht : t ∈ X ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ H t :=
    contDiffAt_fst.snd.snd.add (contDiffAt_fst.snd.fst.mul
      ((smooth t ht).2.2.1.comp t hproj.contDiffAt))
  have hne (t) (ht : t ∈ X ×ˢ Icc 0 T) : H t ≠ 0 := by
    apply away t.1.2 ht.1.2 (gap t) (smooth t ht).2.2.2.2.2.2.2
    have hu := upper (proj t) ⟨ht.1.1,ht.2.1,ht.2.2.trans hT.2⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hu.trans (le_max_left ..)))
  have hJ (t) (ht : t ∈ X ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ J t :=
    (smooth t ht).1.comp t hproj.contDiffAt
  have hJI (t) (ht : t ∈ X ×ˢ Icc 0 T) : (J t).1 ∈ I :=
    hBI (smooth t ht).2.2.2.1
  have hv (t) (ht : t ∈ X ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ v t :=
    (smooth t ht).2.1.comp t hproj.contDiffAt
  have hAll : ∀ (P : Poly) (a : Component), FlightFrameTimeRate X j l T m (fun x s =>
      Z x s (Pi.single a (flightFrameTimeCarrier (l x)
        (J (j x,s)).2.1 (J (j x,s)).2.2 P))) := by
    apply flight_frame_time_iteration_ne (hK.prod hD) hj hT.1 (fun x => one_le_two.trans (hl x))
      hd hI hF.sep hG hJ hJI hv hH hne Z
    intro P a
    obtain ⟨C,hC,test⟩ := flight_frame_time_direct hI hB hBI hF hG (zero_le_one.trans hL)
      hR hM m M₀ P a
    refine ⟨C,hC,?_⟩
    intro x s hs
    obtain ⟨_,_,_,ht,dt,dy,hr,_⟩ := smooth (j x,s) ⟨hj x,hs⟩
    have hp : 1/2 ≤ ‖(q x).2.2.2‖ := (hq x).2.2.2.2
    have hp' : ‖(q x).2.2.2‖ ≤ 2 := mem_closedBall_zero_iff.mp (hq x).2.2.2.1
    exact test (hl x) (flow _ (hq x).1).2 (hu x) (hM' x) dt hr (abs_le.mpr ht.2) ht
      dy _ hp hp' (k x) T ((hfrac x).2.2 (gap (j x,s)))
  exact fun P a => FlightFrameTimeRate.forget (q := q) (r := r) (hAll P a)

theorem FlightFrameTimeScreen.oscillatory (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let S := closedBall center B.r
    let K := flightFrameTimeViews S b
    ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → View) (l z : Ξ → ℝ) (k : Ξ → ℤ) (u : Ξ → Amp),
      (∀ x, q x ∈ K) → (∀ x, 2 ≤ l x) → (∀ x, (z x)^2 ≤ 3*(l x)^2+10) →
      (∀ x, 0 ≤ k x ∨ |dialCenteredFreq T (k x)| < δ*(1+(z x)^2)) →
      (∀ x, AmpCore c (u x)) → (∀ x, normAmp (toAmp c (u x)) ≤ M) →
      let Z := fun x => flightFrameTimeListen F (energyData c (B.z (q x).1)) (u x)
        V (W (q x).1) Q (q x) T (l x) (k x)
      ∀ (P : Poly) (a : Component), FlightFrameTimeRate K q l T m (fun x s =>
        Z x s (Pi.single a (flightFrameTimeCarrier (l x)
          (flightFrameTimeFocus Q (q x,s)).2.1 (q x).2.2.2 P))) := by
  obtain ⟨δ,hδ,test⟩ := h.oscillatory_band hτ A hT hM
  refine ⟨δ,hδ,?_⟩
  intro Ξ q l z k u hq hl hz hk
  exact test q l z k u hq hl hz (fun x => Or.inl (hk x))

end QG.Scalar.Fields
