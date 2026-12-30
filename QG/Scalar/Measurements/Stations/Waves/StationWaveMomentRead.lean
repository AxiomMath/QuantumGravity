import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentScore
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentColumn
import QG.Scalar.Measurements.Stations.Waves.StationWaveObserver

/-! Characterize the installed real-linear observer by the physical complex time average.
-/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {center θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ : ℝ → ℝ}

/-- Read both physical directions together before projecting the odd harmonic. -/
theorem StationOpticalPair.momentRead (A : StationOpticalPair B (2*b) ε cap O Q)
    (hθ : θ ∈ closedBall center B.r)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hψ : ContDiff ℝ ∞ ψ)
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (wave : StationWaveWard (2*b) (-b) u v W)
    (ward : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W)
    {r : ℝ} (hr : r ∈ Ioo 0 b) (w z : Label) (k : ℤ) (m : ModeIndex) (hm : m.type = .odd) :
    let V := flightFrameTimeMoment e (B.z θ) (fun s => Q (θ,s)) l ψ k w z r
    (∀ i, ContDiff ℝ ∞ (V i)) ∧
      stationWaveTimeColumn l ψ (W w m) k r + Complex.I * stationWaveTimeColumn l ψ (W z m) k r =
        (Real.sqrt l)⁻¹ • stationWaveMomentScore c m V := by
  have hSlice := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ (B.covers hθ)] at hSlice
  obtain ⟨S⟩ := hSlice
  have he : b < ε := by linarith only [B.spans.1,A.lengths.2]
  obtain ⟨smooth,read⟩ := flight_frame_time_moment ward S E hLift hRadius he hl hψ k w z hr
  have cont (a : Label) : ContinuousOn (fun s => W a m (s,r)) (Icc 0 l) := by
    intro s hs
    have h₀ : -b ≤ s := (neg_nonpos.mpr B.spans.1.le).trans hs.1
    have h₁ : s+r ≤ 2*b := by rw [two_mul]; exact add_le_add (hs.2.trans hl.2.le) hr.2.le
    have ht : ContinuousAt (fun t : ℝ => (t,r)) s :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (((wave a m hm).regular (s,r) h₀ h₁ hr.1).continuousAt.comp
      (f := fun t : ℝ => (t,r)) (x := s) ht).continuousWithinAt
  refine ⟨smooth,?_⟩
  rw [stationWaveMomentColumn hl.1 hψ.continuous k (cont w) (cont z), read m hm]
  rfl

/-- At each label pair the two normalized observer columns agree
almost everywhere with the full complex time moment. -/
theorem StationOpticalPair.momentObserver (A : StationOpticalPair B (2*b) ε cap O Q)
    (hθ : θ ∈ closedBall center B.r)
    {C : ℝ} (V : Inverse modes (B.D θ) true C)
    (V₁ : Inverse modes (A.large.D θ) true C)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ)
    (i : ModeIndex × ℤ) (hi : i.1.type = .odd) (w z : Label) :
    let Z := stationWaveObserver B Q l ψ θ i
    let T := fun a => Z (amplitudePoint (amplitude_valid c.quantum a))
    let U := flightFrameTimeMoment e (B.z θ) (fun s => Q (θ,s)) l ψ i.2 w z
    (∀ r ∈ Ioo 0 b, ∀ j, ContDiff ℝ ∞ (U r j)) ∧
      ⇑(T w + Complex.I • T z) =ᵐ[volume] (Ioo (0:ℝ) b).indicator
        (fun r => (Real.sqrt l)⁻¹ • stationWaveMomentScore c i.1 (U r)) := by
  intro Z T U
  obtain ⟨_,_,family⟩ := A.timeFamily
  obtain ⟨_,_,W,_,wave,ward⟩ := family θ hθ
  have read := (A.observer hθ V V₁ hV hV₁ hl.1 hl.2 hψ ward i hi Z).mp rfl
  have eq := fun r hr => A.momentRead hθ E hLift hRadius hl hψ.1 wave ward
    (r := r) hr w z i.2 i.1 hi
  refine ⟨fun r hr => (eq r hr).1,?_⟩
  filter_upwards [Lp.coeFn_add (T w) (Complex.I • T z),Lp.coeFn_smul Complex.I (T z),
    read w,read z,Measure.ae_ne (volume : Measure ℝ) b] with r hadd hsmul hw hz hne
  change T w r = _ at hw
  change T z r = _ at hz
  simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hw, hz, smul_eq_mul]
  by_cases hr : r ∈ Ioc (0:ℝ) b
  · have h₀ : r ∈ Ioo (0:ℝ) b := ⟨hr.1,lt_of_le_of_ne hr.2 hne⟩
    rw [indicator_of_mem hr,indicator_of_mem hr,indicator_of_mem h₀]
    exact (eq r h₀).2
  · have h₀ : r ∉ Ioo (0:ℝ) b := fun h => hr (Ioo_subset_Ioc_self h)
    rw [indicator_of_notMem hr,indicator_of_notMem hr,indicator_of_notMem h₀,mul_zero,add_zero]

end QG.Scalar.Measurements.Stations
