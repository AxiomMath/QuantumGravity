import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxPrice
import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxBound
import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageRead
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageSystems
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageSub
import QG.Scalar.Measurements.Stations.Variation.StationLiftOptical
import QG.Scalar.Measurements.Stations.Variation.StationChangeCost

/-! A uniform polynomial bound and continuity on label differences
for the physical odd projection of the Cartesian time moment. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l d : ℝ} {center θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ : ℝ → ℝ}

open private stationChangeCost_angular from QG.Scalar.Measurements.Stations.Variation.StationChangeCost

/-- All frequencies on the outer reading, with one constant before the
mark, mode, frequency, radius and pair of input labels. -/
theorem StationOpticalPair.boxScore (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (V : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (A.large.D θ)))
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hd : 0 < d) (hld : l+d < 2*b) (hψ : StationTimeCutoff J l ψ) :
    ∃ L ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r, ∀ m : ModeIndex, m.type = .odd →
    ∀ k : ℤ,
    let T := fun r w z => stationWaveMomentScore c m
      (flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l ψ k w z r)
    (∀ w z, ContinuousOn (fun r => T r w z) (Ioo 0 d)) ∧
    (∀ r ∈ Ioo 0 d, ∀ w z u v, T r (w-u) (z-v) = T r w z - T r u v) ∧
    ∀ r ∈ Ioo 0 d, ∀ w z, ‖T r w z‖ ≤ L * (1+|(k:ℝ)|)^4 *
      (normAmp (amplitude c.hbar w) + normAmp (amplitude c.hbar z)) := by
  have hb := B.spans.1
  have h₂ := A.large.spans.1
  have he : 2*b < ε := by linarith only [h₂,A.lengths.2]
  have hτ : 0 < τ := (by positivity : 0 < 4*b).trans A.time
  have covers : closedBall center A.large.r ⊆ O := by rw [A.same]; exact A.covers
  have hδ : 2*b/24 ∈ Ioc (0:ℝ) (2*b/24) := ⟨by positivity,le_rfl⟩
  obtain ⟨K,hK,jac⟩ := A.patch.jacobians A.large covers he E hLift hRadius hτ V
    (crossingBand h₂ hδ) (crossingBand_upper h₂ hδ)
  obtain ⟨a,hda,ha⟩ := exists_between (show d < 2*b-l by linarith only [hld])
  have hla : l+a ≤ 2*b := by linarith only [ha]
  have ha₀ := hd.trans hda
  obtain ⟨R,hR,family⟩ := A.outerFamily 4
  obtain ⟨H,hH,assemble⟩ := stationWaveAverageAssembly hl hla hR 4
  obtain ⟨L,hL,price⟩ := stationWaveBoxPrice (C := C) hl.1 ha₀ hla hR hK
  obtain ⟨D,hD,bound⟩ := stationWaveBoxBound hl.1 hH hR hd hda hψ.1 hψ.2.2.1
  refine ⟨D*L,mul_nonneg hD hL,?_⟩
  intro θ hθ m hm k T
  have hθ' : θ ∈ closedBall center A.large.r := by rw [A.same]; exact hθ
  have hAng : 1 ≤ angular m := (by norm_num : (1:ℝ) ≤ 6).trans (stationChangeCost_angular hm)
  obtain ⟨u,v,W,wave,ward,control,read,jets⟩ := family θ hθ
  obtain ⟨X,cone,reading,back⟩ := read (V θ hθ') (hV θ hθ')
  have systems (w z : Label) := assemble wave jets w z m hm hψ.2.2.1
  let Y := fun w z p => (W w m p : ℂ) + Complex.I * (W z m p : ℂ)
  have both (w z : Label) := stationWaveBoxPair hl.1 ha₀ (systems w z).continuous
  have hc (w : Label) := (both w w).1
  obtain ⟨mass,sub⟩ := price (V θ hθ') cone control
    (wave.restrict le_rfl (neg_nonpos.mpr hb.le)) reading (jac θ hθ' cone back) hm hc
  have coeff (r : ℝ) (hr : r ∈ Ioo 0 a) (t : ℝ) (ht : t ∈ Icc 0 l) :
      |u (t,r)| ≤ R ∧ |v (t,r)| ≤ R := by
    have h := (control.bounds (t,r) ht.1 ((add_le_add ht.2 hr.2.le).trans hla)
      hr.1.le).2.2.2 0 (Nat.zero_le _)
    simpa only [stationWaveTime,iteratedDeriv_zero] using h
  have subRadius : Ioo (0:ℝ) d ⊆ Ioo (0:ℝ) a := Ioo_subset_Ioo_right hda.le
  have eq (r : ℝ) (hr : r ∈ Ioo 0 d) (w z : Label) :
      T r w z = stationWaveAverage l k (Y w z) ψ r :=
    (A.averageRead hθ E hLift hRadius hl hla hψ.1 ward (subRadius hr) w z k m hm).symm
  refine ⟨?_,?_,?_⟩
  · intro w z
    exact ((stationWaveAverageContinuous hl.1 k (systems w z).continuous hψ.1.continuous).mono
      (subRadius.trans Ioo_subset_Icc_self)).congr fun r hr => eq r hr w z
  · intro r hr w z w' z'
    rw [eq r hr,eq r hr,eq r hr]
    exact stationWaveAverageSub hl.1 k hc sub hψ.1.continuous (subRadius hr) w z w' z'
  intro r hr w z
  rw [eq r hr]
  obtain ⟨_,_,hg,hg'⟩ := both w z
  have h₁ : 0 ≤ normAmp (amplitude c.hbar w) := Real.sqrt_nonneg _
  have h₂' : 0 ≤ normAmp (amplitude c.hbar z) := Real.sqrt_nonneg _
  exact (bound hAng (systems w z) coeff hg (by positivity)
    (hg'.trans (add_le_add (mass w) (mass z))) k r hr).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
