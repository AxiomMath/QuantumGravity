import QG.Scalar.Measurements.Stations.Optics.StationInverseFlight
import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Canonical.Stations

/-! Uniform registered transport and strong inverse velocities on
the entire time interval used by the writer and all fitted readers. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof QG.Scalar.Fields
open private tangent_inverse_agrees from QG.Scalar.Fields.Peierls.WaitMarkedTangent

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {χ : Test} {b : ℝ}
  {H : Harmonics} {P : Prior e χ b H}

theorem stationPrior_regular (θ : P.box) : Canonical.Regular e [(P.z θ.val,P.time)] :=
  (P.D θ.val).regular.2.2.2.2.2.2.2 _ (P.future.2 _ θ.property ⟨P.future.1.le,le_rfl⟩)

/-- The very same singleton at every prefix gives the uniform bounds
on both maps. No new choice of tangent is needed at a fitted member. -/
theorem stationPrior_transport (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ B ≥ 1, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H} (θ : P.box),
      let z := P.z θ.val
      let R := fun t => S [(z,t)]
      (∀ t ∈ Icc 0 P.time, TangentBound B (R t) ∧
        ∀ v, AmpCore c v → (R t).direct (toAmp c v) =ᵐ[volume]
          toAmp c (F.tangent (energyData c z) v t)) ∧
      ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).direct a)) (Icc 0 P.time) := by
  obtain ⟨B,hB,h⟩ := hF.singletons
  refine ⟨B,hB,?_⟩
  intro χ b H P θ
  obtain ⟨U,hU,hc⟩ := h (stationPrior_regular θ)
  rw [uIcc_of_le P.future.1.le] at hU hc
  refine ⟨fun t ht => ⟨⟨hB,fun f hf => ?_⟩,(hU t ht).2.2⟩,hc⟩
  have hd := (hU t ht).2.1 f hf
  have hi := tangent_inverse_agrees (fun z => (hU t ht).2.1 _ (amplitude_valid c.quantum z)) hf
  exact ⟨(normCongr hd).le.trans (((hU t ht).1.2 f hf).1),
    (normCongr hi).le.trans (((hU t ht).1.2 f hf).2)⟩

theorem stationPrior_interval (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box) :
    ∃ K T, P.time ≤ T ∧ F.TangentInterval K (energyData c (P.z θ.val)) T := by
  obtain ⟨K,_,hI⟩ := hF.intervals
  obtain ⟨hz,δ,hδ,hSize,hT⟩ :=
    regular_restart e (stationPrior_regular θ) (i := 0) (by simp)
  simp only [Canonical.restart, List.take_zero, Canonical.follow, List.foldl_nil, List.getElem?_cons_zero,
    Option.getD_some, zero_add, waitTime, abs_of_pos P.future.1] at hz hSize hT
  exact ⟨K,F.time/δ,hT.trans (div_le_div_of_nonneg_right hF.time hδ.1.le),hI hδ hz hSize⟩

theorem stationPrior_derivative (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box)
    {t : ℝ} (ht : t ∈ Ioo 0 P.time) {f : Amp} (hf : Amplitude f)
    (hs : SmoothEnergy (toEnergy c f)) :
    let z := P.z θ.val
    let R := fun u => S [(z,u)]
    L2Limit (𝓝[≠] (0 : ℝ)) (fun s => s⁻¹ • ((R (t+s)).inverse f - (R t).inverse f))
      (stationInverseVelocity F (energyData c z) R t f) := by
  obtain ⟨B,hB,h⟩ := stationPrior_transport hF
  obtain ⟨K,T,hT,hI⟩ := stationPrior_interval hF θ
  exact stationInverse_derivative hI (neg_nonpos.mpr (P.future.1.le.trans hT)) hT _
    hB (fun u hu => ((h θ).1 u hu).1) (fun u hu => ((h θ).1 u hu).2) (h θ).2 ht hf hs

end QG.Scalar.Measurements.Stations
