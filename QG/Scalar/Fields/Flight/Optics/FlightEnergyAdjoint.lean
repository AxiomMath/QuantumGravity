import QG.Scalar.Fields.Flight.Optics.FlightReciprocalDensity
import QG.Scalar.Geometry.Dirichlet.HamiltonReadings
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Geometry.Flow.Composition

/-! Extend the symplectic adjoint identity from smooth annular directions.
Only the unweighted energy topology is needed on the output legs. -/

noncomputable section

open Filter
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open Geometry.DifferenceProof (mapValid)
open private pair_toAmp_right from QG.Scalar.Geometry.Dirichlet.HamiltonReadings

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {T U : Amp → Amp}

private theorem energy_map_limit (h : BoundedReal T) {u : ℕ → Amp} {v : Amp}
    (hu : ∀ n, Amplitude (u n)) (hv : Amplitude v)
    (hl : Tendsto (fun n => ampLp (u n)) atTop (𝓝 (ampLp v))) :
    Tendsto (fun n => ampLp (T (u n))) atTop (𝓝 (ampLp (T v))) := by
  have hL : L2Limit atTop u v :=
    ⟨hv,Eventually.of_forall hu,(ampLp_tendsto hu hv).mp hl⟩
  exact (ampLp_tendsto (fun n => mapValid h (hu n)) (mapValid h hv)).mpr
    (boundedReal_limit h hL).2.2

/-- The reciprocal derivative falls on a test input in each pairing. -/
theorem flight_energy_adjoint (c : Constants) (hT : BoundedReal T) (hU : BoundedReal U)
    (hs : ∀ v w, Annular v → Annular w →
      (pairAmp (toAmp c (T v)) (toAmp c w)).im = (pairAmp (toAmp c v) (toAmp c (U w))).im)
    {v w : Amp} (hv : Amplitude v) (hv₂ : Amplitude (toAmp c (toAmp c v)))
    (hw : Amplitude w) (hw₂ : Amplitude (toAmp c (toAmp c w))) :
    (pairAmp (toAmp c (T v)) (toAmp c w)).im = (pairAmp (toAmp c v) (toAmp c (U w))).im := by
  obtain ⟨a,ha,ha₀,ha₂⟩ := flight_reciprocal_density c hv hv₂
  obtain ⟨b,hb,hb₀,hb₂⟩ := flight_reciprocal_density c hw hw₂
  have h₁ := pair_tendsto (fun n => mapValid hT (ha n).1.1) (fun n => (hb n).2)
    (mapValid hT hv) hw₂ (energy_map_limit hT (fun n => (ha n).1.1) hv ha₀) hb₂
  have h₂ := pair_tendsto (fun n => (ha n).2) (fun n => mapValid hU (hb n).1.1)
    hv₂ (mapValid hU hw) ha₂ (energy_map_limit hU (fun n => (hb n).1.1) hw hb₀)
  rw [← pair_toAmp_right c (T v),pair_toAmp_right c (toAmp c v)]
  refine tendsto_nhds_unique_of_eventuallyEq ((Complex.continuous_im.tendsto _).comp h₁)
    ((Complex.continuous_im.tendsto _).comp h₂) (Eventually.of_forall fun n => ?_)
  simpa only [Function.comp_apply, pair_toAmp_right] using hs (a n) (b n) (ha n).1 (hb n).1

end QG.Scalar.Fields
