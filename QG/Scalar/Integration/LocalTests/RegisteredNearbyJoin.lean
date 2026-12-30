import QG.Scalar.Integration.LocalTests.RegisteredNearbyBand
import QG.Scalar.Integration.LocalTests.RegisteredNearbySlices

/-! Read the tensor lift on each exact occupation. The two scalar
products below use the true active and spectator counts, including
a vacuum on either side of the split. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Boson Fields Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open RegisteredSplitting.ColourSeries
open Canonical.RadialDelay (Bump)
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private split_exp from QG.Scalar.Integration.LocalTests.RegisteredBandLift

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V) (g : Bump) (D : ℝ)

include hV in
private theorem bandScreen_inner {v : (base c).H.E} (hv : InRegion (base c) V v)
    (w : (base c).H.E) :
    ⟪v, bandScreen c V w⟫_ℂ = ⟪v, w⟫_ℂ := by
  let K := sharpOffBand (housingSectors (base c)) Vᶜ
  have hm : v ∈ K := (right hV hv).property
  change ⟪v, K.starProjection w⟫_ℂ = _
  rw [← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr hm]

private theorem nearbyLift_joint {a b v w : (base c).H.E}
    (ha : InRegion (base c) Vᶜ a) (hb : InRegion (base c) V b)
    (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w) (p q : ℕ) :
    ⟪join hV ha hb, nearbyLift c hV g D (join hV
      (inRegion_project hv ShellObservable.number (measurableSet_singleton (q : ℝ)))
      (inRegion_project hw ShellObservable.number (measurableSet_singleton (p : ℝ))))⟫_ℂ =
        ⟪b, nearbySector (base c) g p D w⟫_ℂ * ⟪a, (base c).F.number.P {(q : ℝ)} v⟫_ℂ := by
  let hvq := inRegion_project hv ShellObservable.number (measurableSet_singleton (q : ℝ))
  let hwp := inRegion_project hw ShellObservable.number (measurableSet_singleton (p : ℝ))
  obtain ⟨hz, he⟩ := bandLift_join hV (nearbyBand c V g D) hvq hwp
  unfold nearbyLift
  rw [he]
  refine (join_inner hV ha hb hvq hz).trans ?_
  rw [mul_comm]
  refine congrArg (· * ⟪a, (base c).F.number.P {(q : ℝ)} v⟫_ℂ) ?_
  change ⟪b, nearbyLift c hV g D ((base c).F.number.P {(p : ℝ)} w)⟫_ℂ = _
  have hp : nearbyFull (base c) g D ((base c).F.number.P {(p : ℝ)} w) =
      nearbySector (base c) g p D w := DFunLike.congr_fun (nearbyFull_cut (base c) g D p) w
  have hread : nearbyLift c hV g D ((base c).F.number.P {(p : ℝ)} w) =
      bandScreen c V (nearbySector (base c) g p D w) :=
    (nearbyLift_read hV g D hwp).trans (congrArg (bandScreen c V) hp)
  rw [hread]
  exact bandScreen_inner hV hb _

/-- Exact count readback of the lift on two full coherent inputs. -/
theorem nearbyLift_coherent (c : Constants) (n : ℕ) {u v : Amp} (hu : Amplitude u)
    (hv : Amplitude v) :
    let x := base c
    ⟪x.F.expVec u, nearbyLift c hV g D (x.F.number.P {(n : ℝ)} (x.F.expVec v))⟫_ℂ =
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal n,
        ⟪x.F.expVec (V.indicator u), nearbySector x g z.1 D (x.F.expVec (V.indicator v))⟫_ℂ *
        ⟪x.F.expVec (Vᶜ.indicator u), x.F.number.P {(z.2 : ℝ)} (x.F.expVec (Vᶜ.indicator v))⟫_ℂ := by
  dsimp only
  obtain ⟨ha, hb, he⟩ := split_exp c hV hu
  obtain ⟨hy, hw, hf⟩ := split_exp c hV hv
  let T : Op (base c).H := nearbyLift c hV g D
  change ⟪(base c).F.expVec u, T ((base c).F.number.P {(n : ℝ)} ((base c).F.expVec v))⟫_ℂ = _
  rw [he, hf, join_number, map_sum T, inner_sum]
  exact Finset.sum_congr rfl fun z _ => nearbyLift_joint hV g D ha hb hy hw z.1 z.2

end QG.Scalar.Integration.RegisteredNearby
