import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxJet
import QG.Scalar.Fields.Flight.Columns.FlightFrameFreeJet

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

theorem flight_frame_aux_read (T : Jet →L[ℝ] ℝ) (c : Constants) (w : Aux) (x : Space3) :
    let L := T.comp flightFrameAuxJet
    T ((baseDensityValues c 0 w x).coords - flatValues.coords,
        (baseDensityRates c 0 w x).entry) =
      ∑ i, (L (Pi.single (.inl i) 1) * auxiliarySlot w i x +
        ∑ k, L (Pi.single (.inr (i,k)) 1) * partialD (auxiliarySlot w i) k x) := by
  intro L
  rw [flight_frame_aux_direction c w x]
  change L (auxiliaryJetAt w x) = _
  conv_lhs => rw [pi_single_expand (auxiliaryJetAt w x)]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, auxiliaryJetAt, auxiliaryJet,
    Finset.sum_add_distrib, mul_comm]

theorem flight_frame_free_read (T : Jet →L[ℝ] ℝ) (c : Constants) {w : Amp}
    (hw : SmoothEnergy w) (x : Space3) :
    let L := T.comp (flightFrameFreeJet c)
    T ((baseDensityValues c w 0 x).coords - flatValues.coords,
        (baseDensityRates c w 0 x).entry) =
      ∑ i, (L (Pi.single i 1,0,0) * position w i x +
        (L (0,Pi.single i 1,0) * velocity w i x +
        ∑ k, L (0,0,Pi.single k (Pi.single i 1)) * partialD (position w i) k x)) := by
  intro L
  rw [flight_frame_free_direction c hw x]
  let p : Component → ℝ := fun i => position w i x
  let v : Component → ℝ := fun i => velocity w i x
  let d : Axis → Component → ℝ := fun k i => partialD (position w i) k x
  change L (p, v, d) = _
  have hExpand :
      (p, v, d) = ∑ i : Component,
        (p i • ((Pi.single i 1, 0, 0) : (Component → ℝ) ×
          (Component → ℝ) × (Axis → Component → ℝ)) +
        (v i • (0, Pi.single i 1, 0) + ∑ k : Axis, d k i • (0, 0, Pi.single k (Pi.single i 1)))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero, zero_add, add_zero] using pi_single_expand p
    · simpa only [Prod.snd_sum, Prod.fst_sum, Prod.snd_add, Prod.fst_add,
        Prod.smul_snd, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        zero_add, add_zero] using pi_single_expand v
    · funext k i
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite, -Fintype.sum_sum_type]
  rw [hExpand]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, mul_comm, p, v, d]

end QG.Scalar.Fields
