import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareModerate
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStrong
import QG.Scalar.Scattering.RegisteredLowIdentity

/-! The registered forward and inverse radial suppliers. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Scattering
open Canonical LogMass RadialGroup
open private rareReturn_cutoff_sup rareReturn_full_collision_band_count
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount
open private installedCollision_operator_eq from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds

variable {c : Constants} {x : Realized c}

/-- The actual registered radial product and its inverse obey the
homogeneous graph bounds on the same closed positive laboratory interval. -/
theorem closingList_registered_radial_homogeneous {p : Packets x} {A : CollisionData} {f : Factors x}
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low) :
    ∃ d > (0 : ℝ), ClosingListHomogeneous (x := x) f.radial d ∧
      ClosingListHomogeneous (x := x) f.radial.symm d := by
  obtain ⟨G⟩ := hp.gated
  have hB := R.low.shifts.small.1
  obtain ⟨M, hM, hPrice⟩ := rareReturn_full_collision_band_count h (c.mass * R.M.B)
  obtain ⟨D, hD, hCut⟩ := rareReturn_cutoff_sup R.ϑ
  have hOp := installedCollision_operator_eq h g
  have hScreen := occupationRadialCarrier_restScreen x R.ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ))))
  let d := (c.mass * R.M.B)/2
  have hd : 0 < d := half_pos hB
  have hLess : d < c.mass * R.M.B := half_lt_self hB
  refine ⟨d, hd, ?_, ?_⟩
  · intro q hq
    rcases hq.eq_or_lt with rfl | hq
    · have hOne : radialFockEnergySymbol 0 0 = (1 : ℝ → ℂ) := by
        ext e
        simp [radialFockEnergySymbol]
      simp only [hOne]
      refine ⟨1, zero_le_one, fun {u w} _ hw => ?_⟩
      have he : w = u := graphUnique hw (graphOne x.F.energy u)
      exact ⟨f.radial u, graphOne _ _, by simp only [LinearIsometryEquiv.norm_map, he, one_mul, le_rfl]⟩
    obtain ⟨K, hK, hCarry⟩ := rareReturn_reached_radial_carry_homogeneous R G
      h.ratio_eq h.mark_radius hp.rows g hScreen hB hp.half hp.shifts hD hCut hM hq
      (fun n u v hu hn hv => hPrice n u v hu hn (hOp ▸ hv))
    exact ⟨K, hK, fun hu => hCarry (rareReturn_closingSurrounding_lower_projection hLess hu)⟩
  · intro q hq
    obtain ⟨K, hK, hCarry⟩ := rareReturn_closing_radial_inverse_homogeneous R G
      h.ratio_eq h.mark_radius hp.rows g hScreen hB hp.half hp.shifts hD hCut hM hq
      (fun n u v hu hn hv => hPrice n u v hu hn (hOp ▸ hv))
    exact ⟨K, hK, fun hu => hCarry (rareReturn_closingSurrounding_lower_projection hLess hu)⟩

end QG.Scalar.Dynamics.Radiation
