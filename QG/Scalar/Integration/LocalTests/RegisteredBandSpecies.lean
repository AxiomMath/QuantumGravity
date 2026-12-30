import QG.Scalar.Integration.LocalTests.RegisteredBandTests

/-! The last position multiplier of `sp:I:qu:remaining` acts on the lower side of the gap.
Its tensor lift cannot produce a leg on the upper side, even with arbitrary spectators. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open Canonical.CellFrame (decaysOnFree)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {first : ℕ}

/-- The low half of the conversion gap includes its upper endpoint. -/
def speciesBand (c : Constants) (j : ℕ) : Set Space3 :=
  {p | frequency c p ≤ (r j) ^ (-(1/2) : ℝ)}

theorem speciesBand_measurable (c : Constants) (j : ℕ) : MeasurableSet (speciesBand c j) :=
  measurableSet_le (show Measurable (frequency c) from
    measurable_const.mul continuous_norm.measurable) measurable_const

/-- Tensor the compression on the species band with the identity. -/
def speciesLift (c : Constants) (A : ∀ j, Op (bandSpace c (speciesBand c j))) (j : ℕ) :
    Op completedHilbert :=
  bandLift c (speciesBand_measurable c j) (A j)

variable (A : ∀ j, Op (bandSpace c (speciesBand c j)))

theorem speciesLift_self (hA : ∀ j, IsSelfAdjoint (A j)) (j : ℕ) :
    IsSelfAdjoint (speciesLift c A j) :=
  bandLift_selfAdjoint (speciesBand_measurable c j) (hA j)

theorem speciesLift_motion
    (hM : ∀ j ≥ first, ∀ (M : RadialMotion) w, InRegion (base c) (speciesBand c j) w →
      speciesLift c A j (M.act (base c) w) = M.act (base c) (speciesLift c A j w)) :
    ∀ j ≥ first, ∀ M : RadialMotion, Function.Commute (speciesLift c A j) (M.act (base c)) :=
  fun j hj M => band_motion (D := Iic ((r j) ^ (-(1/2) : ℝ))) (speciesBand_measurable c j) _
    (fun _ _ => bandLift_join _ (A j)) M (hM j hj M)

theorem speciesLift_free
    (hFree : ∀ j ≥ first, ∀ out w, InRegion (base c) (speciesBand c j) w →
      Tendsto (fun t => speciesLift c A j ((base c).F.free t w)) (times out) (𝓝 0)) :
    ∀ j ≥ first, decaysOnFree (base c) (speciesLift c A j) :=
  fun j hj => band_free (speciesBand_measurable c j) _
    (fun _ _ => bandLift_join _ (A j)) (hFree j hj)

/-- No position or count assumption is needed for this use of the
multiplier. The strict cut follows from the strict gap of exponents. -/
theorem speciesLift_soft (j : ℕ) (hj : 1 < r j) {u : completedHilbert.E}
    (h : InRegion (base c) {p | frequency c p < (r j)^(-(1/8) : ℝ)} u) :
    InRegion (base c) {p | frequency c p < (r j)^(-(1/8) : ℝ)} (speciesLift c A j u) := by
  let V := {p | frequency c p < (r j)^(-(1/8) : ℝ)}
  have hV : MeasurableSet V := measurableSet_lt
    (show Measurable (frequency c) from measurable_const.mul continuous_norm.measurable)
    measurable_const
  have hgap : speciesBand c j ⊆ V := fun _ hp =>
    lt_of_le_of_lt hp (Real.rpow_lt_rpow_of_exponent_lt hj (by norm_num))
  have hd : speciesBand c j ⊆ Vᶜᶜ := by simpa only [compl_compl] using hgap
  have hv : InRegion (base c) Vᶜᶜ u := by simpa only [compl_compl] using h
  simpa only [compl_compl, speciesLift, V] using
    bandLift_avoids (speciesBand_measurable c j) (A j) hV.compl hd hv

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
