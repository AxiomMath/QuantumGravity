import QG.Scalar.Integration.SlowRows.RegisteredSlowMaximum
import QG.Scalar.Integration.Placement.RegisteredOccupiedMotion

/-! Field and motion laws for the exact slow maximum projections. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private fittedEnergy_rotate fittedLegEnergy_rotate
  from QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem slowProjection_field (c : Constants) (W : Windows) (Ec : ℝ) (j : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (slowProjection c W Ec j) := by
  unfold slowProjection
  exact shellSetProjection_field c _ _ _ out

theorem slowProjection_group (c : Constants) (W : Windows) (Ec : ℝ) (j : ℕ) (out : Bool) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (slowProjection c W Ec j) := by
  unfold slowProjection
  exact shellSetProjection_group c _ _ _ out

theorem slowProjection_free (c : Constants) (W : Windows) (Ec : ℝ) (j : ℕ)
    (v : (base c).H.E) (t : ℝ) :
    slowProjection c W Ec j ((base c).F.free t v) =
      (base c).F.free t (slowProjection c W Ec j v) := by
  unfold slowProjection
  exact shellSetProjection_free c _ _ _ v t

theorem slowProjection_motion (c : Constants) (W : Windows) (Ec : ℝ) (j : ℕ) (M : RadialMotion) :
    Function.Commute (slowProjection c W Ec j) (M.act (base c)) := by
  unfold slowProjection
  refine shellSetProjection_motion c _ _ _ ?_ M
  intro R n k
  simp only [slowMaximum, Set.mem_ofPred_eq, carrier_isometry, Function.comp_apply,
    fittedEnergy_rotate, fittedLegEnergy_rotate]

/-- The real number cut places the range in the finite count given by its natural ceiling. -/
theorem slowProjection_count (c : Constants) (W : Windows) (Ec : ℝ) (j : ℕ)
    (v : completedHilbert.E) :
    finiteCount (base c) ⌈r j ^ (2 + 1/32 : ℝ)⌉₊ (slowProjection c W Ec j v) := by
  refine (finiteCount_iff _ _).2 ?_
  intro n hn
  have hbound : r j ^ (2 + 1/32 : ℝ) < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn)
  filter_upwards [slowProjection_wave c W Ec j n v] with k hk
  have hout : k ∉ slowMaximum c W Ec j n := fun h => hbound.not_ge h.2.2.2.1
  simp only [hk, hout, ite_false, Pi.zero_apply]


end QG.Scalar.Integration.RegisteredSplitting
