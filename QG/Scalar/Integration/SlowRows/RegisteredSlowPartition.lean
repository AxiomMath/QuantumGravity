import QG.Scalar.Integration.LocalTests.RegisteredColourVisible
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor

/-! Sharp annular occupation sectors resolve the identity at finite total count. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- On a vector with at most n particles, the sharp annular counts from zero
through n give a finite decomposition into the original spectral sectors. -/
theorem slow_annular_partition {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {n : ℕ} {x : completedHilbert.E} (hx : finiteCount (base c) n x) :
    let N := (relativeEntry_countBandNumber V hV).spectral completedSectors
    (∑ m ∈ Finset.range (n + 1), N.P {(m : ℝ)} x) = x := by
  intro N
  let A := relativeEntry_countBandNumber V hV
  let y (m : ℕ) : completedHilbert.E := N.P {(m : ℝ)} x
  change (∑ m ∈ Finset.range (n + 1), y m) = x
  apply completedSectors.ext
  intro q
  have hEach (m : ℕ) :
      ∀ᵐ k ∂volume, completedSectors.wave q (y m) k =
        if A.value q k ∈ ({(m : ℝ)} : Set ℝ) then completedSectors.wave q x k else 0 :=
    A.spectral_event completedSectors _ (measurableSet_singleton _) q x
  have hSum := Fields.wave_sum completedSectors (Finset.range (n + 1)) y q
  by_cases hq : q ≤ n
  · filter_upwards [hSum, ae_all_iff.mpr hEach] with k hk hm
    let d := ((Finset.univ : Finset (Fin q)).filter fun i => k i ∈ V).card
    have hd : d ≤ q := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin q)
    have hmem : d ∈ Finset.range (n + 1) :=
      Finset.mem_range_succ_iff.mpr (hd.trans hq)
    have hValue : A.value q k = (d : ℝ) := by
      simp [A, d, relativeEntry_countBandNumber, Finset.sum_boole]
    have hPoint (m : ℕ) : completedSectors.wave q (y m) k =
        if m = d then completedSectors.wave q x k else 0 := by
      simpa only [hValue, Set.mem_singleton_iff, Nat.cast_inj, eq_comm] using hm m
    rw [hk]
    simp only [Finset.sum_apply, hPoint, Finset.sum_ite_eq', hmem, ite_true]
  · have hZero := (finiteCount_iff (x := base c) n x).mp hx q (lt_of_not_ge hq)
    change completedSectors.wave q x =ᵐ[volume] 0 at hZero
    filter_upwards [hSum, ae_all_iff.mpr hEach, hZero] with k hk hm hz
    change completedSectors.wave q x k = (0 : Spins q → ℂ) at hz
    rw [hk]
    simp only [Finset.sum_apply, hm, hz, ite_self, Finset.sum_const_zero]


end QG.Scalar.Integration.RegisteredSplitting
