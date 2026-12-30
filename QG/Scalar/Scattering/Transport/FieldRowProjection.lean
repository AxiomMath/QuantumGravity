import QG.Scalar.Scattering.Transport.FieldRowEscape
import QG.Scalar.Scattering.Transport.FieldCutDisjoint
import QG.Scalar.Scattering.Transport.FieldCutSequence
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression

/-! Aggregate the measured body rows at the floor of the physical
assignment. The fixed and moving reserves inherit the same tests. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH Canonical.BindingRanges QG.Scalar.Binding.RowTableCarrier
open private fieldSectorCoordinates from QG.Scalar.Scattering.Transport.FieldSectorPhase

variable {c : Constants} {x : Realized c} {f : Factors x}
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {first : ℕ} (C : Compression M)
    (hE : QG.Scalar.Binding.GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first)
    (hm : max 1024 first ≤ M.first)

include hE in
private theorem fieldCutRows {n : ℕ} (hn : max 1024 first ≤ n)
    (R : ℕ → Bool → Op x.H) (P : Bool → Op x.H)
    (hz : ∀ m < n, ∀ copy, R m copy = 0)
    (hr : ∀ m ≥ n, ∀ copy, Set.range (R m copy) = rowSpan x p m copy univ)
    (hs : ∀ copy v, HasSum (fun m => R m copy v) (P copy v))
    (copy : Bool) : FieldCutAction x (P copy) := by
  intro v hv g k s
  let D (m : ℕ) := if n ≤ m then carrier p c m copy k else ∅
  have hD (m : ℕ) : MeasurableSet (D m) := by
    unfold D
    split
    · exact carrier_measurable p c m copy k
    · exact MeasurableSet.empty
  have hd : Pairwise fun m l => Disjoint (D m) (D l) := by
    intro m l hml
    by_cases h : n ≤ m
    · by_cases h' : n ≤ l
      · simp only [D, h, h', ite_true]
        exact carrier_disjoint p c x hE (hn.trans h) (hn.trans h')
          (fun he => hml (congrArg Prod.fst he)) k
      · simp [D, h']
    · simp [D, h]
  have hrow (m : ℕ) (h : n ≤ m) (j : ℕ) :
      R m copy (v j) ∈ rowSpan x p m copy univ := by
    rw [← hr m h copy]
    exact Set.mem_range_self _
  refine FieldCutTest.of_disjoint (u := fun m j => R m copy (v j)) s D hD hd
    (fun j => hs copy (v j)) (fieldCut_bound_op _ hv) ?_ ?_
  · intro m j
    by_cases h : n ≤ m
    · filter_upwards [fieldRow_carrier (hrow m h j) s] with q hq hnot
      exact not_ne_iff.mp fun hn => hnot (by simpa only [D, h, ite_true] using hq hn)
    · rw [hz m (lt_of_not_ge h) copy]
      filter_upwards [Fields.wave_zero (fieldSectorCoordinates x) k] with q hq _
      exact congrFun hq s
  · intro m
    by_cases h : n ≤ m
    · exact FieldCutTest.of_row ((le_max_left _ _).trans (hn.trans h))
        (fieldCut_bound_op _ hv) (hrow m h) s
    · rw [hz m (lt_of_not_ge h) copy]
      exact FieldCutSequence.zero g k s

open QG.Scalar.Binding QG.Scalar.Binding.RowProjections QG.Scalar.Binding.GlobalTableSpectrum

variable (G : FixedCompression.Inputs p x first)

include G in
theorem FieldCutAction.aggregate (copy : Bool) :
    FieldCutAction x (RowProjections.aggregate x p (floor first) copy) :=
  fieldCutRows G.enclosure le_rfl (row x p (floor first))
    (RowProjections.aggregate x p (floor first))
    (rowBeforeStart x p _) (rowRange x p _) (rowSum x p _ (pairwiseRows p x G.enclosure)) copy

theorem FieldCutAction.movingInput : FieldCutAction x G.moving := by
  have h := (FieldCutAction.aggregate G true).mul G.moving
  rwa [G.below] at h

theorem FieldCutAction.fixedInput : FieldCutAction x G.fixed :=
  (FieldCutAction.aggregate G false).add
    ((FieldCutAction.aggregate G true).sub (FieldCutAction.movingInput G))

include C hE hm

theorem FieldCutAction.rowProjection (copy : Bool) : FieldCutAction x (M.P copy) :=
  fieldCutRows hE hm C.row M.P C.rowBeforeStart C.rowRange C.rowSum copy

theorem FieldCutAction.moving : FieldCutAction x M.moving := by
  have h := (FieldCutAction.rowProjection C hE hm true).mul M.moving
  rwa [M.reserved.2] at h

theorem FieldCutAction.fixed : FieldCutAction x M.fixed := by
  rw [M.pa]
  exact (FieldCutAction.rowProjection C hE hm false).add
    ((FieldCutAction.rowProjection C hE hm true).sub (FieldCutAction.moving C hE hm))

end QG.Scalar.Scattering
