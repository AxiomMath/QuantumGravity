import QG.Scalar.BlackHoles.Binding.PrivateRegisters.AggregateTableSpectrum
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableCarrier

/-! A single measurable Fock table with the exact per-scale and aggregate
cut identities required by the canonical body assignment. -/

noncomputable section
open scoped Classical ComplexConjugate
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (rowSpan scale)

namespace QG.Scalar.Binding.GlobalTableSpectrum

variable {c : Constants} {b : Radius} (p : Body.Calibration b) (x : Realized c)
  {first : ℕ} (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first)

abbrev floor (first : ℕ) := max 1024 first

/-- The table on the canonical scalar row carriers. -/
def spectrum : Spectrum x.H :=
  (RowTableCarrier.tableObservable p c x enclosure).spectral (RowTableSpectrum.sectors x)

/-- The global shell symbol gives each generating section its exact row price. -/
theorem cutsRow {m : ℕ} (hm : floor first ≤ m) (copy : Bool) :
    RowTableSpectrum.CutsRow p x (RowTableCarrier.tableObservable p c x enclosure) m copy := by
  apply RowTableSpectrum.cutsRow_of_agrees p x _ ((le_max_left 1024 first).trans hm) copy
  intro n hard g w σ h
  exact RowTableCarrier.tableObservable_section p c x enclosure hm h

/-- At every installed scale, the price cut commutes with the row projection
and gives exactly the closed range of filtered sections. -/
theorem row_cuts {m : ℕ} (hm : floor first ≤ m) (copy : Bool) {U : Set ℝ}
    (hU : MeasurableSet U) :
    Commute (RowProjections.row x p (floor first) m copy) ((spectrum p x enclosure).P U) ∧
      Set.range ((spectrum p x enclosure).P U * RowProjections.row x p (floor first) m copy) =
        rowSpan x p m copy U :=
  ⟨RowTableSpectrum.cut_commutes_row_of_cut p x (cutsRow p x enclosure hm copy) hm hU,
    RowTableSpectrum.cut_rowRange_of_cut p x (cutsRow p x enclosure hm copy) hm hU⟩

include enclosure in
theorem pairwiseRows : RowProjections.PairwiseRows x p (floor first) := by
  intro i j hij hi hj u hu v hv
  exact GlobalRowSpans.calibrated_rowSpan_orthogonal p enclosure hi hj hij hu hv

/-- The same table reads both aggregate copy projections at every measurable
price event. The projection depends on the underlying rows and the common
scale floor. -/
theorem aggregate_cuts (apart : RowProjections.PairwiseRows x p (floor first))
    (copy : Bool) {U : Set ℝ} (hU : MeasurableSet U) :
    Commute (RowProjections.aggregate x p (floor first) copy) ((spectrum p x enclosure).P U) ∧
      Set.range ((spectrum p x enclosure).P U * RowProjections.aggregate x p (floor first) copy) =
        Body.spanAt p x (floor first) copy U :=
  ⟨AggregateTableSpectrum.cut_commutes_aggregate p x _ apart copy
      (fun _ hm => cutsRow p x enclosure hm copy) hU,
    AggregateTableSpectrum.cut_aggregateRange p x _ apart copy
      (fun _ hm => cutsRow p x enclosure hm copy) hU⟩


/-- Every bounded real table multiplier intertwines the ordinary Fock mate
on the full Hilbert space. -/
theorem bounded_mate {f : ℝ → ℂ} (hf : IsBoundedBorel f) (hreal : ∀ t, star (f t) = f t) :
    Function.Commute ((spectrum p x enclosure).bounded f) x.θ.boundary.symmetry.mate := by
  let A := RowTableCarrier.tableObservable p c x enclosure
  let S := RowTableSpectrum.sectors x
  let T := x.θ.boundary.symmetry
  intro v
  change (A.spectral S).bounded f (T.mate v) = T.mate ((A.spectral S).bounded f v)
  apply S.ext
  intro n
  have hleft := A.spectral_bounded S hf n (T.mate v)
  have hright := (vacancyFock_wave_mate x.F T ((A.spectral S).bounded f v) n).trans
    (QG.Boson.mateSector_congr (A.spectral_bounded S hf n v))
  filter_upwards [hleft, hright, vacancyFock_wave_mate x.F T v n] with w hleft hright hm
  change x.F.wave n ((A.spectral S).bounded f (T.mate v)) w =
    x.F.wave n (T.mate ((A.spectral S).bounded f v)) w
  change x.F.wave n ((A.spectral S).bounded f (T.mate v)) w =
    f (A.value n w) • x.F.wave n (T.mate v) w at hleft
  rw [hleft, hright, hm]
  funext σ
  change f (A.value n w) * conj (x.F.wave n v (-w) σ) =
    conj (f (A.value n (-w)) * x.F.wave n v (-w) σ)
  have hv : A.value n (-w) = A.value n w := RowTableCarrier.value_neg p c x enclosure n w
  rw [hv, map_mul]
  exact congrArg (fun z : ℂ => z * conj (x.F.wave n v (-w) σ)) (hreal _).symm

end QG.Scalar.Binding.GlobalTableSpectrum
