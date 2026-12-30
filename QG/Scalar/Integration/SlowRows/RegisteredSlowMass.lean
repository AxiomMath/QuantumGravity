import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicAnnularForm

/-! Exact annular mass and the integrated one-mode square bound at sharp count. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields
open private regularSector_mass_sum from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairCarrier
open private countOuterRow from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

/-- On the sharp annular count the full labelled sector sum is the count
times the squared Fock norm. -/
theorem slow_annular_mass {H : Hilbert} (S : Sectors H) {ann : Set Space3}
    (ha : MeasurableSet ann) (M : ℕ) (u : H.E)
    (hu : ((relativeEntry_countBandNumber ann ha).spectral S).P {(M : ℝ)} u = u) :
    HasSum (fun n => wickVertexDyadic_annularSectorMass S ha n u) ((M : ℝ) * ‖u‖^2) := by
  refine ((regularSector_mass_sum S u).mul_left (M : ℝ)).congr_fun fun n => ?_
  rw [← sector_integral_sq (S.valid n u), ← integral_const_mul]
  unfold wickVertexDyadic_annularSectorMass
  apply integral_congr_ae
  let N := relativeEntry_countBandNumber ann ha
  have h := N.spectral_event S {(M : ℝ)} (measurableSet_singleton _) n u
  change (N.spectral S).P {(M : ℝ)} u = u at hu
  rw [hu] at h
  have hp := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell n)))
    (ν := (Measure.count : Measure (Spins n)))
  filter_upwards [hp.ae h] with x hx
  change S.wave n u x.1 =
    (if N.value n x.1 ∈ ({(M : ℝ)} : Set ℝ) then S.wave n u x.1 else 0) at hx
  change N.value n x.1 * ‖S.wave n u x.1 x.2‖^2 = (M : ℝ) * ‖S.wave n u x.1 x.2‖^2
  by_cases hk : N.value n x.1 ∈ ({(M : ℝ)} : Set ℝ)
  · rw [mem_singleton_iff.mp hk]
  · have hz : S.wave n u x.1 x.2 = 0 := congrFun (hx.trans (ite_eq_right hk)) x.2
    simp [hz]

/-- Sum the integrated square of the translated annihilation over the
original spectator sectors, with the exact annular count on the input. -/
theorem slow_annular_rows {H : Hilbert} (S : Sectors H) {ann : Set Space3}
    (ha : MeasurableSet ann) (M : ℕ) (u : H.E)
    (hu : ((relativeEntry_countBandNumber ann ha).spectral S).P {(M : ℝ)} u = u)
    {f : Amp} (hf : Amplitude f) {B : ℝ}
    (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ B) (hSupp : ∀ k ∉ ann, ∀ i, f k i = 0) :
    Summable (fun n => ∫ b, ‖countOuterRow S n hf u b‖^2) ∧
      (∑' n, ∫ b, ‖countOuterRow S n hf u b‖^2) ≤
        (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * B^2) * ((M : ℝ) * ‖u‖^2) := by
  let C := (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * B^2)
  let mass (n : ℕ) := C * wickVertexDyadic_annularSectorMass S ha n u
  have hm : HasSum mass (C * ((M : ℝ) * ‖u‖^2)) :=
    (slow_annular_mass S ha M u hu).mul_left C
  have hi : Function.Injective (1 + · : ℕ → ℕ) := fun _ _ => Nat.add_left_cancel
  have hs : Summable (fun n => mass (1+n)) := hm.summable.comp_injective hi
  have hRow (n : ℕ) : (∫ b, ‖countOuterRow S n hf u b‖^2) ≤ mass (1+n) :=
    wickVertexDyadic_annularRow S ha n hf hSup hSupp u
  have hSum := Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) hRow hs
  refine ⟨hSum, (hSum.tsum_le_tsum hRow hs).trans ?_⟩
  have hC : 0 ≤ C := by unfold C; positivity
  exact hm.tsum_eq ▸ hs.tsum_le_tsum_of_inj (1 + ·) hi
    (fun n _ => mul_nonneg hC (wickVertexDyadic_annularSectorMass_nonneg S ha n u))
    (fun _ => le_rfl) hm.summable

end QG.Scalar.Integration.RegisteredSplitting
