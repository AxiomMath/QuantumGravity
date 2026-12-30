import QG.Scalar.Scattering.Reserves.FourReserveCellSplice
import QG.Scalar.Scattering.Reserves.MeasurableReserveSplice

/-! The fixed-vector measurability interface for the complex cell splice,
with no separate measurability assumption on the adjoint of the polar. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open private countable_hilbertBasis from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBasis

private theorem measurable_adjoint_fixed {A : Type*} [MeasurableSpace A] {H : Hilbert}
    [MeasurableSpace H.E] [BorelSpace H.E] {T : A → Op H}
    (hT : ∀ v, Measurable (fun q => T q v)) (w : H.E) :
    Measurable (fun q => (T q).adjoint w) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H.E
  let : Countable ι := countable_hilbertBasis b
  have h (q : A) : (T q).adjoint w = ∑' i, ⟪T q (b i), w⟫_ℂ • b i := by
    simpa only [b.repr_apply_apply, (T q).adjoint_inner_right] using
      (b.hasSum_repr ((T q).adjoint w)).tsum_eq.symm
  simp_rw [h]
  exact Measurable.tsum (fun i => ((hT (b i)).inner measurable_const).smul measurable_const)

/-- Fixed-vector measurability of the exact retained polar suffices on a
separable Hilbert carrier. The complex splice and its adjoint consequently
use the same measurable cell data. -/
theorem ReserveSpliceData.measurableData_of_fixedVectors {A : Type*} [MeasurableSpace A]
    {H : Hilbert} [MeasurableSpace H.E] [BorelSpace H.E] {D : A → ReserveSpliceData ℂ H.E}
    (hTrial : ∀ v, Measurable (fun q => (D q).trial v))
    (hTarget : ∀ v, Measurable (fun q => (D q).target v))
    (hReserve : ∀ v, Measurable (fun q => (D q).reserve v))
    (hRetained : ∀ v, Measurable (fun q => (D q).retained v))
    (hPolar : ∀ v, Measurable (fun q => (D q).polar v))
    (hFirst : ∀ i, Measurable (fun q => (D q).first i)) :
    ReserveSpliceData.MeasurableData D :=
  ⟨hTrial, hTarget, hReserve, hRetained, hPolar, measurable_adjoint_fixed hPolar, hFirst⟩

end QG.Scalar.Scattering
