import QG.Scalar.Scattering.Reserves.ReturnedPhysicalCellSplice
import QG.Scalar.Scattering.Reserves.FourReserveSpan

/-! Use the actual two four-leg reserve sequences on the measurable good set. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open RadialDelay CellReserve UpperClock
open BindingSourceBundle (InternalFibre)
open private fourReserveSpanProjection_apply from QG.Scalar.Scattering.Reserves.FourReserveSpan
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile

/-- The local exact projections defining the reserve-excluded polar. -/
structure FourReserveCellPolar (X Z R Q F : Op internalFibreHilbert) (a : ℝ) : Prop where
  trialProjection : IsStarProjection X
  freeProjection : IsStarProjection Z
  reserveProjection : IsStarProjection R
  trialReserve : X * R = R
  freeReserve : Z * R = R
  retained : Q = goodOverlap (X-R) (Z-R)
    (reserveExcludedProjection trialProjection reserveProjection trialReserve)
    (reserveExcludedProjection freeProjection reserveProjection freeReserve) a
  polar : F = fittedPartial (X-R) (Z-R)
    (reserveExcludedProjection trialProjection reserveProjection trialReserve)
    (reserveExcludedProjection freeProjection reserveProjection freeReserve) a

set_option maxHeartbeats 800000 in
/-- Four installed reserve sequences and the exact measurable cell data supply
one Borel family of splice data, without a separate choice of orthonormal bases
for the reserve or of measurable representatives for its projection. -/
theorem exists_measured_fourReserveSpliceData [MeasurableSpace InternalFibre]
    [BorelSpace InternalFibre] (c : Constants) (M : UpperMesh) (ϑ : LogMass.Cutoff)
    (j : ℕ) (s : ℤ) (odd : Bool) {a : ℝ} (ha : 0 < a)
    (X Z Q F : Space3 → Op internalFibreHilbert)
    (hX : ∀ v, Measurable (fun P => X P v)) (hZ : ∀ v, Measurable (fun P => Z P v))
    (hQ : ∀ v, Measurable (fun P => Q P v)) (hF : ∀ v, Measurable (fun P => F P v))
    (hCell : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      FourReserveCellPolar (X P) (Z P) (fourReserveSpanProjection c M ϑ j s odd P) (Q P) (F P) a) :
    ∃ (G : Set Space3) (_ : MeasurableSet G) (D : G → ReserveSpliceData ℂ InternalFibre),
      ReserveSpliceData.MeasurableData D ∧
      (∀ᵐ P : Space3 ∂volume, eligible c M j P →
        ∃ h : P ∈ G, (D ⟨P,h⟩).trial = X P ∧ (D ⟨P,h⟩).target = Z P ∧
          (D ⟨P,h⟩).retained = Q P ∧ (D ⟨P,h⟩).polar = F P) := by
  let : TopologicalSpace.SeparableSpace InternalFibre := internalFibreHilbert.separable
  let R := fourReserveSpanProjection c M ϑ j s odd
  let u (right : Bool) (k : ℕ) := fourReserveInternalColumn c M ϑ j right s odd k
  let μ := (volume : Measure Space3).restrict {P | eligible c M j P}
  let hE := measurableSet_eligible c M j
  have hGood : ∀ᵐ P ∂μ, eligible c M j P ∧ FourReserveCellPolar (X P) (Z P) (R P) (Q P) (F P) a ∧
      (∀ right, Orthonormal ℂ (fun k => u right k P)) ∧
      (∀ k l, ⟪u false k P, u true l P⟫_ℂ = 0) := by
    apply (ae_restrict_iff' hE).mpr
    filter_upwards [hCell, ae_fourReserveInternalColumn_orthonormal c M ϑ j] with P hc ho he
    exact ⟨he, hc he, fun right => (ho he).1 right s odd, (ho he).2 s s odd odd⟩
  obtain ⟨G, hGfull, hG, hGoodOn⟩ := hGood.exists_measurable_mem
  let hP (P : G) := (hGoodOn P P.property).2.1
  let D (P : G) : ReserveSpliceData ℂ InternalFibre :=
    ReserveSpliceData.ofCellPolar (X P) (Z P) (R P) (hP P).trialProjection (hP P).freeProjection
      (hP P).reserveProjection (hP P).trialReserve (hP P).freeReserve ha
      (fun k => u false k P) (fun k => u true k P)
      ((hGoodOn P P.property).2.2.1 false) ((hGoodOn P P.property).2.2.1 true)
      (fourReserveSpanProjection_column c M ϑ j s odd P false)
      (fourReserveSpanProjection_column c M ϑ j s odd P true)
      ((hGoodOn P P.property).2.2.2)
  have hQeq (P : G) : (D P).retained = Q P := (hP P).retained.symm
  have hFeq (P : G) : (D P).polar = F P := (hP P).polar.symm
  have hu (right : Bool) (k : ℕ) : Measurable (u right k) :=
    (fourReserveInternalColumn_stronglyMeasurable c M ϑ j right s odd k).measurable
  refine ⟨G, hG, D, ReserveSpliceData.measurableData_of_fixedVectors (H := internalFibreHilbert) (D := D) ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · exact fun v => (hX v).comp measurable_subtype_coe
  · exact fun v => (hZ v).comp measurable_subtype_coe
  · intro v
    change Measurable (fun P : G => R P v)
    have he (P : G) : R P v = ∑' i : Bool × ℕ, ⟪u i.1 i.2 P, v⟫_ℂ • u i.1 i.2 P :=
      fourReserveSpanProjection_apply c M ϑ j s odd P (hGoodOn P P.property).2.2.1
        (hGoodOn P P.property).2.2.2 v
    simp_rw [he]
    apply Measurable.tsum
    intro i
    have huw : Measurable (fun P : G => u i.1 i.2 P) := (hu i.1 i.2).comp measurable_subtype_coe
    have hi : Measurable (fun P : G => ⟪u i.1 i.2 P, v⟫_ℂ) := huw.inner measurable_const
    exact hi.smul huw
  · intro v
    simp_rw [hQeq]
    exact (hQ v).comp measurable_subtype_coe
  · intro v
    simp_rw [hFeq]
    exact (hF v).comp measurable_subtype_coe
  · exact fun k => (hu false k).comp measurable_subtype_coe
  · have hh : ∀ᵐ P : Space3 ∂volume, eligible c M j P → P ∈ G := (ae_restrict_iff' hE).mp hGfull
    filter_upwards [hh] with P hp he
    refine ⟨hp he, rfl, rfl, hQeq ⟨P,hp he⟩, hFeq ⟨P,hp he⟩⟩

end QG.Scalar.Scattering
