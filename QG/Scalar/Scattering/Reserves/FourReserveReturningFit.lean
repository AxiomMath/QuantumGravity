import QG.Scalar.Scattering.Reserves.MeasuredFourReserveCellSplice
import QG.Scalar.Scattering.Reserves.FourReserveSpanMate
import QG.Scalar.Scattering.Reserves.ReturningOverlapPolar

/-! A returning four-reserve splice with its prescribed polar obtained from
the two cell cuts. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open RadialDelay CellReserve UpperClock BindingSourceBundle
open private fourReserveSpanProjection_apply from QG.Scalar.Scattering.Reserves.FourReserveSpan
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile
open private conjugateInternal_sub' from QG.Scalar.Scattering.Reserves.ReturningOverlapPolar

local notation "K" => internalFibreHilbert

set_option maxHeartbeats 900000 in
/-- The measurable physical cuts and their returning conjugation supply the
measurable returning splice of the exact reserve-excluded polar. The two
common reserve inclusions and the class support are required only almost
everywhere on the eligible physical momentum region. -/
theorem exists_measured_returningFourReserveFit [MeasurableSpace InternalFibre]
    [BorelSpace InternalFibre] (c : Constants) (M : UpperMesh) (ϑ : LogMass.Cutoff)
    (j : ℕ) (s : ℤ) (odd : Bool) {a : ℝ} (ha : 0 < a)
    (X Z : Space3 → Op K)
    (hX : ∀ v, Measurable (fun P => X P v)) (hZ : ∀ v, Measurable (fun P => Z P v))
    (hCut : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let R := fourReserveSpanProjection c M ϑ j s odd P
      IsStarProjection (X P) ∧ IsStarProjection (Z P) ∧ X P * R = R ∧ Z P * R = R)
    (hMate : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      conjugateInternal (X (-P)) = X P ∧ conjugateInternal (Z (-P)) = Z P)
    (hClass : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let C := (physicalAxialAction P).classProjection (-s) odd
      C * X P = X P ∧ C * Z P = Z P) :
    ∃ Q F L : Space3 → Op K,
      (∀ v, Measurable (fun P => Q P v) ∧ Measurable (fun P => F P v)) ∧
      (∀ w : Space3 → InternalFibre, Measurable w →
        Measurable (fun P => L P (w P)) ∧ Measurable (fun P => (L P).adjoint (w P))) ∧
      (∀ P : Space3, P ≠ 0 → ∀ v : InternalFibre,
        L (-P) (internalFibreMate v) = internalFibreMate (L P v)) ∧
      (∀ᵐ P : Space3 ∂volume, eligible c M j P →
        let C := (physicalAxialAction P).classProjection (-s) odd
        FourReserveCellPolar (X P) (Z P) (fourReserveSpanProjection c M ϑ j s odd P)
          (Q P) (F P) a ∧
        (L P).adjoint * L P = X P ∧ L P * (L P).adjoint = Z P ∧
        L P * Q P = F P ∧ L P * C = L P ∧ C * L P = L P) := by
  let : TopologicalSpace.SeparableSpace InternalFibre := internalFibreHilbert.separable
  let R := fourReserveSpanProjection c M ϑ j s odd
  let u (b : Bool) (k : ℕ) := fourReserveInternalColumn c M ϑ j b s odd k
  let E := {P | eligible c M j P}
  have hE : MeasurableSet E := measurableSet_eligible c M j
  have hGood : ∀ᵐ P ∂(volume.restrict E), eligible c M j P ∧
      (IsStarProjection (X P) ∧ IsStarProjection (Z P) ∧ X P * R P = R P ∧ Z P * R P = R P) ∧
      (∀ b, Orthonormal ℂ (fun k => u b k P)) ∧
      (∀ k l, ⟪u false k P, u true l P⟫_ℂ = 0) := by
    apply (ae_restrict_iff' hE).mpr
    filter_upwards [hCut, ae_fourReserveInternalColumn_orthonormal c M ϑ j] with P hc ho he
    exact ⟨he, hc he, fun b => (ho he).1 b s odd, (ho he).2 s s odd odd⟩
  obtain ⟨G, hGfull, hG, hOn⟩ := hGood.exists_measurable_mem
  have hR (P : Space3) := fourReserveSpanProjection_isStarProjection c M ϑ j s odd P
  have hRm (v : InternalFibre) : Measurable (fun P : G => R P v) := by
    have he (P : G) : R P v = ∑' i : Bool × ℕ, ⟪u i.1 i.2 P, v⟫_ℂ • u i.1 i.2 P :=
      fourReserveSpanProjection_apply c M ϑ j s odd P (hOn P P.property).2.2.1
        (hOn P P.property).2.2.2 v
    simp_rw [he]
    apply Measurable.tsum
    intro i
    have hu : Measurable (fun P : G => u i.1 i.2 P) :=
      (fourReserveInternalColumn_stronglyMeasurable c M ϑ j i.1 s odd i.2).measurable.comp
        measurable_subtype_coe
    have hi : Measurable (fun P : G => ⟪u i.1 i.2 P, v⟫_ℂ) := hu.inner measurable_const
    exact hi.smul hu
  let diff (U : Space3 → Op K) (P : Space3) : Op K := if P ∈ G then U P - R P else 0
  have diff_measurable (U : Space3 → Op K)
      (hU : ∀ v, Measurable (fun P => U P v)) (v : InternalFibre) :
      Measurable (fun P => diff U P v) := by
    have he : (fun P => diff U P v) =
        Function.extend Subtype.val (fun P : G => U P v - R P v) (fun _ => 0) := by
      funext P
      by_cases hp : P ∈ G
      · simp only [diff, ite_eq_left hp, sub_apply]
        exact (Function.Injective.extend_apply Subtype.val_injective
          (fun q : G => U q v - R q v) (fun _ : Space3 => (0 : InternalFibre)) (⟨P, hp⟩ : G)).symm
      · have hn : P ∉ range ((↑) : G → Space3) := by simpa using hp
        simp only [diff, ite_eq_right hp, Function.extend_apply' _ _ _ hn, zero_apply]
    rw [he]
    exact (MeasurableEmbedding.subtype_coe hG).measurable_extend
      (((hU v).comp measurable_subtype_coe).sub (hRm v)) measurable_const
  have hx (P : Space3) : CellFrame.IsProjection (diff X P) := by
    by_cases hp : P ∈ G
    · simp only [diff, ite_eq_left hp]
      exact reserveExcludedProjection (hOn P hp).2.1.1 (hR P) (hOn P hp).2.1.2.2.1
    · simp only [diff, ite_eq_right hp]
      exact ⟨show star (0 : Op K) = 0 from star_zero _, mul_zero _⟩
  have hz (P : Space3) : CellFrame.IsProjection (diff Z P) := by
    by_cases hp : P ∈ G
    · simp only [diff, ite_eq_left hp]
      exact reserveExcludedProjection (hOn P hp).2.1.2.1 (hR P) (hOn P hp).2.1.2.2.2
    · simp only [diff, ite_eq_right hp]
      exact ⟨show star (0 : Op K) = 0 from star_zero _, mul_zero _⟩
  let Q (P : Space3) := goodOverlap (diff X P) (diff Z P) (hx P) (hz P) a
  let F (P : Space3) := fittedPartial (diff X P) (diff Z P) (hx P) (hz P) a
  have hQ := measurable_goodOverlap_of_fixedVectors _ _ hx hz (diff_measurable X hX) (diff_measurable Z hZ) ha
  have hF := measurable_fittedPartial_of_fixedVectors _ _ hx hz (diff_measurable X hX) (diff_measurable Z hZ) ha
  have hg : ∀ᵐ P : Space3 ∂volume, eligible c M j P → P ∈ G := (ae_restrict_iff' hE).mp hGfull
  have hCell : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      FourReserveCellPolar (X P) (Z P) (R P) (Q P) (F P) a := by
    filter_upwards [hg] with P h he
    obtain ⟨hp, hq, hr, hs⟩ := (hOn P (h he)).2.1
    exact ⟨hp, hq, hR P, hr, hs, by simp only [Q, diff, ite_eq_left (h he)],
      by simp only [F, diff, ite_eq_left (h he)]⟩
  obtain ⟨G', hG', D, hD, hData⟩ :=
    exists_measured_fourReserveSpliceData c M ϑ j s odd ha X Z Q F hX hZ hQ hF hCell
  have hAllMate : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      conjugateInternal (X (-P)) = X P ∧ conjugateInternal (Z (-P)) = Z P ∧
      conjugateInternal (Q (-P)) = Q P ∧ conjugateInternal (F (-P)) = F P := by
    have hNeg := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hg
    filter_upwards [hg, hNeg, hMate, ae_fourReserveSpanProjection_mate c M ϑ j]
      with P hp hn hm hr he
    have he' : eligible c M j (-P) := by simpa only [eligible, neg_ne_zero, norm_neg] using he
    obtain ⟨hxm, hzm⟩ := hm he
    have hrm : conjugateInternal (R (-P)) = R P := hr he s odd
    have hDiffX : conjugateInternal (diff X (-P)) = diff X P := by
      simp only [diff, ite_eq_left (hp he), ite_eq_left (hn he'), conjugateInternal_sub', hxm, hrm]
    have hDiffZ : conjugateInternal (diff Z (-P)) = diff Z P := by
      simp only [diff, ite_eq_left (hp he), ite_eq_left (hn he'), conjugateInternal_sub', hzm, hrm]
    exact ⟨hxm, hzm, conjugateInternal_overlap _ _ _ _ (hx (-P)) (hz (-P)) (hx P) (hz P)
      hDiffX hDiffZ ha⟩
  obtain ⟨L, hm, he, hSpec⟩ :=
    exists_measurable_returningPhysicalCellSplice c M j (-s) odd hG' D hD X Z Q F hData hAllMate hClass
  refine ⟨Q, F, L, fun v => ⟨hQ v, hF v⟩, hm, he, ?_⟩
  filter_upwards [hCell, hSpec] with P hc hs hp
  exact ⟨hc hp, hs hp⟩


end QG.Scalar.Scattering
