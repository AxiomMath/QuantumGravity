import QG.Scalar.Measurements.Laboratory.ElementaryCut
import QG.Scalar.Measurements.Laboratory.SourceGuards
import QG.Scalar.Integration.Placement.RegisteredCountRows

/-! Support of laboratory columns under the marked physical binding. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH Boson
open Scattering.RadialRegistration (base)
open Canonical.BindingRanges (scale rowSpan)
open QG.Scalar.Binding.GlobalTableSpectrum (floor pairwiseRows)
open QG.Scalar.Binding.RowProjections (row rowProjection rowRange rowBeforeStart rowSum aggregate aggregateProjection)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
open private eventually_energy_gap row_inner_zero from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedHard

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Forty distinct labels exclude both scalar vacancy sectors. -/
theorem projection_noVacancy {c : Constants} {x : Realized c} {j : ℕ}
    {D : Lab.Labels x j} {P : Op x.H} (hp : Lab.projection D P) (v : x.H.E) :
    QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves x (P v) := by
  intro n hn
  filter_upwards [projection_supported hp v n] with k hk
  by_contra hNonzero
  have hCount := multiplier_count_ge_forty (hk (fun _ => sc) hNonzero)
  omega

/-- One table floor works for every laboratory label projection. The binding
fixes its columns and the moving projection vanishes on them. -/
theorem eventually_projection_binding (c : Constants) :
    ∀ᶠ N in atTop, ∀ {τ : ℝ} {S : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
      (T : QG.Scalar.Binding.PrivateBinding.Table S N) {j : ℕ} (_hj : 2 ≤ j)
      {D : Lab.Labels (base c) j} {P : Op completedHilbert}, Lab.projection D P →
      ∀ v, (QG.Scalar.Binding.PrivateBinding.bind T).map (P v) = P v ∧
        (QG.Scalar.Binding.OccupiedReserve.marked T).fixed.moving (P v) = 0 := by
  have hFraction : (0 : ℝ) < 1/40 := by norm_num
  obtain ⟨first, hGap⟩ := eventually_atTop.mp
    (eventually_energy_gap QG.Scalar.Binding.radiusCalibration hFraction)
  filter_upwards [eventually_projection_fixed_zero QG.Scalar.Binding.radiusCalibration (base c),
    eventually_ge_atTop first] with N hFixed hN
  intro τ S T j hj D P hp v
  let A := QG.Scalar.Binding.OccupiedReserve.marked T
  let u : (base c).H.E := P v
  refine ⟨QG.Scalar.Integration.RegisteredEmission.Reserve.binding_supported T
    (hFixed A j hj hp v) (projection_noVacancy hp v), ?_⟩
  let start := floor N
  let R := row (base c) QG.Scalar.Binding.radiusCalibration start
  let Q := aggregate (base c) QG.Scalar.Binding.radiusCalibration start true
  have hHard := projection_hard hj hp v
  have hRow (m : ℕ) : R m true u = 0 := by
    by_cases hm : start ≤ m
    · apply apply_eq_zero_of_inner (rowProjection (base c) QG.Scalar.Binding.radiusCalibration start m true).1
      intro w
      have hMem : R m true w ∈ rowSpan (base c) QG.Scalar.Binding.radiusCalibration m true univ := by
        rw [← rowRange (base c) QG.Scalar.Binding.radiusCalibration start m hm true]
        exact ⟨w, rfl⟩
      apply row_inner_zero hMem hHard
      intro n hard g k a hw i
      have hNm : N ≤ m := (le_max_right 1024 N).trans hm
      have hm₁ : 1 ≤ m := (by decide : 1 ≤ 1024).trans ((le_max_left 1024 N).trans hm)
      have hEnergy := A.enclosure m hNm true hard n univ g k a hw
      exact (QG.Scalar.Binding.OccupiedHard.section_frequency_le QG.Scalar.Binding.radiusCalibration hm₁ hw i).trans_lt
        ((hGap m (hN.trans hNm)).trans_le (mul_le_mul_of_nonneg_left hEnergy.1 hFraction.le))
    · change row (base c) QG.Scalar.Binding.radiusCalibration start m true u = 0
      rw [rowBeforeStart (base c) QG.Scalar.Binding.radiusCalibration start m (lt_of_not_ge hm) true, zero_apply]
  have hQZero : Q u = 0 :=
    (rowSum (base c) QG.Scalar.Binding.radiusCalibration start
      (pairwiseRows QG.Scalar.Binding.radiusCalibration (base c) A.enclosure) true u).unique
      (hasSum_zero.congr_fun hRow)
  have hBelow : A.fixed.moving * Q = A.fixed.moving := by
    have h : Q * A.fixed.moving = A.fixed.moving := A.fixed.below
    have hQ : star Q = Q := (aggregateProjection (base c) QG.Scalar.Binding.radiusCalibration start true).1.star_eq
    simpa only [star_mul, hQ, A.fixed.project.1.star_eq] using congrArg star h
  have hApply : A.fixed.moving (Q u) = A.fixed.moving u := DFunLike.congr_fun hBelow u
  rw [hQZero, map_zero] at hApply
  exact hApply.symm

end QG.Scalar.Measurements.Laboratory
