import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Geometry
open MvPolynomial

set_option autoImplicit false

local notation "Poly" => MvPolynomial Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

open private time_carrier_profile from QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier
open private faceFlatComplexFourier_eq_grazing
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

theorem flight_frame_time_basis (N : ℕ) :
    ∃ S : Finset (Axis →₀ ℕ), ∀ P : Poly, P.totalDegree ≤ N →
      ∀ {l : ℝ}, 0 < l → ∀ y k : Space3,
      flightFrameTimeCarrier l y k P =
        ∑ i ∈ S, coeff i P • flightFrameTimeCarrier l y k (MvPolynomial.monomial i (1:ℂ)) := by
  classical
  let S := (Finsupp.finite_of_degree_le (σ := Axis) N).toFinset
  refine ⟨S, ?_⟩
  intro P hDegree l hl y k
  have hSupport : P.support ⊆ S := by
    intro i hi
    exact (Set.Finite.mem_toFinset _).2 ((le_totalDegree hi).trans hDegree)
  have hP : P = ∑ i ∈ S, coeff i P • monomial i (1 : ℂ) := by
    calc
      P = ∑ i ∈ P.support, monomial i (coeff i P) := P.as_sum
      _ = ∑ i ∈ S, monomial i (coeff i P) := by
        refine Finset.sum_subset hSupport ?_
        intro i _ hi
        rw [notMem_support_iff.mp hi, monomial_zero]
      _ = ∑ i ∈ S, coeff i P • monomial i (1 : ℂ) := by
        simp only [smul_monomial, smul_eq_mul, mul_one]
  have hEval (x : Axis → ℂ) :
      eval x P = ∑ i ∈ S, coeff i P * eval x (monomial i (1 : ℂ)) := by
    conv_lhs => rw [hP]
    simp only [map_sum, smul_eq_C_mul, map_mul, eval_C]
  let f (Q : Poly) := (time_carrier_profile hl y k Q).choose
  have hf (Q : Poly) (x : Space3) :
      f Q x = pilotGrazingWave l y (l^2 • k)
        (pilotGrazingEval (Complex.I • (1 : Matrix Axis Axis ℂ)) Q) x :=
    (time_carrier_profile hl y k Q).choose_spec x
  have hProfile : f P = ∑ i ∈ S, coeff i P • f (monomial i (1 : ℂ)) := by
    apply SchwartzMap.ext
    intro x
    simp only [_root_.sum_apply, _root_.smul_apply, hf, pilotGrazingWave,
      pilotGrazingEval, smul_eq_mul, hEval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let toFourierLp : 𝓢(Space3, ℂ) →L[ℂ] FourierLp :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp grazingComplexFourier
  have hCarrier (Q : Poly) : flightFrameTimeCarrier l y k Q = toFourierLp (f Q) := by
    rw [flight_frame_time_carrier hl (hf Q), faceFlatComplexFourier_eq_grazing]
    rfl
  simp only [hCarrier]
  rw [hProfile, map_sum]
  simp only [map_smul]

end QG.Scalar.Fields
