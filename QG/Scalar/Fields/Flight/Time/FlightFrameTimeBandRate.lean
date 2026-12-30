import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBasisRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePaired
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBandObserve
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeObserve

/-! A time rate for the paired sharp-band observation from its polynomial Gaussian tests. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Poly" => MvPolynomial Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {q : Ξ → E}

theorem flight_frame_time_band_rate (hK : IsCompact K) (hq : ∀ x, q x ∈ K)
    {T : ℝ} (hT : 0 < T) {R : Ξ → ℝ} (hR : ∀ x, 1 ≤ R x)
    (a : Option Axis) (m : ℕ) (ξ : Ξ → Space3)
    (y : Ξ → ℝ → Space3) (φ : Ξ → ℝ → ℂ) (hφ : ∀ x t, ‖φ x t‖ = 1)
    (X : Ξ → ℝ) (hX : ∀ x, 1 ≤ X x)
    (d e : Ξ → ℝ → Space3 → ℂ) (g h : Ξ → ℝ → Axis → FourierLp)
    {C : ℝ} (hC : 0 ≤ C) :
    let l := fun x => flightFrameTimeWidth (ξ x)
    let p := fun x => ((l x)^2)⁻¹ • ξ x
    let A := fun x t => (X x * l x : ℂ)⁻¹ * φ x t
    let P := fun x t => A x t * (flightFrameTimeObserve a (y x t) (d x t) (ξ x) +
      Complex.I * flightFrameTimeObserve a (y x t) (e x t) (ξ x))
    let data := fun (d : Ξ → ℝ → Space3 → ℂ) (g : Ξ → ℝ → Axis → FourierLp) =>
      ∀ x, ∀ t ∈ Icc 0 T, Measurable (d x t) ∧
        (∀ j, derivWeight j (d x t) =ᵐ[volume] ⇑(g x t j)) ∧
        Integrable (fun k => (1+‖k‖)^11 * ‖d x t k‖) ∧
        (∫ k, (1+‖k‖)^11 * ‖d x t k‖) ≤ C * X x
    (∀ x, 2 ≤ l x) → (∀ x, ((l x)⁻¹)^m ≤ 2 * (R x)⁻¹) →
    data d g → data e h → (∀ x, ContinuousOn (P x) (Icc 0 T)) →
    (∀ (B : Poly) (j : Axis), FlightFrameTimeRate K q R T 1 (fun x t =>
      let w := flightFrameTimePrimitiveOp j (l x) (flightFrameTimeCarrier (l x) (y x t) (p x) B)
      A x t * (⟪w,g x t j⟫_ℂ + Complex.I * ⟪w,h x t j⟫_ℂ))) →
    FlightFrameTimeRate K q R T 1 P := by
  intro l p A P data hl hScale hd he hCont hTest
  obtain ⟨N, L, hL, hObs⟩ := flight_frame_time_band_observe a m
  choose F hDegree hCoeff z hz hObserve using fun x => (hObs (ξ x) (hl x)).2.2
  obtain ⟨S, hBasis⟩ := flight_frame_time_basis N
  let W (B : Poly) (j : Axis) (x : Ξ) (t : ℝ) :=
    flightFrameTimePrimitiveOp j (l x) (flightFrameTimeCarrier (l x) (y x t) (p x) B)
  let f (B : Poly) (j : Axis) (x : Ξ) (t : ℝ) :=
    A x t * (⟪W B j x t,g x t j⟫_ℂ + Complex.I * ⟪W B j x t,h x t j⟫_ℂ)
  let mono (i : Axis →₀ ℕ) := MvPolynomial.monomial i (1:ℂ)
  let term (j : Axis) (i : Axis →₀ ℕ) (x : Ξ) (t : ℝ) := conj (coeff i (F x)) * f (mono i) j x t
  have hTerm (j : Axis) (i : Axis →₀ ℕ) : FlightFrameTimeRate K q R T 1 (term j i) :=
    (hTest (mono i) j).bounded_mul hR (zero_le_one.trans hL) (fun x => by
      simpa only [Complex.norm_conj] using hCoeff x i)
  have hRead (j : Axis) (x : Ξ) (t : ℝ) : f (F x) j x t = ∑ i ∈ S, term j i x t := by
    have hWave : W (F x) j x t = ∑ i ∈ S, coeff i (F x) • W (mono i) j x t := by
      have hl₀ : 0 < l x := (by norm_num : (0:ℝ) < 2).trans_le (hl x)
      dsimp only [W, mono]
      rw [hBasis (F x) (hDegree x) hl₀ (y x t) (p x)]
      simp only [map_sum, map_smul]
    dsimp only [f, term]
    rw [hWave]
    simp only [sum_inner, inner_smul_left, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hAxis (j : Axis) : FlightFrameTimeRate K q R T 1 (fun x t => f (F x) j x t) := by
    simpa only [hRead] using FlightFrameTimeRate.sum S (term j) (fun i _ => hTerm j i) hq hT
  let U (x : Ξ) (t : ℝ) := z x * ∑ j, f (F x) j x t
  have hU : FlightFrameTimeRate K q R T 1 U :=
    (FlightFrameTimeRate.sum Finset.univ _ (fun j _ => hAxis j) hq hT).bounded_mul hR zero_le_one hz
  refine hU.close hK hq hT hCont (show 0 ≤ 4 * L * C by positivity) ?_
  intro x t ht
  have hl₁ : 1 ≤ l x := (by norm_num : (1:ℝ) ≤ 2).trans (hl x)
  have hl₀ : 0 < l x := zero_lt_one.trans_le hl₁
  have hX₀ : 0 < X x := zero_lt_one.trans_le (hX x)
  have hinv : 0 ≤ ((l x)⁻¹)^m := pow_nonneg (inv_nonneg.mpr hl₀.le) m
  have hAWeight : ‖A x t‖ * X x ≤ 1 := by
    change ‖(((X x : ℂ) * (l x : ℂ))⁻¹ * φ x t)‖ * X x ≤ 1
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hX₀.le, Real.norm_of_nonneg hl₀.le, hφ, mul_one,
      mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (mul_pos hX₀ hl₀)).2
      (by simpa only [one_mul] using le_mul_of_one_le_right hX₀.le hl₁)
  let dErr := flightFrameTimeObserve a (y x t) (d x t) (ξ x) -
    z x * ∑ j, ⟪W (F x) j x t,g x t j⟫_ℂ
  let eErr := flightFrameTimeObserve a (y x t) (e x t) (ξ x) -
    z x * ∑ j, ⟪W (F x) j x t,h x t j⟫_ℂ
  have hDErr : ‖dErr‖ ≤ L * ((l x)⁻¹)^m * (C * X x) := by
    obtain ⟨hm, hg, hi, hb⟩ := hd x t ht
    exact (hObserve x (y x t) hm hi hg).trans
      (mul_le_mul_of_nonneg_left hb (mul_nonneg (zero_le_one.trans hL) hinv))
  have hEErr : ‖eErr‖ ≤ L * ((l x)⁻¹)^m * (C * X x) := by
    obtain ⟨hm, hg, hi, hb⟩ := he x t ht
    exact (hObserve x (y x t) hm hi hg).trans
      (mul_le_mul_of_nonneg_left hb (mul_nonneg (zero_le_one.trans hL) hinv))
  have hJoin : (∑ j, f (F x) j x t) = A x t *
      ((∑ j, ⟪W (F x) j x t,g x t j⟫_ℂ) + Complex.I * ∑ j, ⟪W (F x) j x t,h x t j⟫_ℂ) := by
    simp only [f, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hDiff : P x t - U x t = A x t * (dErr + Complex.I * eErr) := by
    dsimp only [P, U, dErr, eErr]
    rw [hJoin]
    ring
  rw [hDiff, norm_mul, pow_one]
  calc
    _ ≤ ‖A x t‖ * (L * ((l x)⁻¹)^m * (C * X x) + L * ((l x)⁻¹)^m * (C * X x)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact add_le_add hDErr hEErr
    _ = (‖A x t‖ * X x) * (2 * L * C * ((l x)⁻¹)^m) := by ring
    _ ≤ 2 * L * C * ((l x)⁻¹)^m := mul_le_of_le_one_left (by positivity) hAWeight
    _ ≤ (2 * L * C) * (2 * (R x)⁻¹) :=
      mul_le_mul_of_nonneg_left (hScale x) (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
