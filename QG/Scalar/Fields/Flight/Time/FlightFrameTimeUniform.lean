import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFourier
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGaussian

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped Matrix SchwartzMap
open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

private theorem timeUniform_transform (g : 𝓢(Space3, ℂ)) (k : Space3) :
    faceFlatComplexFourier g k = grazingComplexFourier g k := rfl

private theorem timeUniform_coeff_bound (p : MvPolynomial Axis ℂ) (h : Axis →₀ ℕ) :
    ‖coeff h p‖ ≤ ∑ j ∈ p.support, ‖coeff j p‖ := by
  classical
  by_cases hh : h ∈ p.support
  · exact Finset.single_le_sum (fun j _ => norm_nonneg (coeff j p)) hh
  · rw [notMem_support_iff.mp hh, norm_zero]
    exact Finset.sum_nonneg fun j _ => norm_nonneg (coeff j p)

theorem flight_frame_time_uniform (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ N : ℕ, ∃ K ≥ (1:ℝ), ∀ q : MvPolynomial Axis ℂ, q.totalDegree ≤ n →
      (∀ h, ‖coeff h q‖ ≤ R) →
      ∃ (p : MvPolynomial Axis ℂ) (g : 𝓢(Space3, ℂ)),
        p.totalDegree ≤ N ∧ (∀ h, ‖coeff h p‖ ≤ K) ∧
        (∀ x : Space3, g x = pilotGrazingEval (Complex.I • (1 : Matrix Axis Axis ℂ)) p
          (fun j => x j)) ∧
        ∀ k : Space3, faceFlatComplexFourier g k =
          (Real.exp (-‖k‖^2/2) : ℂ) * MvPolynomial.eval (fun j => (k j : ℂ)) q := by
  classical
  let M := {m : Axis →₀ ℕ // m.degree ≤ n}
  let : Fintype M := (Finsupp.finite_of_degree_le n).fintype
  have hProbe (m : M) :=
    flight_frame_time_fourier flight_frame_time_gaussian (monomial m.val (1 : ℂ))
  choose P G hSpace hFourier using hProbe
  let N := Finset.univ.sup (fun m : M => (P m).totalDegree)
  let B (m : M) := ∑ h ∈ (P m).support, ‖coeff h (P m)‖
  let K : ℝ := 1 + R * ∑ m : M, B m
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hB (m : M) : 0 ≤ B m := Finset.sum_nonneg fun h _ => norm_nonneg (coeff h (P m))
  have hK : 1 ≤ K :=
    le_add_of_nonneg_right (mul_nonneg hR₀ (Finset.sum_nonneg fun m _ => hB m))
  refine ⟨N, K, hK, ?_⟩
  intro q hq hCoeff
  let p : MvPolynomial Axis ℂ := ∑ m : M, coeff m.val q • P m
  let g : 𝓢(Space3, ℂ) := ∑ m : M, coeff m.val q • G m
  have hDecode : (∑ m : M, monomial m.val (coeff m.val q)) = q := by
    ext h
    rw [coeff_sum]
    by_cases hh : h.degree ≤ n
    · rw [Finset.sum_eq_single (⟨h, hh⟩ : M)]
      · simp
      · intro m _ hm
        rw [coeff_monomial, ite_eq_right]
        exact fun hm' => hm (Subtype.ext hm')
      · simp
    · rw [notMem_support_iff.mp fun hmem => hh ((le_totalDegree hmem).trans hq)]
      apply Finset.sum_eq_zero
      intro m _
      rw [coeff_monomial, ite_eq_right]
      intro hm
      exact hh (hm ▸ m.property)
  refine ⟨p, g, ?_, ?_, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro m hm
    exact (totalDegree_smul_le _ _).trans
      (Finset.le_sup (f := fun j : M => (P j).totalDegree) hm)
  · intro h
    change ‖coeff h (∑ m : M, coeff m.val q • P m)‖ ≤ K
    rw [coeff_sum]
    calc
      _ ≤ ∑ m : M, ‖coeff h (coeff m.val q • P m)‖ := norm_sum_le _ _
      _ ≤ ∑ m : M, R * B m := by
        apply Finset.sum_le_sum
        intro m _
        rw [coeff_smul, norm_smul]
        exact mul_le_mul (hCoeff _) (timeUniform_coeff_bound (P m) h) (norm_nonneg _) hR₀
      _ = R * ∑ m : M, B m := (Finset.mul_sum _ _ _).symm
      _ ≤ K := le_add_of_nonneg_left zero_le_one
  · intro x
    simp only [p, g, _root_.sum_apply, _root_.smul_apply, hSpace, pilotGrazingEval,
      smul_eq_C_mul, map_sum, map_mul, eval_C, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro k
    rw [timeUniform_transform]
    simp only [g, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      ← timeUniform_transform, hFourier, eval_monomial, one_mul]
    conv_rhs => rw [← hDecode]
    simp only [map_sum, eval_monomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end QG.Scalar.Fields
