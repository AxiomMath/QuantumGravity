import QG.Scalar.Measurements.Survey.Estimation.StationKernelProduct
import QG.Witness.Idle

/-! Finite kernel matrices as operator tests on a channel and its idle. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition

set_option autoImplicit false

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] {K : Hilbert}

private def stationKernelChannelTest (b : β → K.E) (X : ι → ι → β → β → ℂ) :
    Op (joint K ι) :=
  ∑ i, ∑ j, unitBlock i j (∑ y, ∑ z, X i j y z • outer (b y) (b z))

private theorem stationKernelChannelTest_norm (b : β → K.E) (hb : Orthonormal ℂ b)
    (X : ι → ι → β → β → ℂ) {C : ℝ} (hC : 0 ≤ C) (hX : StationFormBound X C) :
    ‖stationKernelChannelTest b X‖ ≤ C := by
  let coeff (u : Idle K ι) (i : ι) (y : β) := ⟪b y, u i⟫_ℂ
  have hNorm (u : Idle K ι) : Real.sqrt (∑ i, ∑ y, ‖coeff u i y‖^2) ≤ ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg u)]
    apply Real.sqrt_le_sqrt
    rw [← (idleSquare u).tsum_eq, tsum_fintype]
    exact Finset.sum_le_sum fun i _ => hb.sum_inner_products_le (u i)
  have hEntry (u v : Idle K ι) :
      ⟪u, stationKernelChannelTest b X v⟫_ℂ =
        ∑ i, ∑ j, ∑ y, ∑ z, conj (coeff u i y) * X i j y z * coeff v j z := by
    simp only [stationKernelChannelTest, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [unitBlockEntry (K := K)]
    simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, outer,
      InnerProductSpace.rankOne_apply, coeff, inner_conj_symm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  have hPair (u v : Idle K ι) :
      ‖⟪u, stationKernelChannelTest b X v⟫_ℂ‖ ≤ C * ‖u‖ * ‖v‖ := by
    rw [hEntry]
    exact (hX (coeff u) (coeff v)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hNorm u) hC) (hNorm v) (Real.sqrt_nonneg _)
        (mul_nonneg hC (norm_nonneg u)))
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have h := hPair (stationKernelChannelTest b X v) v
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  by_cases hv : ‖stationKernelChannelTest b X v‖ = 0
  · rw [hv]
    exact mul_nonneg hC (norm_nonneg v)
  · refine le_of_mul_le_mul_right ?_ ((norm_nonneg _).lt_of_ne' hv)
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using h

private def stationKernelChannelVector (u : ι → α → ℂ) : Idle (Register α) ι :=
  ⟨fun i => WithLp.toLp 2 (u i), Memℓp.all _⟩

private theorem stationKernelChannelVector_norm (u : ι → α → ℂ) :
    ‖stationKernelChannelVector u‖ = Real.sqrt (∑ i, ∑ a, ‖u i a‖^2) := by
  have h := (idleSquare (stationKernelChannelVector u)).tsum_eq
  rw [tsum_fintype] at h
  have hEq : (∑ i, ∑ a, ‖u i a‖^2) = ‖stationKernelChannelVector u‖^2 := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    exact (EuclideanSpace.norm_sq_eq (stationKernelChannelVector u i)).symm
  rw [hEq, Real.sqrt_sq (norm_nonneg _)]

private theorem stationKernelChannelVector_entry (u v : ι → α → ℂ)
    (i j : ι) (B : Op (Register α)) :
    ⟪stationKernelChannelVector u i, B (stationKernelChannelVector v j)⟫_ℂ =
      ∑ a, ∑ d, conj (u i a) * ⟪ket a, B (ket d)⟫_ℂ * v j d := by
  have hBasis (w : ι → α → ℂ) (l : ι) : (∑ a, w l a • ket a) = stationKernelChannelVector w l := by
    change (∑ a, (stationKernelChannelVector w l) a • ket a) = stationKernelChannelVector w l
    simpa only [ket, EuclideanSpace.basisFun_inner] using
      (EuclideanSpace.basisFun α ℂ).sum_repr' (stationKernelChannelVector w l)
  rw [← hBasis u i, ← hBasis v j]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring

private theorem stationKernelChannelTest_pullEntry (M : Operation (Register α) K)
    (b : β → K.E) (X : ι → ι → β → β → ℂ) (u v : ι → α → ℂ) :
    ⟪stationKernelChannelVector u,
      (extendOp ι M).pull (stationKernelChannelTest b X) (stationKernelChannelVector v)⟫_ℂ =
      ∑ i, ∑ j, ∑ a, ∑ d, conj (u i a) *
        (∑ y, ∑ z, X i j y z * ⟪ket a, M.pull (outer (b y) (b z)) (ket d)⟫_ℂ) * v j d := by
  simp only [stationKernelChannelTest, map_sum, extendedBlock, map_smul, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [unitBlockEntry (K := Register α), stationKernelChannelVector_entry]
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right]

end QG.Scalar.Measurements.Stations
