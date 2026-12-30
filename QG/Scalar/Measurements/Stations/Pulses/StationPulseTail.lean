import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
import QG.Witness.Squares

/-! Count truncation controlled by the true column graph on a split. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns

set_option autoImplicit false

theorem stationPulseTail {H K Y : Hilbert} {ι : Type} (R : Columns H ι)
    (J : Split H K Y) (n : ι → ℕ) (cap m : ℕ) (μ : ℝ) (hμ : μ < (cap:ℝ))
    (v w : Y.E) (h : ∀ i a b,
      ⟪J.pair (R.V i a) b, w⟫_ℂ = ((((n i:ℝ)-μ)^m:ℝ):ℂ) * ⟪J.pair (R.V i a) b, v⟫_ℂ) :
    let P := J.left.pull (stationColumnProjection R {i | n i ≤ cap})
    ((cap:ℝ)-μ)^m * ‖P v - v‖ ≤ ‖w‖ := by
  obtain ⟨α, A, _⟩ := exists_hilbertBasis ℂ R.rem.E
  obtain ⟨β, D, _⟩ := exists_hilbertBasis ℂ K.E
  let u (p : ι × α) := R.V p.1 (A p.2)
  have hDenseA : Dense (Submodule.span ℂ (Set.range A) : Set R.rem.E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr A.dense_span
  have hu : Total u := by
    apply (totalSpan _).mpr
    let S := (Submodule.span ℂ (Set.range u)).topologicalClosure
    apply Dense.of_closure
    apply ((totalSpan _).mp (stationColumns_total R)).mono
    change Submodule.span ℂ (Set.range fun p : ι × R.rem.E => R.V p.1 p.2) ≤ S
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, a⟩, rfl⟩
    have hSpan : Submodule.span ℂ (Set.range A) ≤ S.comap (R.V i).toLinearMap :=
      Submodule.span_le.mpr (by
        rintro _ ⟨j, rfl⟩
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span (Set.mem_range_self (i, j))))
    exact closure_minimal hSpan
      ((Submodule.isClosed_topologicalClosure _).preimage (R.V i).continuous) (hDenseA a)
  have huOrth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst j
      simp only [u, (R.V i).inner_map_map, orthonormal_iff_ite.mp A.orthonormal, Prod.mk.injEq,
        true_and]
    · simp only [u, R.orthogonal i j hij, Prod.mk.injEq, hij, false_and, ite_false]
  let row (p : (ι × α) × β) := J.pair (u p.1) (D p.2)
  have hDenseD : Dense (Submodule.span ℂ (Set.range D) : Set K.E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr D.dense_span
  have hTotal : Total row := pair_total_of_total J hu ((totalSpan _).mpr hDenseD)
  have hOrth : Orthonormal ℂ row := by
    rw [orthonormal_iff_ite]
    intro p q
    simp only [row, J.inner, orthonormal_iff_ite.mp huOrth, orthonormal_iff_ite.mp D.orthonormal,
      Prod.ext_iff]
    by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;> simp [h₁, h₂]
  have hDense := Submodule.dense_iff_topologicalClosure_eq_top.mp ((totalSpan _).mp hTotal)
  let B := HilbertBasis.mk hOrth hDense.ge
  have hBasis (p : (ι × α) × β) : B p = row p := congrFun (HilbertBasis.coe_mk _ _) p

  let P := J.left.pull (stationColumnProjection R {i | n i ≤ cap})
  let C := ((cap : ℝ) - μ)^m
  let q : Y.E := (C : ℂ) • (P v - v)
  have hC : 0 ≤ C := pow_nonneg (sub_nonneg.mpr hμ.le) _
  have hAdj : P.adjoint = P := by
    dsimp only [P]
    rw [← pullAdjoint, (stationColumnProjection_selfAdjoint _ _).adjoint_eq]
  have hP (p : (ι × α) × β) : P (row p) = if n p.1.1 ≤ cap then row p else 0 := by
    dsimp only [P, row, u]
    rw [J.first, stationColumnProjection_apply]
    by_cases hp : n p.1.1 ≤ cap
    · simp only [Set.mem_ofPred_eq, hp, ite_true]
    · simp only [Set.mem_ofPred_eq, hp, ite_false]
      exact map_zero (pairWith J (D p.2))
  have hGraph (p : (ι × α) × β) :
      ⟪row p, w⟫_ℂ = ((((n p.1.1 : ℝ) - μ)^m : ℝ) : ℂ) * ⟪row p, v⟫_ℂ :=
    h p.1.1 (A p.1.2) (D p.2)
  have hPoint (p : (ι × α) × β) : ‖⟪B p, q⟫_ℂ‖ ≤ ‖⟪B p, w⟫_ℂ‖ := by
    simp only [hBasis, q]
    rw [inner_smul_right, inner_sub_right, ← P.adjoint_inner_left, hAdj, hP]
    by_cases hp : n p.1.1 ≤ cap
    · simp only [hp, ite_true, sub_self, mul_zero, norm_zero, norm_nonneg]
    · have hCount : (cap : ℝ) ≤ n p.1.1 := by exact_mod_cast (lt_of_not_ge hp).le
      have hAbove : 0 ≤ (n p.1.1 : ℝ) - μ := sub_nonneg.mpr (hμ.le.trans hCount)
      simp only [hp, ite_false, inner_zero_left, zero_sub, norm_mul, norm_neg, Complex.norm_real,
        hGraph, Real.norm_of_nonneg hC, Real.norm_of_nonneg (pow_nonneg hAbove m)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hμ.le) (sub_le_sub_right hCount μ) m) (norm_nonneg _)
  have hTailSquares := basisSquares B q
  have hGraphSquares := basisSquares B w
  have hSq := hTailSquares.summable.tsum_le_tsum
    (fun p => pow_le_pow_left₀ (norm_nonneg _) (hPoint p) 2) hGraphSquares.summable
  rw [hTailSquares.tsum_eq, hGraphSquares.tsum_eq] at hSq
  have hNorm := (sq_le_sq₀ (norm_nonneg q) (norm_nonneg w)).mp hSq
  simpa only [q, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] using hNorm

end QG.Scalar.Measurements.Stations
