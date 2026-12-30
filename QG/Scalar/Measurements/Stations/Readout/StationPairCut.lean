import QG.Scalar.Measurements.Survey.Estimation.StationKernelProduct
import QG.Scalar.Measurements.Stations.Writing.StationBatteryCoordinates
import QG.Scalar.Measurements.Stations.Readout.StationMatrixTrial
import QG.Scalar.Measurements.NullFaces.Operators.FaceWeakLimit

/-! Finite pair compressions preserve amplified tests and exhaust the normal readings. -/

noncomputable section
open Filter
open scoped Classical BigOperators InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition
open private trialMatrix trialMatrix_entry from QG.Scalar.Measurements.Stations.Readout.StationMatrixTrial
open private localTestOp_norm from QG.Scalar.Laboratory.Controls.LabTerminalPrivacy

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {α : Type} [Countable α] {s n : ℕ}

local notation "Out" => StationCountRegister (Fin s → α)

/-- A word over the finite alphabet (U), viewed in the full count register. -/
def stationPairKet (U : Finset α) (a : Fin s → ↥U) :=
  stationCountBasis (Fin s → α) (fun i => (a i).val)

/-- Keep the matrix entries with both words in the finite alphabet. -/
def stationPairCut (U : Finset α) (X : Op Out) : Op Out :=
  ∑ a : Fin s → ↥U, ∑ b : Fin s → ↥U,
    ⟪stationPairKet U a, X (stationPairKet U b)⟫_ℂ • outer (stationPairKet U a) (stationPairKet U b)

private def stationPairCut_embedding (U : Finset α) : (Fin s → ↥U) ↪ (Fin s → α) :=
  ⟨fun a i => (a i).val, fun _ _ h => funext fun i => Subtype.ext (congrFun h i)⟩

private theorem stationPairKet_orthonormal (U : Finset α) :
    Orthonormal ℂ (stationPairKet (s := s) U) :=
  (stationCountBasis (Fin s → α)).orthonormal.comp (stationPairCut_embedding U)
    (stationPairCut_embedding U).injective

private theorem stationPairKet_sum_norm_sq (U : Finset α) (f : (Fin s → ↥U) → ℂ) :
    ‖∑ a, f a • stationPairKet U a‖^2 = ∑ a, ‖f a‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), (stationPairKet_orthonormal U).inner_sum f f Finset.univ]
  simp only [RCLike.re_to_complex, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Restricting a contraction to these basis words preserves the amplified form bound. -/
theorem stationPairCut_bound (A : Fin n → Fin n → Op Out) (hA : matrixBound A) (U : Finset α) :
    StationFormBound (fun i j (a b : Fin s → ↥U) =>
      ⟪stationPairKet U a, A i j (stationPairKet U b)⟫_ℂ) 1 := by
  intro u v
  let vec (f : Fin n → (Fin s → ↥U) → ℂ) : Idle Out (Fin n) :=
    ⟨fun i => ∑ a, f i a • stationPairKet U a, Memℓp.all _⟩
  have hNorm (f : Fin n → (Fin s → ↥U) → ℂ) :
      ‖vec f‖ = Real.sqrt (∑ i, ∑ a, ‖f i a‖^2) := by
    have hSq : ‖vec f‖^2 = ∑ i, ∑ a, ‖f i a‖^2 := by
      rw [← (idleSquare (vec f)).tsum_eq, tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => stationPairKet_sum_norm_sq U (f i)
    rw [← hSq, Real.sqrt_sq (norm_nonneg _)]
  have hForm :
      ⟪vec u,trialMatrix A (vec v)⟫_ℂ =
        ∑ i, ∑ j, ∑ a, ∑ b, conj (u i a) *
          ⟪stationPairKet U a,A i j (stationPairKet U b)⟫_ℂ * v j b := by
    rw [trialMatrix_entry]
    change (∑ i, ∑ j, ⟪∑ a, u i a • stationPairKet U a,
      A i j (∑ b, v j b • stationPairKet U b)⟫_ℂ) = _
    simp only [sum_inner, inner_smul_left]
    simp only [map_sum, inner_sum, map_smul, inner_smul_right, Finset.mul_sum, mul_comm,
      mul_left_comm]
  have hTrial : ‖trialMatrix A‖ ≤ 1 := localTestOp_norm A hA
  rw [← hForm, one_mul, ← hNorm u, ← hNorm v]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((trialMatrix A).le_of_opNorm_le hTrial _ |>.trans_eq (one_mul _)) (norm_nonneg _))

private def stationPairCut_projection (U : Finset α) : Op Out :=
  ∑ a : Fin s → ↥U, outer (stationPairKet U a) (stationPairKet U a)

private theorem stationPairCut_projection_apply (U : Finset α) (v : (Out).E) :
    stationPairCut_projection U v = ∑ a : Fin s → ↥U, ⟪stationPairKet U a,v⟫_ℂ • stationPairKet U a := by
  simp only [stationPairCut_projection, sum_apply, outer, InnerProductSpace.rankOne_apply]

private theorem stationPairCut_projection_norm (U : Finset α) :
    ‖stationPairCut_projection (s := s) U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, stationPairCut_projection_apply]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [stationPairKet_sum_norm_sq]
  exact (stationPairKet_orthonormal U).sum_inner_products_le v

private theorem stationPairCut_projection_adj (U : Finset α) :
    (stationPairCut_projection (s := s) U).adjoint = stationPairCut_projection U := by
  simp only [stationPairCut_projection, map_sum, outer, InnerProductSpace.adjoint_rankOne]

private theorem stationPairCut_eq (U : Finset α) (X : Op Out) :
    stationPairCut U X = stationPairCut_projection U * X * stationPairCut_projection U := by
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp, mul_apply_eq_comp, stationPairCut_projection_apply (s := s) U,
    stationPairCut_projection_apply (s := s) U v]
  simp only [stationPairCut, sum_apply, smul_apply, outer, InnerProductSpace.rankOne_apply,
    map_sum, map_smul, inner_sum, inner_smul_right, Finset.sum_smul, smul_smul, mul_comm]

private theorem stationPairCut_projection_tendsto (v : (Out).E) :
    Tendsto (fun U : Finset α => stationPairCut_projection U v) atTop (𝓝 v) := by
  let words (U : Finset α) : Finset (Fin s → α) :=
    Finset.univ.map (stationPairCut_embedding U)
  -- The union of the letters in a finite set of words gives one alphabet containing them all.
  have hCofinal : Tendsto words atTop atTop := by
    refine tendsto_atTop.2 fun W => eventually_atTop.2 ⟨W.biUnion (fun w => Finset.univ.image w), ?_⟩
    intro U hU w hw
    have hMem (i : Fin s) : w i ∈ U :=
      hU (Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    exact Finset.mem_map.mpr ⟨fun i => ⟨w i,hMem i⟩,Finset.mem_univ _,rfl⟩
  let B := stationCountBasis (Fin s → α)
  have hBasis : Tendsto (fun W : Finset (Fin s → α) => ∑ w ∈ W, ⟪B w,v⟫_ℂ • B w) atTop (𝓝 v) := by
    simpa only [HasSum, SummationFilter.unconditional_filter, HilbertBasis.repr_apply_apply]
      using B.hasSum_repr v
  apply (hBasis.comp hCofinal).congr
  intro U
  rw [stationPairCut_projection_apply]
  change (∑ w ∈ words U, ⟪B w,v⟫_ℂ • B w) = _
  rw [show words U = Finset.univ.map (stationPairCut_embedding U) from rfl, Finset.sum_map]
  rfl

private theorem stationPairCut_weak (X : Op Out) (u v : (Out).E) :
    Tendsto (fun U : Finset α => ⟪u,stationPairCut U X v⟫_ℂ) atTop (𝓝 ⟪u,X v⟫_ℂ) := by
  apply ((stationPairCut_projection_tendsto u).inner (𝕜 := ℂ)
    ((X.continuous.tendsto v).comp (stationPairCut_projection_tendsto v))).congr
  intro U
  rw [stationPairCut_eq, mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    stationPairCut_projection_adj]
  rfl

private theorem stationPairCut_entry_norm (A : Fin n → Fin n → Op Out)
    (hA : matrixBound A) (i j : Fin n) : ‖A i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  let w (l : Fin n) := if l = j then v else 0
  have hCol (l : Fin n) : (∑ m, A l m (w m)) = A l j v := by
    simp only [w, apply_ite, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hw : (∑ l, ‖w l‖^2) = ‖v‖^2 := by
    simp only [w, apply_ite, ite_pow, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h := hA w
  simp only [hCol, hw] at h
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (Finset.single_le_sum (fun l _ => sq_nonneg ‖A l j v‖) (Finset.mem_univ i)).trans h

/-- Normal channel pullbacks preserve the inequality as the finite alphabets exhaust the register. -/
theorem stationPairCut_limit {H : Hilbert} (Φ Ψ : Channel H Out) (A : Fin n → Fin n → Op Out)
    (hA : matrixBound A) (v : Fin n → H.E) {δ : ℝ}
    (h : ∀ U : Finset α,
      ‖(∑ i, ∑ j, ⟪v i, Φ.pull (stationPairCut U (A i j)) (v j)⟫_ℂ) -
        (∑ i, ∑ j, ⟪v i, Ψ.pull (stationPairCut U (A i j)) (v j)⟫_ℂ)‖ ≤ δ) :
    ‖(∑ i, ∑ j, ⟪v i, Φ.pull (A i j) (v j)⟫_ℂ) -
      (∑ i, ∑ j, ⟪v i, Ψ.pull (A i j) (v j)⟫_ℂ)‖ ≤ δ := by
  have hNorm (i j : Fin n) (U : Finset α) : ‖stationPairCut U (A i j)‖ ≤ 1 := by
    rw [stationPairCut_eq]
    let P := stationPairCut_projection (s := s) U
    calc
      ‖P * A i j * P‖ ≤ ‖P * A i j‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ (‖P‖ * ‖A i j‖) * ‖P‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 : ℝ) * 1 * 1 := by
        gcongr
        · exact stationPairCut_projection_norm U
        · exact stationPairCut_entry_norm A hA i j
        · exact stationPairCut_projection_norm U
      _ = 1 := by simp
  have hSum (C : Channel H Out) :
      Tendsto (fun U : Finset α => ∑ i, ∑ j, ⟪v i,C.pull (stationPairCut U (A i j)) (v j)⟫_ℂ)
        atTop (𝓝 (∑ i, ∑ j, ⟪v i,C.pull (A i j) (v j)⟫_ℂ)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      QG.Scalar.Laboratory.face_normal_pull_weak_limit (stationPairCut_weak (A i j))
        (Eventually.of_forall (hNorm i j)) C.toOperation (v i) (v j)
  exact le_of_tendsto (((hSum Φ).sub (hSum Ψ)).norm) (Eventually.of_forall h)

end QG.Scalar.Measurements.Stations
