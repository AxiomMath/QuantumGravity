import QG.Witness.Processing
import QG.Witness.Split
import QG.ScalarModel.LabProgram

/-! The exact normal supply on an arbitrary stock using its original
countable columns and a finite orthogonal family of entering maps. -/

noncomputable section

open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

namespace QG.Scalar.Laboratory

open ScalarModel Witness Recognition

variable {H K : Hilbert} {I : Type} [Fintype I]

private def labSupplyColumn (V : I → Iso H K) (u : H.E) : Between (Register I) K :=
  ∑ i : I, (innerSL ℂ (ket i)).smulRight (V i u)

private theorem labSupplyColumn_apply (V : I → Iso H K) (u : H.E) (i : I) :
    labSupplyColumn V u (ket i) = V i u := by
  classical
  simp only [labSupplyColumn, sum_apply, smulRight_apply, innerSL_apply_apply]
  rw [Finset.sum_eq_single i]
  · change ⟪(EuclideanSpace.basisFun I ℂ) i, (EuclideanSpace.basisFun I ℂ) i⟫_ℂ • V i u = _
    rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun I ℂ).orthonormal, ite_eq_left rfl, one_smul]
  · intro j _ hj
    change ⟪(EuclideanSpace.basisFun I ℂ) j, (EuclideanSpace.basisFun I ℂ) i⟫_ℂ • V j u = 0
    rw [(EuclideanSpace.basisFun I ℂ).orthonormal.inner_eq_zero hj, zero_smul]
  · simp

private theorem labSupply_orthogonal_sum_sq (v : I → K.E)
    (hv : Pairwise fun i j => ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum]
  change (∑ i, ∑ j, ⟪v j, v i⟫_ℂ).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => hv hj]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

private theorem labSupplyColumn_norm_sq (V : I → Iso H K)
    (hV : ∀ i j, i ≠ j → ∀ v u, ⟪V i v, V j u⟫_ℂ = 0)
    (u : H.E) (z : (Register I).E) :
    ‖labSupplyColumn V u z‖ ^ 2 = ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
  classical
  simp only [labSupplyColumn, sum_apply, smulRight_apply, innerSL_apply_apply]
  rw [labSupply_orthogonal_sum_sq _ (fun i j hij => ?_)]
  · simp only [norm_smul, mul_pow, LinearIsometry.norm_map, ← Finset.sum_mul]
    rw [mul_comm]
    congr 1
    have hsum := basisSquares (K := Register I) (EuclideanSpace.basisFun I ℂ).toHilbertBasis z
    simpa only [ket, OrthonormalBasis.coe_toHilbertBasis] using hsum.unique
      (hasSum_fintype fun i => ‖⟪(EuclideanSpace.basisFun I ℂ).toHilbertBasis i,z⟫_ℂ‖ ^ 2) |>.symm
  · change ⟪⟪ket i,z⟫_ℂ • V i u, ⟪ket j,z⟫_ℂ • V j u⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, hV _ _ hij, mul_zero, mul_zero]

private def labSupplyIso (V : I → Iso H K)
    (hV : ∀ i j, i ≠ j → ∀ v u, ⟪V i v, V j u⟫_ℂ = 0)
    (σ : State H) : Iso (Register I) (joint K ℕ) := by
  let h (z : (Register I).E) :
      HasSum (fun n => ‖labSupplyColumn V (σ.vec n) z‖ ^ 2) (‖z‖ ^ 2) := by
    simpa only [labSupplyColumn_norm_sq V hV, one_mul] using σ.trace_one.mul_right (‖z‖ ^ 2)
  let L := stack (fun n => labSupplyColumn V (σ.vec n)) (fun z => (h z).summable)
    (fun z => (h z).tsum_eq.le)
  refine ⟨L.toLinearMap, fun z => ?_⟩
  change ‖L z‖ = ‖z‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (idleSquare (L z)).unique (h z)

/-- Complete normal input on the same mixed stock for all letters.
The off-diagonal reads retain the original enter maps. -/
def labSupply_of_orthogonal (V : I → Iso H K)
    (hV : ∀ i j, i ≠ j → ∀ v u, ⟪V i v, V j u⟫_ℂ = 0)
    (σ : State H) : Supply I H K where
  enter := V
  distinct := hV
  stock := σ
  output := process (firstChannel (LinearIsometryEquiv.refl ℂ (joint K ℕ).E))
    (labSupplyIso V hV σ)
  independent i j B := by
    let L := labSupplyIso V hV σ
    have hPull : (firstChannel (LinearIsometryEquiv.refl ℂ (joint K ℕ).E)).pull B = amplify ℕ B := by
      apply ContinuousLinearMap.ext
      intro z
      exact firstChannelApply (LinearIsometryEquiv.refl ℂ (joint K ℕ).E) B z
    change ⟪ket i, sandwich L.toContinuousLinearMap
      ((firstChannel (LinearIsometryEquiv.refl ℂ (joint K ℕ).E)).pull B) (ket j)⟫_ℂ = _
    rw [hPull, sandwichEntry]
    change ⟪L (ket i), amplify ℕ B (L (ket j))⟫_ℂ = _
    rw [← (lp.hasSum_inner (𝕜 := ℂ) (L (ket i)) (amplify ℕ B (L (ket j)))).tsum_eq]
    change (∑' n, ⟪L (ket i) n, (amplify ℕ B (L (ket j))) n⟫_ℂ) =
      ∑' n, ⟪σ.vec n, ((V i).toContinuousLinearMap.adjoint.comp (B.comp (V j).toContinuousLinearMap))
        (σ.vec n)⟫_ℂ
    apply tsum_congr
    intro n
    change ⟪labSupplyColumn V (σ.vec n) (ket i), B (labSupplyColumn V (σ.vec n) (ket j))⟫_ℂ =
      ⟪σ.vec n, ((V i).toContinuousLinearMap.adjoint.comp (B.comp (V j).toContinuousLinearMap))
        (σ.vec n)⟫_ℂ
    rw [labSupplyColumn_apply, labSupplyColumn_apply]
    exact ((V i).toContinuousLinearMap.adjoint_inner_right (σ.vec n) (B (V j (σ.vec n)))).symm

end QG.Scalar.Laboratory
