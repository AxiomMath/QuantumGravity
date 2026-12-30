import QG.ScalarModel.BlackHoles.ScalarSample
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import Mathlib.MeasureTheory.Function.L2Space

/-! Pair a labelled row with its unchanged spectator before taking the
complementary adjoint read. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Witness (pairWith)
open QG.Scalar.Records (ket_inner swapLegs)
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {c : Constants} {x : Realized c} {n : ℕ} {μ : Measure Front.Fine}

private def sectionPair (R : Split x.H x.H x.H) (y : Lp x.H.E 2 μ) (z : x.H.E) :
    Lp x.H.E 2 μ :=
  (pairWith R z).compLp y

private theorem sectionPair_ae (R : Split x.H x.H x.H) (y : Lp x.H.E 2 μ) (z : x.H.E) :
    sectionPair R y z =ᵐ[μ] fun l => R.pair (y l) z :=
  (pairWith R z).coeFn_compLp' y

private theorem sectionPair_inner (R : Split x.H x.H x.H)
    (y y' : Lp x.H.E 2 μ) (z z' : x.H.E) :
    ⟪sectionPair R y z, sectionPair R y' z'⟫_ℂ = ⟪y, y'⟫_ℂ * ⟪z, z'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [sectionPair_ae R y z, sectionPair_ae R y' z'] with l h h'
  rw [h, h', R.inner]

/-- The ordered section at index i, paired with the original spectator. -/
def sectionKernel (R : Split x.H x.H x.H) (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)
    (i : Fin n) : x.H.E →ₗᵢ[ℂ] Lp x.H.E 2 μ where
  toLinearMap :=
    { toFun := sectionPair R (rows (ket i))
      map_add' := by
        intro z z'
        let y := rows (ket i)
        apply Lp.ext
        filter_upwards [sectionPair_ae R y (z + z'), sectionPair_ae R y z,
          sectionPair_ae R y z', Lp.coeFn_add (sectionPair R y z) (sectionPair R y z')]
          with l hsum h h' hadd
        change sectionPair R y (z + z') l = (sectionPair R y z + sectionPair R y z') l
        rw [hsum, hadd, Pi.add_apply, h, h']
        exact map_add (pairWith (swapLegs R) (y l)) z z'
      map_smul' := by
        intro a z
        let y := rows (ket i)
        apply Lp.ext
        filter_upwards [sectionPair_ae R y (a • z), sectionPair_ae R y z,
          Lp.coeFn_smul a (sectionPair R y z)] with l h₁ h₂ h₃
        change sectionPair R y (a • z) l = (a • sectionPair R y z) l
        rw [h₁, h₃, Pi.smul_apply, h₂]
        exact map_smul (pairWith (swapLegs R) (y l)) a z }
  norm_map' z := by
    change ‖sectionPair R (rows (ket i)) z‖ = ‖z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), sectionPair_inner,
      rows.inner_map_map, ket_inner, ite_eq_left rfl, one_mul]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) z).symm

theorem sectionKernel_ae (R : Split x.H x.H x.H)
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ) (i : Fin n) (z : x.H.E) :
    sectionKernel R rows i z =ᵐ[μ] fun l => R.pair (rows (ket i) l) z :=
  sectionPair_ae R (rows (ket i)) z

theorem sectionKernel_inner (R : Split x.H x.H x.H)
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ) (i j : Fin n) (z z' : x.H.E) :
    ⟪sectionKernel R rows i z, sectionKernel R rows j z'⟫_ℂ =
      (if i = j then 1 else 0) * ⟪z, z'⟫_ℂ := by
  change ⟪sectionPair R (rows (ket i)) z, sectionPair R (rows (ket j)) z'⟫_ℂ = _
  rw [sectionPair_inner, rows.inner_map_map, ket_inner]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem sectionKernel_orthogonal (R : Split x.H x.H x.H)
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ) :
    OrthogonalFamily ℂ (fun _ : Fin n => x.H.E) (sectionKernel R rows) := by
  intro i j hij z z'
  rw [sectionKernel_inner, ite_eq_right hij, zero_mul]

/-- The adjoints of the ordered sections share a single Bessel bound. -/
theorem sectionKernel_adjoint_sq_le (R : Split x.H x.H x.H)
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ) (v : Lp x.H.E 2 μ) :
    ∑ i, ‖(sectionKernel R rows i).toContinuousLinearMap.adjoint v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let a (i : Fin n) := (sectionKernel R rows i).toContinuousLinearMap.adjoint v
  let y := ∑ i, sectionKernel R rows i (a i)
  have hy : ‖y‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 :=
    (sectionKernel_orthogonal R rows).norm_sum a Finset.univ
  have hInner : (⟪y, v⟫_ℂ).re = ∑ i, ‖a i‖ ^ 2 := by
    simp only [y, sum_inner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (⟪(sectionKernel R rows i).toContinuousLinearMap (a i), v⟫_ℂ).re = _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (a i)).symm
  have hsub := norm_sub_sq (𝕜 := ℂ) y v
  rw [RCLike.re_to_complex, hInner] at hsub
  change ∑ i, ‖a i‖ ^ 2 ≤ _
  linarith only [hsub, hy, sq_nonneg ‖y - v‖]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
