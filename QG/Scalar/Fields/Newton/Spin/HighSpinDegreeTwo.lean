import QG.Scalar.Fields.Newton.Spin.HighSpinCoefficient
import QG.Scalar.Fields.Newton.Spin.NewtonSpinDegree

/-! The coherent matrix element collected at total spin degree two. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private newton_spin_product_zero from QG.Scalar.Fields.Newton.Spin.NewtonInputWindow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

local notation "CoreJ(" c ")" => movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1)
local notation "EndJ(" c ")" => Module.End ℂ CoreJ(c)

/-- The two pure degree-two columns share one vector and the mixed column
uses the sum of its coefficient and its adjoint. -/
theorem high_spin_degree_two (c : Constants) (j m n : ℕ) {u : ℝ} (hu : 0 < u)
    (A : (l k : ℕ) → NewtonSpin k →L[ℂ] NewtonSpin l) (T : ℕ → ℕ → EndJ(c)) :
    let X := fun (i : ℕ) (x : ValidAmp) =>
      newtonSpinProduct i (newton_indicator_amp (trialPhysicalAnnulus_measurable c j 1)
        (dilate_valid hu x.2))
    let F := fun l k x y => ⟪X l x, A l k (X k y)⟫_ℂ
    (∀ l k, ∀ x y : ValidAmp, ∀ v : CoreJ(c), v.val = completedSectors.expVec y.val →
      ⟪completedSectors.expVec x.val, (T l k v).val⟫_ℂ =
        (u : ℂ)^(l+k) * (F l k x y + conj (F l k y x)) * Complex.exp (pairAmp x.val y.val)) →
    ∀ z : ValidAmp,
      let H := A 2 0 (X 0 z) + (A 0 2).adjoint (X 0 z)
      let C := A 1 1 + (A 1 1).adjoint
      ∀ a b : ValidAmp, ∀ v : CoreJ(c), v.val = completedSectors.expVec b.val →
        ⟪completedSectors.expVec a.val,
          ((∑ p ∈ newtonSpinDegree (m+2) (n+2) 2, T p.1 p.2) v).val⟫_ℂ =
          ((u : ℂ)^2 * (⟪X 2 a, H⟫_ℂ + ⟪H, X 2 b⟫_ℂ + ⟪X 1 a, C (X 1 b)⟫_ℂ)) *
            Complex.exp (pairAmp a.val b.val) := by
  intro X F hColumn z H C a b v hv
  have hDegree : newtonSpinDegree (m+2) (n+2) 2 = {(2, 0), (1, 1), (0, 2)} := by
    apply Finset.ext
    rintro ⟨l, k⟩
    simp only [newtonSpinDegree_mem, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hZero (x : ValidAmp) : X 0 x = X 0 z := newton_spin_product_zero _ _
  have h20 (x y : ValidAmp) : F 2 0 x y = F 2 0 x z := by
    dsimp only [F]
    rw [hZero y]
  have h02 (x y : ValidAmp) : F 0 2 x y = F 0 2 z y := by
    dsimp only [F]
    rw [hZero x]
  have hHLeft (x : ValidAmp) : ⟪X 2 x, H⟫_ℂ = F 2 0 x z + conj (F 0 2 z x) := by
    dsimp only [H, F]
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  have hHRight (x : ValidAmp) : ⟪H, X 2 x⟫_ℂ = conj (F 2 0 x z) + F 0 2 z x := by
    dsimp only [H, F]
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_conj_symm]
  have hC : ⟪X 1 a, C (X 1 b)⟫_ℂ = F 1 1 a b + conj (F 1 1 b a) := by
    simp only [C, F, add_apply, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  simp only [hDegree, Finset.sum_insert (by decide : (2, 0) ∉ ({(1, 1), (0, 2)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (1, 1) ∉ ({(0, 2)} : Finset (ℕ × ℕ))), Finset.sum_singleton,
    LinearMap.add_apply, Submodule.coe_add, inner_add_right]
  rw [hColumn 2 0 a b v hv, hColumn 1 1 a b v hv, hColumn 0 2 a b v hv,
    hHLeft, hHRight, hC, h20 a b, h20 b a, h02 a b, h02 b a]
  ring

end QG.Scalar.Fields
