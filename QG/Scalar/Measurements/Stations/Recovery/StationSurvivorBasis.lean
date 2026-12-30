import QG.Scalar.Measurements.Stations.Writing.StationBatteryCoordinates
import QG.Scalar.BlackHoles.Records.Memory.Alignment
import Mathlib.Basic.Denumerable
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Complete the finite survivor columns at their prescribed number labels. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Records
set_option autoImplicit false

private theorem stationOrthonormalAlignment {H : Hilbert} {δ : Type} [Finite δ]
    (x v : δ → H.E) (hx : Orthonormal ℂ x) (hv : Orthonormal ℂ v) :
    ∃ U : Unitary H H, ∀ a, U (x a) = v a := by
  let F := Submodule.span ℂ (Set.range x ∪ Set.range v)
  let : FiniteDimensional ℂ F :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range x).union (Set.finite_range v))
  let xF (a : δ) : F := ⟨x a, Submodule.subset_span (Or.inl ⟨a,rfl⟩)⟩
  let vF (a : δ) : F := ⟨v a, Submodule.subset_span (Or.inr ⟨a,rfl⟩)⟩
  have hGram : Matrix.gram ℂ xF = Matrix.gram ℂ vF := by
    ext i j
    change ⟪x i,x j⟫_ℂ = ⟪v i,v j⟫_ℂ
    rw [orthonormal_iff_ite.mp hx, orthonormal_iff_ite.mp hv]
  obtain ⟨U, hU⟩ := unitary_of_gram (K := Hilbert.mk F) xF vF hGram
  let pair := LinearIsometryEquiv.withLpProdCongr 2 U (LinearIsometryEquiv.refl ℂ Fᗮ)
  refine ⟨(F.orthogonalDecomposition.trans pair).trans F.orthogonalDecomposition.symm, fun a => ?_⟩
  change F.orthogonalDecomposition.symm (pair (F.orthogonalDecomposition (xF a : H.E))) = _
  rw [Submodule.orthogonalDecomposition_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (xF a).property]
  change F.orthogonalDecomposition.symm (WithLp.toLp 2 (U (xF a), 0)) = _
  rw [hU, Submodule.orthogonalDecomposition_symm_apply]
  simp [vF]

theorem stationSurvivorBasis {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β]
    [Countable γ] [Infinite γ] (e : β ↪ ℕ) (v : α × β → (StationCountRegister γ).E)
    (hv : Orthonormal ℂ v) :
    ∃ B : HilbertBasis (α × ℕ) ℂ (StationCountRegister γ).E,
      ∀ i m, B (i,e m) = v (i,m) := by
  let a₀ : α := Classical.choice inferInstance
  let : Infinite (α × ℕ) := Infinite.of_injective (fun n : ℕ => (a₀,n)) (fun _ _ h => congrArg Prod.snd h)
  let f : α × ℕ ≃ γ := Classical.choice inferInstance
  let g : α × β ↪ α × ℕ := (Function.Embedding.refl α).prodMap e
  let S := stationCountBasis γ
  let x (a : α × β) := S (f (g a))
  have hx : Orthonormal ℂ x :=
    S.orthonormal.comp (fun a => f (g a)) (f.injective.comp g.injective)
  obtain ⟨U,hU⟩ := stationOrthonormalAlignment x v hx hv
  let w (p : α × ℕ) := U (S (f p))
  have hw : Orthonormal ℂ w := by
    apply orthonormal_iff_ite.mpr
    intro p q
    dsimp only [w]
    rw [U.inner_map_map, orthonormal_iff_ite.mp S.orthonormal]
    exact if_congr f.injective.eq_iff rfl rfl
  have hSpan : (Submodule.span ℂ (Set.range w))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    have hz (j : γ) : ⟪S j,U.symm y⟫_ℂ = 0 := by
      rw [← U.inner_map_map, U.apply_symm_apply]
      exact ((Submodule.span ℂ (Set.range w)).mem_orthogonal y).mp hy _
        (Submodule.subset_span ⟨f.symm j, by simp [w]⟩)
    have hZero : S.repr (U.symm y) = 0 := by
      apply lp.ext
      funext j
      rw [S.repr_apply_apply, hz]
      rfl
    change y = 0
    apply U.symm.injective
    apply S.repr.injective
    simpa only [map_zero] using hZero
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hw hSpan, fun i m => ?_⟩
  rw [show (⇑(HilbertBasis.mkOfOrthogonalEqBot hw hSpan) : α × ℕ → _) = w from
    HilbertBasis.coe_mkOfOrthogonalEqBot hw hSpan]
  exact hU (i,m)

end QG.Scalar.Measurements.Stations
