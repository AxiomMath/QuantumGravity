import QG.Scalar.Measurements.Stations.Recovery.StationProductBasis

/-! The product decoder split with the physical and logical labels restored. -/

noncomputable section
open scoped InnerProductSpace BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition
open QG.Scalar.Records (transportSplit)

set_option autoImplicit false

theorem stationProductSplit {α β γ ι : Type} [Fintype α] [Fintype ι]
    [Countable β] [Countable γ] {n : ℕ} (e : ι ≃ (Fin n → α)) (f : γ ≃ (Fin n → β))
    (B : HilbertBasis (α × ℕ) ℂ (StationCountRegister β).E) :
    ∃ J : Split (Register ι) (StationCountRegister (Fin n → ℕ)) (StationCountRegister γ),
    ∀ i m y, ⟪stationCountBasis γ y, J.pair (ket i) (stationCountBasis _ m)⟫_ℂ =
      ∏ j, ⟪stationCountBasis β (f y j), B (e i j, m j)⟫_ℂ := by
  obtain ⟨V,hV⟩ := stationProductBasis B n
  let labels : ι × (Fin n → ℕ) ≃ (Fin n → α × ℕ) :=
    (Equiv.prodCongr e (Equiv.refl _)).trans
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) (fun _ => ℕ)).symm
  let L := stationRegisterBasis ι
  let M := stationCountBasis (Fin n → ℕ)
  let S := stationCountBasis γ
  let T := stationCountBasis (Fin n → β)
  let U := stationBasisRelabel S T f
  let J := stationBasisSplit L M V labels
  refine ⟨transportSplit J U, fun i m y => ?_⟩
  rw [← stationRegisterBasis_ket i]
  change ⟪S y,U.symm (J.pair (L i) (M m))⟫_ℂ = _
  rw [← U.inner_map_map, U.apply_symm_apply]
  have hRaw : U (S y) = T (f y) := stationBasisRelabel_apply S T f y
  have hPair : J.pair (L i) (M m) = V (labels (i,m)) := stationBasisSplit_pair L M V labels i m
  rw [hRaw, hPair, hV]
  rfl

end QG.Scalar.Measurements.Stations
