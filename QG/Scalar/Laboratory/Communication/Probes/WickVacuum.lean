import QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn
import QG.Scalar.Fields.Operators.Ordinary

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

open private quadratic_vacuum_graph_two single_coherent_pair from
  QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

theorem wick_vacuum (S : Sectors H) (b : WhiteBasis) (P : WickForm) :
    ∃ q, Graph (P.quadraticPart.stoneSpectrum S b).operator S.vac q ∧
      ⟪S.vac, q⟫_ℂ = 0 ∧
      ∀ {f : Amp}, Amplitude f → ∀ {A : Spectrum H},
        Stone A (fun t => S.displacement (t • f)) →
        ∀ {y : H.E}, Graph A.operator S.vac y → ⟪y, q⟫_ℂ = 0 := by
  obtain ⟨q, hq, _, hqZero⟩ := quadratic_vacuum_graph_two S b P.quadraticPart rfl rfl
  have hOrthogonal (w : H.E) (hw : S.wave 2 w =ᵐ[volume] 0) : ⟪w, q⟫_ℂ = 0 := by
    rw [sector_only_pairing S hqZero w, sectorInner_congr hw EventuallyEq.rfl]
    simp [sectorInner]
  refine ⟨q, hq, hOrthogonal S.vac (vacuum_positive (S.fock 1) (by decide)), ?_⟩
  intro f hf A hStone y hy
  obtain ⟨v, hv, hvZero⟩ := exists_rareSingleVector S hf
  obtain ⟨u, hu, hSymbol⟩ := ordinary_vacuum_graph S hf hStone
  have hSingle : u = (-Complex.I) • v := by
    apply QG.Recognition.eqByTotal S.total
    rintro ⟨g, hg⟩
    change ⟪S.expVec g, u⟫_ℂ = ⟪S.expVec g, (-Complex.I) • v⟫_ℂ
    rw [hSymbol hg, inner_smul_right, single_coherent_pair S hg hv hvZero]
  rw [graphUnique hy hu, hSingle, inner_smul_left, hOrthogonal v (hvZero 2 (by decide)), mul_zero]

end QG.Scalar.Measurements.Laboratory
