import QG.Scalar.Laboratory.Paths.PathHalfEnergy
import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection

/-! The selected inner splitting map preserves homogeneous half energy. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering

/-- The registered mixed graph estimate at energy order one half and number
order zero gives the homogeneous path estimate with constant `1 + ε`. -/
theorem pathHalfEnergy_of_accurate {H : Hilbert} {S : Sectors H} {c : Constants}
    {q : ℕ} {ε : ℝ} {U : Unitary H H} (hq : 1 ≤ q) (he : 0 ≤ ε)
    (fit : QG.Scalar.Integration.RegisteredSplitting.Accurate S c q ε U) :
    PathHalfEnergy (S.fock c.hbar).energy U := by
  let T := ((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
    (wickVertexDyadic_jointSymbol (1 / 2) 0)
  have hGraph (v y : H.E) :
      Graph T v y ↔ Graph ((S.fock c.hbar).energy.mult (radialFockEnergySymbol 0 (1 / 2))) v y := by
    dsimp only [T]
    rw [wickVertexDyadic_jointGraph_sector S c.quantum.le (by norm_num) le_rfl,
      S.energy_graph (radialFockEnergySymbol_measurable 0 (1 / 2))]
    simp only [radialFockEnergySymbol, zero_add, Real.rpow_zero, mul_one]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨1 + ε, add_nonneg zero_le_one he, ?_⟩
  intro v y hy
  obtain ⟨z, hz, hNorm⟩ := fit.2 (pE := 1 / 2) (pN := 0)
    (by norm_num) ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hq') le_rfl (Nat.cast_nonneg q)
    ((hGraph v y).mpr hy)
  exact ⟨z, (hGraph (U v) z).mp hz, hNorm⟩

end QG.Scalar.Laboratory
