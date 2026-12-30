import QG.Scalar.Fields.Operators.CutGraph
import QG.Boson.SmoothCut

/-! The order-one weighted Stone estimate on the exact cut generator and its
physical transport. The input energy is measured after pulling back by the
installed field identification. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {H : Hilbert}

/-- The linear and quadratic removal bounds give an order-one norm bound on
    the actual cut Stone graph, including its domain, for weighted amplitudes. -/
theorem response_cut_stone_price (a : Shear c) (S : Sectors H) (B : WhiteBasis)
    {f : Amp} (hf : Amplitude f)
    (h₁ : Amplitude (weightAmp (labelWeight 1) f))
    (h₀ : Amplitude (weightAmp (labelWeight 0) f)) :
    ∃ C ≥ (0 : ℝ), ∀ v z : H.E, Graph ((S.fock c.hbar).energy.power 1) v z →
      ∃ d, Graph (generators a S B f).1.operator v d ∧ ‖d‖ ≤ C * ‖z‖ := by
  let E := (S.fock c.hbar).energy
  have hE := S.energyScale c.quantum
  obtain ⟨s, hs, hWaves⟩ := hE.inverse
  obtain ⟨C, hC, D, hD, hSymbol⟩ :=
    a.realizes_symbol S hs (Removal.graphInverse E) (Removal.graphInverse_self hE.nonnegative)
      hWaves 0
  let M := C * normAmp (weightAmp (labelWeight 1) f) +
    D * normAmp (weightAmp (labelWeight 0) f)
  have hM : 0 ≤ M := by
    dsimp [M]
    exact add_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _))
      (mul_nonneg hD.le (Real.sqrt_nonneg _))
  obtain ⟨T, _, _, hT, _, _, hGraph, _, _⟩ :=
    Removal.extend_realization c.quantum hE.nonnegative (hE.core zero_le_one)
      (hSymbol f hf h₁ h₀) (cut_graph a S B hf (generators_spec a S B hf).1)
  refine ⟨M, hM, fun v z hz => ⟨T z, ?_, (T.le_opNorm z).trans ?_⟩⟩
  · have he := (Removal.graphInverse_iff hE.nonnegative 1 v z).mp (by exact_mod_cast hz)
    rw [he]
    exact hGraph z
  · exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)

/-- The same estimate for the true signed physical Stone generator. The
    graph input measures the actual entering column in cut coordinates. -/
theorem response_physical_stone_price {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {f : Amp} (hf : Amplitude f)
    (h₁ : Amplitude (weightAmp (labelWeight 1) f))
    (h₀ : Amplitude (weightAmp (labelWeight 0) f)) :
    ∃ C ≥ (0 : ℝ), ∀ u z : x.H.E,
      Graph ((S.fock c.hbar).energy.power 1) (x.J.symm u) z →
      ∃ d, Graph (w.Φ f).operator u d ∧ ‖d‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC, hCut⟩ := response_cut_stone_price a S B hf h₁ h₀
  refine ⟨C, hC, fun u z hz => ?_⟩
  obtain ⟨d, hd, hNorm⟩ := hCut _ _ hz
  refine ⟨x.J d, ?_, by simpa only [x.J.norm_map] using hNorm⟩
  change Graph ((w.Φ f).mult freq) u (x.J d)
  simpa only [x.J.apply_symm_apply] using (field_graph x a S B hx w hf freqMeas _ _).mp hd

end QG.Scalar.Fields
