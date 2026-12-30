import QG.Approximation.Regulators.BareLaw
import QG.Approximation.Regulators.Observation

/-! Each active jet has a realization with its true minimum and the permanent projected phase, before applying the chosen wall. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {g s k : ℕ} {hbar c : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {r : Reference hh U} {q : SymbolPoly (g+s)}

theorem Reference.StrictTrial.realize (h : r.StrictTrial (polyQuant hbar q) k c)
    (D : Resolution g s) (hk : 1 ≤ k) (hd : ∀ a ∈ q, a.2.length ≤ 2*k) :
    ∃ O : ScalarModel.Oscillator H hbar g s, r.Sees (polyQuant hbar q) O := by
  obtain ⟨w,C,hC,hw⟩ := list_order hh U k (coeffNorm_nonneg q)
  have he := h.order (hw q hd le_rfl)
  have ht (i j) : conj (coreEntry hh U (polyQuant hbar q) i j) =
      coreEntry hh U (polyQuant hbar q) j i := by
    rw [coreEntry,coreEntry,inner_conj_symm,core_quant_symmetric]
  obtain ⟨A,hA,hdom⟩ := bare_law (occupationBasis hh U) hk h.pos
    (add_nonneg hC zero_le_one) he ht h.trial.positive
  obtain ⟨e,E,hE⟩ := bare_minimum hA (core_one_ne hh U)
  let v := oriented hh U E hE.attained (core hh U r.r)
  have hv := oriented_norm hh U E hE.attained (core hh U r.r)
  have hg : Graph A.operator v (e • v) := by
    simpa only [zero_add] using (hE.shifted v 0).mp
      (oriented_ground hh U E hE.attained (core hh U r.r))
  let O := QG.Oscillator.install hh D U E hE.positive v hv A.operator e (A.real id measurable_id)
    hE.lower hg hE.shifted (fun z => bare_displacement hh U hk hdom D z v hg.choose)
  refine ⟨O,h.trial.sees hA.form.columns hA.core ?_⟩
  intro hr
  exact oriented_of_groundProjection_ne hh U O.dyn hE.attained _ hr

end QG.Approximation
