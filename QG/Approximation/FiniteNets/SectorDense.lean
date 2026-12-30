import QG.Approximation.FiniteNets.SectorCell

/-! Resolve both signs of every cell, including the zero cell, without assuming simplicity of the energy. -/

noncomputable section
open Set Submodule
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition QG.Boson

variable {H : Hilbert} {hbar t : ℝ} {D : Dynamics H hbar} {S : Sectors H}
    (a : LetterSymmetries S D.S)

private theorem halves {M : Submodule ℂ H.E} {x y : H.E} (hp : x + y ∈ M)
    (hm : x - y ∈ M) : x ∈ M := by
  have he := M.add_mem hp hm
  rw [show x + y + (x-y) = (2:ℂ) • x by rw [two_smul ℂ]; abel] at he
  exact (M.smul_mem_iff (two_ne_zero (α := ℂ))).mp he

include a in
private theorem signs_span (M : Submodule ℂ H.E)
    (h : ∀ b (x : H.E), x ∈ sectorCell S D.energy t b → x ∈ M)
    (n : ℕ) (x : H.E) (hx : InCell D.energy t (n*t) x) (hr : S.mate x = x) :
    x ∈ M := by
  have hs : InCell D.energy t (n*t) (S.sign x) := by
    unfold InCell
    rw [a.sign_law]
    exact hx
  apply halves (y := S.sign x)
  · refine h (n,true) _ ⟨hx.add hs,?_,?_⟩
    · rw [S.mate_add,S.sign_commutes x,hr]
    change _ = (1:ℂ) • _
    rw [map_add,S.sign_sq,add_comm,one_smul]
  refine h (n,false) _ ⟨hx.sub hs,?_,?_⟩
  · change S.mateEquiv _ = _
    rw [map_sub]
    change S.mate x - S.mate (S.sign x) = _
    rw [S.sign_commutes x,hr]
  change _ = (-1:ℂ) • _
  rw [map_sub,S.sign_sq,neg_one_smul,neg_sub]

include a in
theorem sectorCell_dense (t : ℝ) :
    Dense (span ℂ (⋃ i, (sectorCell S D.energy t i : Set H.E)) : Set H.E) := by
  apply cells_total (E := D.energy) (t := t)
  intro n x hx
  have hm : InCell D.energy t (n*t) (S.mate x) := by
    unfold InCell
    rw [a.mate_law]
    exact hx
  have hs := signs_span (t := t) a (span ℂ (⋃ i, (sectorCell S D.energy t i : Set H.E)))
    (fun i _ hi => subset_span (mem_iUnion.mpr ⟨i,hi⟩)) n
  apply halves (y := S.mate x)
  · exact hs _ (hx.add hm) (by rw [S.mate_add,S.mate_sq,add_comm])
  apply (smul_mem_iff _ Complex.I_ne_zero).mp
  refine hs _ ((hx.sub hm).smul _) ?_
  rw [S.mate_smul,Complex.conj_I]
  have he : S.mate (x - S.mate x) = -(x - S.mate x) := by
    rw [neg_sub]
    change S.mateEquiv _ = _
    rw [map_sub]
    exact congrArg (S.mate x - ·) (S.mate_sq x)
  rw [he,neg_smul,smul_neg,neg_neg]

end QG.Approximation
