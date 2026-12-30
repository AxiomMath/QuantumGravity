import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedAverages

/-! Generator graph identification on the precise low-occupation Wick
rows used by the chronological two-colour product. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private orderedOccupation_idempotent from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns

variable {H : Hilbert}

private theorem installed_graph_smul {A : PartialOp H} {v w : H.E}
    (h : Graph A v w) (z : ℂ) : Graph A (z • v) (z • w) :=
  graphMem.mpr (A.graph.smul_mem z (graphMem.mp h))

private theorem installed_price_sub {E : Spectrum H} {p C₀ C₁ : ℝ} {v₀ v₁ : H.E}
    (h₀ : E.graphBound p v₀ C₀) (h₁ : E.graphBound p v₁ C₁) :
    E.graphBound p (v₀-v₁) (C₀+C₁) := by
  obtain ⟨w₀, hw₀, hn₀⟩ := h₀
  obtain ⟨w₁, hw₁, hn₁⟩ := h₁
  exact ⟨w₀-w₁,
    graphMem.mpr ((E.power p).graph.sub_mem (graphMem.mp hw₀) (graphMem.mp hw₁)),
    (norm_sub_le _ _).trans (add_le_add hn₀ hn₁)⟩

private theorem installed_price_smul {E : Spectrum H} {p C : ℝ} {v : H.E}
    (h : E.graphBound p v C) (z : ℂ) : E.graphBound p (z • v) (‖z‖*C) := by
  obtain ⟨w, hw, hn⟩ := h
  refine ⟨z • w, installed_graph_smul hw z, ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

/-- A single ordered second generator column. The installation
premise identifies only the needed input of each generator with the
averaged Wick row. The two local graph prices are computed on an
unamplified input, so the amplitude-`L` column costs (L^{-1}). -/
theorem rareReturn_ordered_installed_secondColumn {E G₀ G₁ : Spectrum H}
    (S : Sectors H) (oneTwo₀ twoThree₀ oneTwo₁ twoThree₁ : Op H)
    {a : H.E} (ha : rareReturn_orderedOccupation S 1 a = a)
    {L p Creturn Crise : ℝ} (hL : 0 < L)
    (hSingle : Graph G₀.operator a (rareReturn_orderedLowAction S oneTwo₀ twoThree₀ a))
    (hPair : Graph G₁.operator (rareReturn_orderedRaise S 1 oneTwo₀ a)
      (rareReturn_orderedLowAction S oneTwo₁ twoThree₁ (rareReturn_orderedRaise S 1 oneTwo₀ a)))
    (hReturn : E.graphBound p ((rareReturn_orderedRaise S 1 oneTwo₁).adjoint
      (rareReturn_orderedRaise S 1 oneTwo₀ a)) (Creturn/L^2))
    (hRise : E.graphBound p (rareReturn_orderedRaise S 2 twoThree₁
      (rareReturn_orderedRaise S 1 oneTwo₀ a)) (Crise/L^2)) :
    let y := (L : ℂ) • (-Complex.I • rareReturn_orderedRaise S 1 oneTwo₀ a)
    let z := (L : ℂ) • ((rareReturn_orderedRaise S 1 oneTwo₁).adjoint
      (rareReturn_orderedRaise S 1 oneTwo₀ a) -
      rareReturn_orderedRaise S 2 twoThree₁ (rareReturn_orderedRaise S 1 oneTwo₀ a))
    Graph G₀.operator ((L : ℂ) • a) y ∧
      Graph G₁.operator y z ∧ E.graphBound p z ((Creturn+Crise)/L) := by
  intro y z
  let v := rareReturn_orderedRaise S 1 oneTwo₀ a
  have hv : rareReturn_orderedOccupation S 2 v = v := by
    change rareReturn_orderedOccupation S 2
      (rareReturn_orderedOccupation S 2 (oneTwo₀ (rareReturn_orderedOccupation S 1 a))) = _
    exact orderedOccupation_idempotent S 2 _
  rw [rareReturn_ordered_first_single S _ _ ha] at hSingle
  rw [rareReturn_ordered_first_pair S _ _ hv] at hPair
  have hPair' := installed_graph_smul hPair (-Complex.I)
  rw [smul_smul, neg_mul, ← pow_two, Complex.I_sq, neg_neg, one_smul] at hPair'
  refine ⟨installed_graph_smul hSingle (L : ℂ), installed_graph_smul hPair' (L : ℂ), ?_⟩
  have h := installed_price_smul (installed_price_sub hReturn hRise) (L : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg hL.le] at h
  convert h using 1
  field_simp [hL.ne']

/-- First generator column on the original two-particle shear input.
The two signs are forced by the adjoint and the signed Stone
generator, and the two row prices are added on the same graph. -/
theorem rareReturn_ordered_installed_shearColumn {E G : Spectrum H}
    (S : Sectors H) (oneTwo twoThree : Op H)
    {b : H.E} (hb : rareReturn_orderedOccupation S 2 b = b)
    {L p Creturn Crise : ℝ}
    (hPair : Graph G.operator b (rareReturn_orderedLowAction S oneTwo twoThree b))
    (hReturn : E.graphBound p ((rareReturn_orderedRaise S 1 oneTwo).adjoint b) (Creturn/L))
    (hRise : E.graphBound p (rareReturn_orderedRaise S 2 twoThree b) (Crise/L)) :
    let y := Complex.I • ((rareReturn_orderedRaise S 1 oneTwo).adjoint b -
      rareReturn_orderedRaise S 2 twoThree b)
    Graph G.operator b y ∧ E.graphBound p y ((Creturn+Crise)/L) := by
  intro y
  rw [rareReturn_ordered_first_pair S oneTwo twoThree hb] at hPair
  refine ⟨hPair, ?_⟩
  have h := installed_price_smul (installed_price_sub hReturn hRise) Complex.I
  rw [Complex.norm_I, one_mul, ← add_div] at h
  exact h

end QG.Scalar.Fields
