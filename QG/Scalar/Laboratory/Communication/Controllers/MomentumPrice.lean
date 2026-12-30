import QG.Scalar.Laboratory.Communication.Controllers.JointRestriction

/-! One limit on the free graph and a separate estimate on the joint graph
of the limiting kernel suffice. Restriction supplies each finite joint
operator and identifies the two limits on the same argument. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {H : Hilbert} {S : Sectors H} {R : Smoothing}

/-- The scalar entry is in ordinary momentum measure. The mode kernel
includes the spin coordinates in counting measure. The two normal forms
at the limit use the very same kernel. -/
def MomentumPrice (c : Constants) (S : Sectors H)
    (F : ℝ → Space3 → ℕ → Amp → Amp → ℂ) : Prop :=
  ∃ B ≥ (0 : ℝ), ∀ ρ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ r : Space3,
    ∃ (d e : ℕ) (K : ℕ → Modes d × Modes e → ℂ) (L : Modes d × Modes e → ℂ)
      (U : ℕ → Op H) (T : Op H),
      (∀ n, MemLp (K n) 2 ((dm d).prod (dm e))) ∧
      (∀ n f g, Amplitude f → Amplitude g → F ρ r n f g = Removal.symbol (K n) f g) ∧
      (∀ n v w, ⟪v, U n w⟫_ℂ = normal S (K n) v (graphInverse (S.fock c.hbar).energy 3 w)) ∧
      (∀ v w, ⟪v, T w⟫_ℂ = normal S L v (graphInverse (S.fock c.hbar).energy 3 w)) ∧
      (∀ n, ‖U n‖ ≤ M) ∧ (∀ w, Tendsto (fun n => U n w) atTop (𝓝 (T w))) ∧
      (2 ≤ ρ → ∃ V : Op H, ‖V‖ ≤ B * ρ^(-3:ℤ) * (1 + Real.log ρ)^B ∧
        ∀ v w, ⟪v, V w⟫_ℂ = normal S L v (graphInverse (S.jointEnergy c.hbar 1) 3 w))

theorem MomentumPrice.applied {F : ℝ → Space3 → ℕ → Amp → Amp → ℂ} {A : SplitSymbol}
    (price : MomentumPrice c S F)
    (entry : ∀ {ρ : ℝ}, 0 < ρ → ∀ r n {f g : Amp}, Amplitude f → Amplitude g →
      Integrable (symbolEntry R ρ r A n f g) ∧ (∫ p, symbolEntry R ρ r A n f g p) = F ρ r n f g) :
    SymbolPrice c S R A := by
  obtain ⟨P, _, restrict⟩ := jointRestriction S c
  obtain ⟨B, hB, bound⟩ := price
  refine symbolPrice_of_normal ⟨B, hB, ?_⟩
  intro ρ hρ
  obtain ⟨M, hM, width⟩ := bound ρ hρ
  refine ⟨M, hM, ?_⟩
  intro r
  obtain ⟨d,e,K,L,U,T,hK,hSym,hU,hT,hNorm,hLimit,hWide⟩ := width r
  refine ⟨d, e, 3, 3, K, U, fun n => (U n).comp P, T.comp P, le_rfl, by decide, hK, ?_,
    hU, ?_, hNorm, fun v => hLimit (P v), ?_⟩
  · intro n f g hf hg
    obtain ⟨hInt, hEq⟩ := entry hρ r n hf hg
    exact ⟨hInt, hEq.trans (hSym n f g hf hg)⟩
  · intro n v w
    rw [ContinuousLinearMap.comp_apply, hU, restrict]
  · intro hρ₂
    obtain ⟨V, hV, form⟩ := hWide hρ₂
    have same : T.comp P = V := by
      apply ContinuousLinearMap.ext
      intro w
      apply ext_inner_left ℂ
      intro v
      rw [ContinuousLinearMap.comp_apply, hT, restrict, form]
    rwa [same]

end QG.Scalar.Measurements.Laboratory
