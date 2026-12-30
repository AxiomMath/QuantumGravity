import QG.Scalar.Laboratory.Communication.Probes.ListMixedPrice
import QG.Scalar.Laboratory.Communication.Probes.ListPurePrice
import QG.Scalar.Laboratory.Communication.Probes.ListRecombine
import QG.Scalar.Laboratory.Communication.Probes.ListWidth

/-! Third joint-graph estimates for the limiting ordered entries. The
costly norm is used to justify recombination on the transported domain. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

variable {H : Hilbert} (c : Constants) (S : Sectors H)

namespace SignSplit

variable (P : SignSplit a d e)

private theorem core_price (R : Smoothing) (hl : 2 ≤ d + e) (hu : d + e ≤ 4) :
    ∃ B ≥ (0 : ℝ), ∀ {ρ : ℝ}, 0 < ρ → ∀ {D : ℝ}, 0 < D →
      ∀ K : Modes d × Modes e → ℂ, Measurable K →
        (∀ p, ‖K p‖ ≤ D * listCore R a ρ (P.collect (p.1.1,p.2.1))) →
        JointEstimate c S K (D * (B * ρ^(-3 : ℤ))) := by
  by_cases hp : d = 0 ∨ e = 0
  · exact P.pure_price c S R hl hu hp
  exact P.mixed_price c S R hu ⟨0,by omega⟩ ⟨0,by omega⟩

/-- The graph and large-width estimate on the actual limit. The
small-frequency remainder uses a tensor bound even for mixed signs. -/
theorem joint_price (R : Smoothing) (hl : 2 ≤ d + e) (hu : d + e ≤ 4) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ ρ ≥ (2 : ℝ), ∀ (s : Spins m) (Z : Shell m → ℂ),
      Measurable Z → (∀ q, ‖Z q‖ ≤ C * listEnvelope R a ρ q) →
      MemLp (costly 0 (P.kernel s Z)) 2 ((dm d).prod (dm e)) →
      JointEstimate c S (P.kernel s Z) (B * ρ^(-3 : ℤ) * (1 + Real.log ρ)^B) := by
  obtain ⟨D,hD,hMain⟩ := P.core_price c S R hl hu
  obtain ⟨U,hU,hSmall⟩ := labSplitHigherNormal_jointEnergy S c.quantum hu
  let A := U * (C * 24^m * ‖(weighted_prod_mem m).toLp _‖)
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨B,hB,hWidth⟩ := list_width m hC hD hA
  refine ⟨B,hB,?_⟩
  intro ρ hρ s Z hZ hDom hK
  have hρ₀ : 0 < ρ := by linarith
  have hLog : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
  let T := P.kernel s ((moderate ρ m).indicator Z)
  have hT : Measurable T := P.kernel_measurable s (hZ.indicator (moderate_measurable ρ m))
  have h₁ := hMain hρ₀ (show 0 < (C + 1) * (6 * (1 + Real.log ρ))^m by positivity) T hT
    (P.moderate_kernel s R hC hρ hDom)
  obtain ⟨hDiff,hNorm⟩ := P.small_kernel R s hC hρ hZ hDom
  obtain ⟨W,hW,hEntry⟩ := hSmall hDiff
  have h₂ : JointEstimate c S (P.kernel s Z - T) (A * ρ^(-3 : ℤ)) :=
    ⟨W,hW.trans ((mul_le_mul_of_nonneg_left hNorm hU).trans_eq (mul_assoc _ _ _).symm),hEntry⟩
  obtain ⟨V,hV,hForm⟩ := joint_recombine c S hu hK (P.moderate_mem s ρ hK) h₁ h₂
  exact ⟨V,hV.trans (hWidth ρ hρ),hForm⟩

end SignSplit

end QG.Scalar.Measurements.Laboratory
