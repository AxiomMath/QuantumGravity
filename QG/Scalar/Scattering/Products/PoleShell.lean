import QG.Scalar.Scattering.Products.PoleShellSupport
import QG.Scalar.Scattering.Products.PoleShellZeroCap
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedWindow

/-! On a single, the occupation insertion only reads the value at zero.
The applied shell estimate is therefore independent of both the size
of the physical cap and the energy window. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Fields Boson

theorem poleShell_bound {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
      (∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
        ∃! t, t ∈ I ∧ k ∈ t.region) →
    ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
    ∀ (cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → (∀ a, cap < a → F a = 0) →
    ∀ U : Op H, (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) →
    ∀ wE wSq (v : H.E), (S.fock c.hbar).number.P {1} v = v →
      ‖wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint) v‖ ≤
        K * ℓ ^ 120 / s * ‖v‖ := by
  obtain ⟨K, hk, h⟩ := poleShell_zeroCap C c R hρ hρ₀ hρ₁
  obtain ⟨_, _, href⟩ := wickVertexDyadic_projectedWindowOperator C c R hρ hρ₀ hρ₁
  refine ⟨K, hk, ?_⟩
  intro s ℓ hs hℓ I hI hcover H S D hD cap F hF hcap U hU wE wSq v hv
  let F₀ (a : ℕ) := if a = 0 then F a else 0
  have hF₀ (a : ℕ) : |F₀ a| ≤ 1 := by
    unfold F₀
    split
    · exact hF _
    · norm_num
  obtain ⟨V, -, hV, -⟩ := href hs hℓ I hI hcover S hD 0 F₀ hF₀
    (fun a ha => ite_eq_right (ne_of_gt ha)) le_rfl le_rfl
  rw [poleShell_compare C c R ρ hs hℓ I hI S cap F hF hcap D wE wSq U V hU hV v hv]
  exact h hs hℓ I hI S hD F₀ hF₀ V hV wE wSq v hv

end QG.Scalar.Scattering
