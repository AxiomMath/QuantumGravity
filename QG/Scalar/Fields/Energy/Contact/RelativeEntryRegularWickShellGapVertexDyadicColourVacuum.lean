import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedDefect

/-! Each literal projected shell annihilates the vacuum of its active annulus. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

theorem wickVertexDyadic_projectedShell_annulusVacuum {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
    let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio 1)
    let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
    M.comp P = 0 ∧ P.comp M = 0 := by
  intro ann ha P M
  have hZero (u v : H.E) : ⟪u, (0 : Op H) v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ s ℓ I S 0 (fun _ => 0) D u v := by
    simp [wickVertexDyadic_windowForm, wickVertexDyadic_shellContact, wickVertexCubeTranslatedForm,
      relativeEntry_countMiddle, countMiddleTranslate]
  have hProjZero : wickVertexDyadic_projectedShell S c.hbar wE wSq 0 = 0 := by
    simpa only [sub_self] using wickVertexDyadic_projectedShell_sub S c.hbar wE wSq U U
  obtain ⟨hLeft, hRight, _, _⟩ := wickVertexDyadic_projectedWindowDefect C c R ρ hs hℓ I hI
    S cap 0 F (fun _ => 0) hF (fun _ => by norm_num) hCap (fun _ _ => rfl)
    (threshold := 0) (fun a h => ((Nat.cast_nonneg (α := ℝ) a).not_gt h).elim)
    D wE wSq U 0 hU hZero
  simpa only [map_zero, add_zero, hProjZero, sub_zero, zero_add] using And.intro hLeft hRight

end QG.Scalar.Fields
