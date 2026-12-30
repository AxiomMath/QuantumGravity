import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedCompression
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedDefect
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowReference

/-! Exact compression of the projected physical shell and its uncut reference. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

private theorem wickVertexDyadic_projectedShell_signedCompression {H : Hilbert}
    (S : Sectors H) (ħ wE wSq : ℝ) {p : Set ℝ} (hp : MeasurableSet p) (V : Op H) :
    let Q := (S.fock ħ).energy.P p
    let U := Q.comp (V.comp Q)
    Q.comp ((wickVertexDyadic_projectedShell S ħ wE wSq (V + V.adjoint)).comp Q) =
      wickVertexDyadic_projectedShell S ħ wE wSq (U + U.adjoint) := by
  intro Q U
  have hQ : Q.adjoint = Q := (S.fock ħ).energy.symm _ hp
  have hAdj : U.adjoint = Q.comp (V.adjoint.comp Q) := by
    simp only [U, ContinuousLinearMap.adjoint_comp, hQ, ContinuousLinearMap.comp_assoc]
  rw [wickVertexDyadic_projectedShell_energyCompression S ħ wE wSq hp hp,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hAdj]

theorem wickVertexDyadic_projectedWindowCompatibility {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) {H : Hilbert} (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (wE wSq : ℝ) {d D : ℝ} (hd : d ≤ D) (U V : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F d u v)
    (hV : ∀ u v, ⟪u, V v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let Q := (S.fock c.hbar).energy.P (Iic d)
    let avg := wickVertexDyadic_projectedShell S c.hbar wE wSq
    Q.comp ((avg (V + V.adjoint)).comp Q) = avg (U + U.adjoint) := by
  intro Q avg
  have hUV := (wickVertexDyadic_windowCompatibility C c R ρ s ℓ I S cap F wE wSq hd U V hU hV).1
  exact (wickVertexDyadic_projectedShell_signedCompression S c.hbar wE wSq measurableSet_Iic V).trans
    (congrArg (fun A : Op H => avg (A + A.adjoint)) hUV)

theorem wickVertexDyadic_projectedReferenceCompatibility {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap refCap : ℕ) (F G : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (hG : ∀ a, |G a| ≤ 1) (hRef : ∀ a, refCap < a → G a = 0)
    {threshold : ℝ} (hAgree : ∀ a : ℕ, (a : ℝ) < threshold → F a = G a)
    (wE wSq : ℝ) {d D : ℝ} (hd : d ≤ D)
    (hFloor : d < (c.hbar / (24*s*ℓ)) * (threshold + 1))
    (U V : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F d u v)
    (hV : ∀ u v, ⟪u, V v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S refCap G D u v) :
    let Q := (S.fock c.hbar).energy.P (Iic d)
    let avg := wickVertexDyadic_projectedShell S c.hbar wE wSq
    Q.comp ((avg (V + V.adjoint)).comp Q) = avg (U + U.adjoint) := by
  intro Q avg
  let E := (S.fock c.hbar).energy
  let W := Q.comp (V.comp Q)
  have hW := wickVertexDyadic_windowForm_compression C c R ρ s ℓ I S refCap G hd V hV
  have hComp : Q.comp ((avg (V + V.adjoint)).comp Q) = avg (W + W.adjoint) :=
    wickVertexDyadic_projectedShell_signedCompression S c.hbar wE wSq measurableSet_Iic V
  obtain ⟨_, _, hZero, _⟩ := wickVertexDyadic_projectedWindowDefect C c R ρ hs hℓ I hI
    S cap refCap F G hF hG hCap hRef hAgree d wE wSq U W hU hW
  have hWindow : (avg (U + U.adjoint) - avg (W + W.adjoint)).comp Q = 0 :=
    wickVertexDyadic_zero_energy_window E _ hFloor hZero
  have hSelf (A : Op H) (hA : Q.comp ((avg (A + A.adjoint)).comp Q) =
      avg (A + A.adjoint)) : (avg (A + A.adjoint)).comp Q = avg (A + A.adjoint) := by
    rw [← hA, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      (wickVertexDyadic_windowAbsorb E (le_refl d)).1]
  have hSmall := wickVertexDyadic_projectedWindowCompatibility C c R ρ s ℓ I S cap F wE wSq
    (le_refl d) U U hU hU
  have hSmallRef := wickVertexDyadic_projectedWindowCompatibility C c R ρ s ℓ I S refCap G wE wSq
    (le_refl d) W W hW hW
  rw [ContinuousLinearMap.sub_comp, hSelf U hSmall, hSelf W hSmallRef, sub_eq_zero] at hWindow
  exact hComp.trans hWindow.symm

end QG.Scalar.Fields
