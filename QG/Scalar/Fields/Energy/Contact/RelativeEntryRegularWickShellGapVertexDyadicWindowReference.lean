import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowDefect

/-! Compatibility of the owning-cell plane across auxiliary plateau choices. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

theorem wickVertexDyadic_windowForm_compression {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) {H : Hilbert} (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) {d D : ℝ} (hd : d ≤ D) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let Q := (S.fock c.hbar).energy.P (Iic d)
    ∀ u v, ⟪u, (Q.comp (U.comp Q)) v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F d u v := by
  intro Q u v
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, show Q.adjoint = Q from
    (S.fock c.hbar).energy.symm _ measurableSet_Iic, hU]
  have hAbsorb (x : H.E) : (S.fock c.hbar).energy.P (Iic D) (Q x) = Q x :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb (S.fock c.hbar).energy hd).1 x
  unfold wickVertexDyadic_windowForm
  simp only [hAbsorb, Q]

/-- Auxiliary profiles may depend on the energy window. If both
plateaux cover the smaller window, their averaged signed contacts
represent one and the same compressed owning-cell plane. -/
theorem wickVertexDyadic_referenceWindowCompatibility {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    {H : Hilbert} (S : Sectors H) (cap refCap : ℕ) (F G : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (hG : ∀ a, |G a| ≤ 1) (hRef : ∀ a, refCap < a → G a = 0)
    (threshold refThreshold : ℝ)
    (hOne : ∀ a : ℕ, (a : ℝ) < threshold → F a = 1)
    (hRefOne : ∀ a : ℕ, (a : ℝ) < refThreshold → G a = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2 * c.hbar ≤ C₁) (hC₂ : 2 * c.hbar^2 ≤ C₂)
    {d D : ℝ} (hd : d ≤ D)
    (hFloor : d < (c.hbar / (24*s*ℓ)) * (threshold + 1))
    (hRefFloor : d < (c.hbar / (24*s*ℓ)) * (refThreshold + 1))
    (U V : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F d u v)
    (hV : ∀ u v, ⟪u, V v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S refCap G D u v) :
    let E := (S.fock c.hbar).energy
    let Q := E.P (Iic d)
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let avg (X : Op H) := relativeEntry_countOrderedAverages E Sq (C₁/s) (C₂/s^2)
      X wickVertexPlateauWindow_integrable
    Q.comp ((avg (V + V.adjoint)).comp Q) = avg (U + U.adjoint) := by
  intro E Q Sq avg
  let W := Q.comp (V.comp Q)
  have hW := wickVertexDyadic_windowForm_compression C c R ρ s ℓ I S refCap G hd V hV
  have hComp : Q.comp ((avg (V + V.adjoint)).comp Q) = avg (W + W.adjoint) :=
    (wickVertexDyadic_windowCompatibility C c R ρ s ℓ I S refCap G
      (C₁/s) (C₂/s^2) hd W V hW hV).2
  obtain ⟨_, hZero, _⟩ := wickVertexDyadic_windowDefect C c R hρ hρ₀ hρ₁ hs hℓ I hI hCover
    S cap refCap F G hF hCap hG hRef threshold refThreshold hOne hRefOne
    hC₁ hC₂ d hRefFloor U W hU hW
  have hAgree : (avg (U + U.adjoint) - avg (W + W.adjoint)).comp Q = 0 :=
    wickVertexDyadic_zero_energy_window E _ hFloor hZero
  have hSelf (X : Op H) (hX : Q.comp ((avg (X + X.adjoint)).comp Q) =
      avg (X + X.adjoint)) : (avg (X + X.adjoint)).comp Q = avg (X + X.adjoint) := by
    rw [← hX, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      (wickVertexDyadic_windowAbsorb E (le_refl d)).1]
  have hSmall : Q.comp ((avg (U + U.adjoint)).comp Q) = avg (U + U.adjoint) :=
    (wickVertexDyadic_windowCompatibility C c R ρ s ℓ I S cap F
      (C₁/s) (C₂/s^2) (le_refl d) U U hU hU).2
  have hSmallRef : Q.comp ((avg (W + W.adjoint)).comp Q) = avg (W + W.adjoint) :=
    (wickVertexDyadic_windowCompatibility C c R ρ s ℓ I S refCap G
      (C₁/s) (C₂/s^2) (le_refl d) W W hW hW).2
  change (avg (U + U.adjoint) - avg (W + W.adjoint)).comp Q = 0 at hAgree
  rw [ContinuousLinearMap.sub_comp, hSelf U hSmall, hSelf W hSmallRef, sub_eq_zero] at hAgree
  exact hComp.trans hAgree.symm

end QG.Scalar.Fields
