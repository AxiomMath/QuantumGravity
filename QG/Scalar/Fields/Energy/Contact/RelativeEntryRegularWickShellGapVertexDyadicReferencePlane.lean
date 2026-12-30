import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowPlane
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicFiniteWindow

/-! The uncut owning-cell plane on the entire reference energy window. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

/-- Coverage of the reference plateau by its first physical energy floor
removes the ordered count cut on every adjacent sector block of the
bounded window. The plane integral includes the original shell measure,
the owning-cell frame and the physical square-root scale. -/
theorem wickVertexDyadic_referenceWindowPlane {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    (hCover : ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
      ∃! t, t ∈ I ∧ k ∈ t.region)
    {H : Hilbert} (S : Sectors H) (m cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (threshold : ℝ) (hOne : ∀ a : ℕ, (a : ℝ) < threshold → F a = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2 * c.hbar ≤ C₁) (hC₂ : 2 * c.hbar^2 ≤ C₂)
    (D : ℝ) (hFloor : D < (c.hbar / (24*s*ℓ)) * (threshold + 1)) (V : Op H)
    (hV : ∀ u v, ⟪u, V v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) :
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let Q := E.P (Iic D)
    let M := relativeEntry_countOrderedAverages E Sq (C₁/s) (C₂/s^2)
      (V + V.adjoint) wickVertexPlateauWindow_integrable
    ∃ L : Op H,
      (∀ u v : H.E,
        let K (x y : H.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s I
          (S.wave (2+m) x) (S.wave (1+m) y) p ∂relativeEntry_wickShellMeasure m
        ⟪u, L v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + conj (K v u))) ∧
      ∀ (a b : ℕ), (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m) →
        (countNumberSector S a).comp (M.comp (countNumberSector S b)) =
          (countNumberSector S a).comp ((Q.comp (L.comp Q)).comp (countNumberSector S b)) := by
  intro E Sq Q M
  obtain ⟨B, L, hL, _, _, hE, _, hBlock⟩ :=
    wickVertexDyadic_windowPlane C c R hρ hρ₀ hρ₁ hs hℓ I hI hCover S m cap F hF hCap
      threshold hOne hC₁ hC₂ D V hV
  have hLow : (B - L).comp Q = 0 :=
    wickVertexDyadic_zero_energy_window E (B - L) hFloor hE
  rw [ContinuousLinearMap.sub_comp, sub_eq_zero] at hLow
  exact ⟨L, hL, fun a b hab => (hBlock a b hab).trans (by rw [hLow])⟩

end QG.Scalar.Fields
