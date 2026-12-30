import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedCompression
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectionOrder
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicReferencePlane

/-! Exact owning-cell plane representation of the fully projected reference shell. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

/-- The literal projected reference shell on every adjacent sector pair
is the sharp energy compression of the spatial projection of the uncut
owning-cell plane. The count cutoff and both spectral averages have
been removed on that window. -/
theorem wickVertexDyadic_projectedReferencePlane {N : ℕ} (C : WickVertexCubeFamily N)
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
    let Q := (S.fock c.hbar).energy.P (Iic D)
    let M := wickVertexDyadic_projectedShell S c.hbar (C₁/s) (C₂/s^2) (V + V.adjoint)
    ∃ L : Op H,
      (∀ u v : H.E,
        let K (x y : H.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s I
          (S.wave (2+m) x) (S.wave (1+m) y) p ∂relativeEntry_wickShellMeasure m
        ⟪u, L v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + conj (K v u))) ∧
      ∀ (a b : ℕ), (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m) →
        (countNumberSector S a).comp (M.comp (countNumberSector S b)) =
          (countNumberSector S a).comp
            ((Q.comp ((wickVertexDyadic_physicalSymmetry S L).comp Q)).comp (countNumberSector S b)) := by
  intro Q M
  obtain ⟨L, hL, hBlock⟩ :=
    wickVertexDyadic_referenceWindowPlane C c R hρ hρ₀ hρ₁ hs hℓ I hI hCover S m cap F hF hCap
      threshold hOne hC₁ hC₂ D hFloor V hV
  refine ⟨L, hL, fun a b hab => ?_⟩
  let avg := relativeEntry_countOrderedAverages (S.fock c.hbar).energy
    ((relativeEntry_countSquareEnergy c.hbar).spectral S) (C₁/s) (C₂/s^2)
    (V + V.adjoint) wickVertexPlateauWindow_integrable
  let proj := wickVertexDyadic_physicalSymmetry S
  have hM : M = proj avg := wickVertexDyadic_projectedShell_averageOrder S c.hbar (C₁/s) (C₂/s^2) _
  have hNum (X : Op H) :
      (countNumberSector S a).comp ((proj X).comp (countNumberSector S b)) =
        proj ((countNumberSector S a).comp (X.comp (countNumberSector S b))) :=
    wickVertexDyadic_physicalSymmetry_compression S ShellObservable.number ShellObservable.number
      (measurableSet_singleton (a : ℝ)) (measurableSet_singleton (b : ℝ))
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) X
  have hRadial (n : ℕ) (k l : Shell n) (h : ∀ i, ‖k i‖ = ‖l i‖) :
      (ShellObservable.charge c.hbar).value n k ∈ Prod.fst ⁻¹' Iic D ↔
        (ShellObservable.charge c.hbar).value n l ∈ Prod.fst ⁻¹' Iic D := by
    change (freeTotal c.hbar k).1 ∈ Iic D ↔ (freeTotal c.hbar l).1 ∈ Iic D
    simp only [freeTotal_time, h]
  have hEnergy : Q.comp ((proj L).comp Q) = proj (Q.comp (L.comp Q)) :=
    wickVertexDyadic_physicalSymmetry_compression S (ShellObservable.charge c.hbar)
      (ShellObservable.charge c.hbar) (measurable_fst measurableSet_Iic)
      (measurable_fst measurableSet_Iic) hRadial hRadial L
  have hEq := congrArg proj (hBlock a b hab)
  rw [hM, hNum, hEnergy, hNum]
  exact hEq

end QG.Scalar.Fields
