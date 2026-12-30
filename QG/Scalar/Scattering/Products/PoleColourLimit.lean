import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPhysicalColourGroup

/-! The exact finite-window graph on the supplied physical colour flow. -/

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition QG.Scalar.Fields

/-- The literal window forms and their two group limits determine the
finite-window action of the generator on each common clip, including when the supplier
retains only the flow and the two limiting formulas. -/
theorem poleColour_windowGraph {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {H : Hilbert} (S : Sectors H) {d : ℕ} (hd : 25 ≤ d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (hF : ∀ n a, |F n a| ≤ 1) (hCap : ∀ n a, cap n < a → F n a = 0)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    (i : Fin 2) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    let P (j : ℕ) := (S.fock c.hbar).energy.P (Iic (D j))
    let Q := wickVertexDyadic_colourTailVacuum S d J i.val
    let avg (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    ∀ U : ℕ → ℕ → Op H,
      (∀ j n u v, ⟪u, U j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) →
      let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, avg n (U j n + (U j n).adjoint)
      ∀ (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H),
        (∀ M (t : ℝ) (u : H.E), Tendsto
          (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) →
        (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) →
        ∃ G : Spectrum H, (∀ t (u : H.E), V t u = G.bounded (wave (-t/c.hbar)) u) ∧
        ∀ M j (u : H.E), Q M u = u → P j u = u → Graph G.operator u (A M (j+1) u) := by
  intro r ℓ D P Q avg hI hCover U hU A W V hW hV
  obtain ⟨U', hU', W', V', G', hW', _, _, hG', _, hV', _, hGraph⟩ :=
    wickVertexDyadic_physicalColourGroup C c R hρ hρ₀ hρ₁ S hd J hJ I cap F hF hCap hC₁ hC₂ i
      hI hCover
  have hEqU : U' = U := by
    funext j n
    apply ContinuousLinearMap.ext
    intro v
    exact ext_inner_left ℂ fun u => (hU' j n u v).trans (hU j n u v).symm
  subst U'
  have hEqW (M : ℕ) (t : ℝ) (u : H.E) : W M t u = W' M t u :=
    tendsto_nhds_unique (hW M t u) (hW' M t u)
  have hEqV (t : ℝ) (u : H.E) : V t u = V' t u :=
    tendsto_nhds_unique ((hV u).tendsto_at t)
      (((hV' u).tendsto_at t).congr fun M => (hEqW M (-t/c.hbar) u).symm)
  refine ⟨G', fun t u => (hEqV t u).trans (hG' t u), hGraph⟩

end QG.Scalar.Scattering
