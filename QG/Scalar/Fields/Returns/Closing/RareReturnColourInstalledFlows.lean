import QG.Scalar.Fields.Returns.Closing.RareReturnColourScaledFlow
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyColour

/-! The scaled shifted graph flows of the installed physical groups. -/

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

/-- The approximating windows and both strong limits determine the same
unitary group used in the homogeneous graph estimate. Its shifted graph
cost is uniform in the positive dilation. -/
theorem rareReturn_physicalColour_scaledFlows {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {H : Hilbert} (S : Sectors H) {d : ℕ} (_hd : 25 ≤ d) (J : ℕ → ℝ)
      (_hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
      (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
      (F : ℕ → ℕ → ℝ) (_hF : ∀ n a, |F n a| ≤ 1) (_hCap : ∀ n a, cap n < a → F n a = 0)
      (i : Fin 2) {B : ℝ}, 0 ≤ B →
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    (∀ n, ℓ n^(123+q) * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B) →
    ∀ (U : ℕ → ℕ → Op H) (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H),
      (∀ j n u v, ⟪u, U j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) →
      let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M,
        wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2) (U j n + (U j n).adjoint)
      (∀ M (t : ℝ) (u : H.E), Tendsto
        (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) →
      (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) →
      ∀ {L p : ℝ}, 0 < L → 0 ≤ p → p ≤ (q : ℝ) →
        RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy V p (2^p * (1+Real.exp (K*B))) := by
  obtain ⟨K, hK, hFlow⟩ := wickVertexDyadic_physicalColour_energyGraph C c R hρ hρ₀ hρ₁ hC₁ hC₂ q
  refine ⟨K, hK, ?_⟩
  intro H S d hd J hJ I cap F hF hCap i B hB r ℓ D hI hCover hPrice U W V hU A hW hV L p hL hp hpq
  obtain ⟨U', hU', W', V', _, hW', hV', _, hBound⟩ :=
    hFlow S hd J hJ I cap F hF hCap i hB hI hCover hPrice
  have hUU : U' = U := by
    funext j n
    ext v
    apply ext_inner_left ℂ
    intro u
    exact (hU' j n u v).trans (hU j n u v).symm
  subst U'
  have hWW (M : ℕ) (t : ℝ) (u : H.E) : W M t u = W' M t u :=
    tendsto_nhds_unique (hW M t u) (hW' M t u)
  have hVV (t : ℝ) (u : H.E) : V t u = V' t u := by
    refine tendsto_nhds_unique ((hV u).tendsto_at t) (((hV' u).tendsto_at t).congr ?_)
    exact fun M => (hWW M (-t/c.hbar) u).symm
  apply rareReturn_colour_scaledPowerFlow S c V hL hp (Real.exp_nonneg _)
  intro t ht u w hu
  obtain ⟨z, hz, hn⟩ := hBound hp hpq t hu
  refine ⟨z, by simpa only [hVV] using hz, hn.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (abs_le.mpr ht) (mul_nonneg hK hB)))
    (norm_nonneg _)

end QG.Scalar.Fields
