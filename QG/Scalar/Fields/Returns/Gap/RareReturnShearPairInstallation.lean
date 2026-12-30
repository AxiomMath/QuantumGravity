import QG.Scalar.Fields.Returns.Gap.RareReturnShearPairColour
import QG.Scalar.Fields.Returns.Gap.RareReturnShearPairPrice

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
/-- The original installed colour acts on the first canonical shear pair.
Its momentum bounds choose the spectral truncation and discharge both
input windows without a new domain or covariance premise. -/
theorem rareReturn_shearPair_matchedColour {N : ℕ}
    (C : WickVertexCubeFamily N) (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (R' : WickShellRamp) (hR : R'.μ = cut.mu)
    {d : ℕ} (hd : 25 ≤ d) (hFirst : D.first = d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1 + Real.log (1 + (2 : ℝ)^(d+n)))
    (hJMatch : ∀ n, J n = D.stage ((2 : ℝ)^(d+n)))
    (hStage : ∀ n, D.firstStage ≤ D.stage ((2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N))
    (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ n a, |F n a| ≤ 1)
    (hCap : ∀ n a, cap n < a → F n a = 0) (hF₀ : ∀ n, F n 0 = 1)
    (hF₁ : ∀ n, F n 1 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    (j : Fin 2) (U : ℕ → ℕ → Op H)
    (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (Gt : Spectrum H)
    (hStone : Stone Gt V) (M : ℕ) {v : H.E} {L₀ r₀ R₀ : ℝ}
    (hL₀ : 0 < L₀) (hr₀ : 0 < r₀) (hR₀ : 0 ≤ R₀) (f : Amp)
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r₀/L₀ ≤ ‖k‖ ∧ ‖k‖ ≤ R₀/L₀)
    (hv : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter cut 1) 0 f)
    (hv₀ : ∀ m, m ≠ 2 → S.wave m v =ᵐ[volume] 0)
    (hTail : 6/(2 : ℝ)^M < r₀/(2*L₀*rareReturn_annularLog r₀ L₀)) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let B (k : ℕ) := (2*C₁+1)*((k : ℝ)+1)
    let L := wickVertexDyadic_colourBlockPrefix d j M
    let O (l : Fin 2) := rareReturn_ordered_physicalOpening S c cut D
      (wickVertexDyadic_colourBlockPrefix d l M)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    (∀ k n x y, ⟪x, U k n y⟫_ℂ =
      wickVertexDyadic_windowForm C c R' D.rho (r n) (ℓ n) (I n) S (cap n) (F n) (B k) x y) →
    (∀ m (t : ℝ) (u : H.E), Tendsto
      (fun k => exp (((t : ℂ) * Complex.I) •
        (∑ n ∈ wickVertexDyadic_colourBlockPrefix d j m,
          wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
            (U k n + (U k n).adjoint))) u) atTop (𝓝 (W m t u))) →
    (∀ u : H.E, TendstoUniformly (fun m t => W m (-t/c.hbar) u) (fun t => V t u) atTop) →
    Graph Gt.operator v (rareReturn_ordered_physicalSignedLow S ((-Complex.I) • O j)
      ((-Complex.I) • rareReturn_ordered_physicalTwoThree S c cut D L) v) := by
  intro r ℓ B A O hI hCover hU hW hV
  let R := 2*(1+R₀)*rareReturn_annularLog r₀ L₀/L₀
  let B₀ := 2*c.hbar*R
  have hLog : 0 ≤ rareReturn_annularLog r₀ L₀ := zero_le_one.trans (le_max_left _ _)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀, R]; positivity [c.quantum]
  obtain ⟨hOcc, hOdd⟩ := rareReturn_shearPair_occupation_sign S c cut f hv hv₀
  have hSupp := rareReturn_shearPair_support S c cut hL₀ hr₀ hR₀ hf hv
  obtain ⟨hVac, hClip⟩ := rareReturn_shearPair_windows S c d J j.val M hSupp hv₀ hTail
  obtain ⟨k, hk⟩ := exists_nat_gt (B₀+2*c.hbar)
  have hK : B₀+2*c.hbar ≤ B k := by
    have hCoeff : 1 ≤ 2*C₁+1 := by linarith [c.quantum]
    calc
      _ ≤ (k : ℝ)+1 := by linarith
      _ = 1*((k : ℝ)+1) := (one_mul _).symm
      _ ≤ B k := mul_le_mul_of_nonneg_right hCoeff (by positivity)
  exact rareReturn_shearPair_matchedColour_of_windows C S c cut D R' hR
    hd hFirst J hJ hJMatch hStage I cap F hF hCap hF₀ hF₁ hC₁ hC₂
    j U W V Gt hStone M k hOdd hOcc hVac hB₀ hK hClip hI hCover hU hW hV

end QG.Scalar.Fields
