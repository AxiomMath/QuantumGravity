import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairMate
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairCurvatureRotation

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private Rotation from QG.Scalar.Fields.Occupation.Frames

variable {H : Hilbert}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
/-- The installed signed graph on the reached pair for the original colour
group. Both covariance properties follow from the literal singleton
upward shell on the original carrier. -/
theorem rareReturn_reachedPair_matchedColour {N : ℕ}
    (C : WickVertexCubeFamily N) (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (R : WickShellRamp) (hR : R.μ = cut.mu)
    {d : ℕ} (hd : 25 ≤ d) (hFirst : D.first = d) (J : ℕ → ℝ)
    (hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1 + Real.log (1 + (2 : ℝ)^(d+n)))
    (hJMatch : ∀ n, J n = D.stage ((2 : ℝ)^(d+n)))
    (hStage : ∀ n, D.firstStage ≤ D.stage ((2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N))
    (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ n a, |F n a| ≤ 1)
    (hCap : ∀ n a, cap n < a → F n a = 0) (hF₀ : ∀ n, F n 0 = 1)
    (hF₁ : ∀ n, F n 1 = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂)
    {i j : Fin 2} (hij : i ≤ j) (U : ℕ → ℕ → Op H)
    (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H) (Gt : Spectrum H)
    (hStone : Stone Gt V) {M : ℕ} (hEven : M % 2 = 0)
    {a : H.E} (ha : rareReturn_orderedOccupation S 1 a = a) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let B (k : ℕ) := (2*C₁+1)*((k : ℝ)+1)
    let L := wickVertexDyadic_colourBlockPrefix d j M
    let O (l : Fin 2) := rareReturn_ordered_physicalOpening S c cut D
      (wickVertexDyadic_colourBlockPrefix d l M)
    let v := rareReturn_orderedRaise S 1 (O i) a
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    (∀ k n x y, ⟪x, U k n y⟫_ℂ =
      wickVertexDyadic_windowForm C c R D.rho (r n) (ℓ n) (I n) S (cap n) (F n) (B k) x y) →
    (∀ m (t : ℝ) (u : H.E), Tendsto
      (fun k => exp (((t : ℂ) * Complex.I) •
        (∑ n ∈ wickVertexDyadic_colourBlockPrefix d j m,
          wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
            (U k n + (U k n).adjoint))) u) atTop (𝓝 (W m t u))) →
    (∀ u : H.E, TendstoUniformly (fun m t => W m (-t/c.hbar) u) (fun t => V t u) atTop) →
    Graph Gt.operator v (rareReturn_ordered_physicalSignedLow S ((-Complex.I) • O j)
      ((-Complex.I) • rareReturn_ordered_physicalTwoThree S c cut D L) v) := by
  intro r ℓ B L O v hI hCover hU hW hV
  let T (n : ℕ) := rareReturn_ordered_physicalTwoThree S c cut D {n}
  have hRotate (n : ℕ) (g : Rotation) (x : H.E) :
      T n (wickVertexDyadic_physicalRotation S g x) =
        wickVertexDyadic_physicalRotation S g (T n x) :=
    rareReturn_reachedPair_canonicalUp_rotate S c cut D n g x
  refine rareReturn_reachedPair_matchedColour_of_covariance C S c cut D R hR
    hd hFirst J hJ hJMatch hStage I cap F hF hCap hF₀ hF₁ hC₁ hC₂ hij U W V Gt
    hStone hEven ha hI hCover hU hW hV ?_ ?_
  · intro n _ g x _
    exact hRotate n g x
  · intro n _
    exact rareReturn_reachedPair_canonicalUp_mate S c cut D n
      (rareReturn_orderedRaise S 1
        ((fun l => rareReturn_ordered_physicalOpening S c cut D
          (wickVertexDyadic_colourBlockPrefix d l M)) i) a)

end QG.Scalar.Fields
