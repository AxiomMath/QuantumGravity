import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedReference
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedWindow
import QG.Scalar.Fields.Operators.PlateauFit

/-! The bounded physical colour prefixes and their Stone spectra on sharp windows. -/

noncomputable section

open Set MeasureTheory NormedSpace
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countSpectralPhase countSpectralPhase_continuous from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

/-- The construction colours by the parity of the square block of the actual dyadic
exponent. -/
def wickVertexDyadic_colourPrefix (d : ℕ) (i : Fin 2) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun n => Nat.sqrt (d + n) % 2 = i.val)

/-- Both chronological colour prefixes on each physical window are
self-adjoint sums of the literal projected shells. The generators
compress exactly across nested windows. The Stone spectra here use
the full bounded graph on the original carrier with the window
projection built into the generator. -/
theorem wickVertexDyadic_projectedColourWindows {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {H : Hilbert} (S : Sectors H) (d : ℕ) (ℓ : ℕ → ℝ) (hℓ : ∀ n, 1 ≤ ℓ n)
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (hF : ∀ n a, |F n a| ≤ 1) (hCap : ∀ n a, cap n < a → F n a = 0)
    {C₁ C₂ : ℝ} (hC₁ : 2*c.hbar ≤ C₁) (hC₂ : 2*c.hbar^2 ≤ C₂) :
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let Q (D : ℝ) := (S.fock c.hbar).energy.P (Iic D)
    let avg (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    ∃ U : ℝ → ℕ → Op H,
      (∀ D n, 0 ≤ D → ∀ u v, ⟪u, U D n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) D u v) ∧
      let A (D : ℝ) (i : Fin 2) (k : ℕ) := ∑ n ∈ wickVertexDyadic_colourPrefix d i k,
        avg n (U D n + (U D n).adjoint)
      (∀ x D i k, 0 ≤ x → x ≤ D → (Q x).comp ((A D i k).comp (Q x)) = A x i k) ∧
      ∀ D i k, IsSelfAdjoint (A D i k) ∧ ∃ (G : Spectrum H) (W : ℝ → Unitary H H),
        G.operator = everywhere (A D i k) ∧
        (∀ v : H.E, Continuous fun t => W t v) ∧
        (∀ s t : ℝ, ∀ v : H.E, W s (W t v) = W (s+t) v) ∧
        ∀ t : ℝ, ∀ v : H.E,
          W t v = G.bounded (wave (-t / c.hbar)) v ∧
          W t v = exp ((((-t / c.hbar : ℝ) : ℂ) * Complex.I) • A D i k) v := by
  intro r Q avg hI hCover
  obtain ⟨_, _, hWindow⟩ := wickVertexDyadic_projectedWindowOperator C c R hρ hρ₀ hρ₁
  have hChoose (D : ℝ) (n : ℕ) : ∃ U : Op H, 0 ≤ D → ∀ u v,
      ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n)
        (I n) S (cap n) (F n) D u v := by
    by_cases hD : 0 ≤ D
    · have hr : 0 < r n := pow_pos (by norm_num) _
      obtain ⟨U, _, hU, _⟩ := hWindow hr (hℓ n) (I n) (hI n) (hCover n)
        S hD (cap n) (F n) (hF n) (hCap n)
        (div_le_div_of_nonneg_right hC₁ hr.le) (div_le_div_of_nonneg_right hC₂ (sq_nonneg _))
      exact ⟨U, fun _ => hU⟩
    · exact ⟨0, fun h => (hD h).elim⟩
  choose U hU using hChoose
  refine ⟨U, hU, ?_⟩
  intro A
  refine ⟨?_, ?_⟩
  · intro x D i k hx hxD
    let compress := (ContinuousLinearMap.compL ℂ H.E H.E H.E (Q x)).comp
      ((ContinuousLinearMap.compL ℂ H.E H.E H.E).flip (Q x))
    change compress (∑ n ∈ wickVertexDyadic_colourPrefix d i k, avg n (U D n + (U D n).adjoint)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    exact wickVertexDyadic_projectedWindowCompatibility C c R ρ (r n) (ℓ n)
      (I n) S (cap n) (F n) (C₁/r n) (C₂/(r n)^2) hxD (U x n) (U D n)
      (hU x n hx) (hU D n (hx.trans hxD))
  · intro D i k
    have hTerm (n : ℕ) : IsSelfAdjoint (avg n (U D n + (U D n).adjoint)) := by
      apply wickVertexDyadic_projectedShell_selfAdjoint
      change star (U D n + star (U D n)) = U D n + star (U D n)
      rw [star_add, star_star, add_comm]
    have hA : IsSelfAdjoint (A D i k) := by
      change star (∑ n ∈ wickVertexDyadic_colourPrefix d i k, avg n (U D n + (U D n).adjoint)) =
        ∑ n ∈ wickVertexDyadic_colourPrefix d i k, avg n (U D n + (U D n).adjoint)
      rw [star_sum]
      exact Finset.sum_congr rfl fun n _ => (hTerm n).star_eq
    obtain ⟨G, hG, hStone⟩ := boundedSelfAdjointSpectrum _ hA
    let W (t : ℝ) := countSpectralPhase G (-t / c.hbar)
    refine ⟨hA, G, W, hG, ?_, ?_, fun t v => ⟨rfl, hStone (-t / c.hbar) v⟩⟩
    · intro v
      exact (countSpectralPhase_continuous G v).comp (by fun_prop)
    · intro s t v
      change G.bounded (wave (-s / c.hbar)) (G.bounded (wave (-t / c.hbar)) v) =
        G.bounded (wave (-(s+t) / c.hbar)) v
      rw [boundedMul G (waveBB (-s / c.hbar)) (waveBB (-t / c.hbar)), ← waveAdd, neg_add, add_div]

end QG.Scalar.Fields
