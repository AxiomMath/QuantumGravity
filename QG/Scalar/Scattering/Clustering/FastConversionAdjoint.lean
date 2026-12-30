import QG.Scalar.Scattering.Clustering.FastConversionOperatorUniform
import QG.Scalar.Scattering.LowerClock.LowerClockActiveAdjoint

/-! Strong convergence of the adjoint conversion lift. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private lowerClock_activeEntry_swap from QG.Scalar.Scattering.LowerClock.LowerClockActiveAdjoint

/-- The adjoint has the conjugated signed strong limit. The reversed
kernel represents the negative adjoint of the active lift and the
adjoint of the entry lift. -/
theorem fastConversion_adjoint_limit (p : Packets x) (ϑ : Cutoff) (n : ℕ)
    (w : ℝ) (hw : WidthValid (some w)) (K : KernelRS 2 2)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ u v i j, total u = total v → ‖K u v i j‖ ≤ B)
    (X Y : Op x.H)
    (hX : ∀ u v, ⟪v, X u⟫_ℂ = RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n u v)
    (hY : ∀ u v, ⟪v, Y u⟫_ℂ = RadialForms.lifted x (RadialForms.entry p K) n u v)
    (out : Bool) (u : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x X.adjoint t u) (times out)
      (𝓝 (conj (if out then -Complex.I / 2 else Complex.I / 2) • Y.adjoint u)) := by
  let L : KernelRS 2 2 := fun a b i j => conj (K b a j i)
  have hL (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => L z.1 z.2 i j) :=
    Complex.continuous_conj.measurable.comp ((hK j i).comp measurable_swap)
  have hl (a b : Shell 2) (i j : Spins 2) (hab : total a = total b) : ‖L a b i j‖ ≤ B := by
    simpa only [L, Complex.norm_conj] using hb b a j i hab.symm
  have hswap : ∀ᵐ z ∂p.measure 2 2, ∀ i j, L z.2 z.1 j i = conj (K z.1 z.2 i j) :=
    ae_of_all _ fun _ _ _ => rfl
  obtain ⟨C, hC, hop⟩ := fastConversion_operators p ϑ n
  obtain ⟨X', Y', hX', hY', ht, _⟩ := hop w hw L hL B hB hl
  have hEntry (a b : x.H.E) :
      RadialForms.lifted x (RadialForms.entry p L) n a b =
        conj (RadialForms.lifted x (RadialForms.entry p K) n b a) := by
    simp only [RadialForms.lifted, lowerClock_activeEntry_swap p le_rfl le_rfl K L hswap,
      map_mul, Complex.conj_ofReal, map_sum, integral_conj]
  have hXa : X' = -X.adjoint := by
    apply ContinuousLinearMap.ext
    intro a
    apply ext_inner_left ℂ
    intro b
    rw [hX', lowerClock_activeLift_swapped p le_rfl le_rfl ϑ (some w) K L hswap n b a, ← hX,
      neg_apply, inner_neg_right, adjoint_inner_right, inner_conj_symm]
  have hYa : Y' = Y.adjoint := by
    apply ContinuousLinearMap.ext
    intro a
    apply ext_inner_left ℂ
    intro b
    rw [hY', hEntry, ← hY, adjoint_inner_right, inner_conj_symm]
  let σ : ℂ := if out then -Complex.I / 2 else Complex.I / 2
  have hσ : conj σ = -σ := by
    cases out <;> simp [σ, map_ofNat, neg_div]
  rw [hXa, hYa] at ht
  change Tendsto _ _ (𝓝 (conj σ • Y.adjoint u))
  rw [hσ, neg_smul]
  simpa only [σ, delayFreeConjugate_apply, neg_apply, map_neg, neg_neg] using (ht out u).neg

end QG.Scalar.Scattering
