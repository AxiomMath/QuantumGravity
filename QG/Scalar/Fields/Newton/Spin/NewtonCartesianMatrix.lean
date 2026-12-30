import QG.Scalar.Fields.Newton.Spin.NewtonCartesianPair
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! The Cartesian pairing on finite coherent combinations. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace TensorProduct

namespace QG.Scalar.Fields

open ScalarModel Scattering

set_option autoImplicit false

private theorem cartesian_inner_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → E) (v : κ → E) (b : ι → ℂ) (d : κ → ℂ) :
    ⟪∑ i, b i • u i, ∑ l, d l • v l⟫_ℂ =
      ∑ l, ∑ i, d l * (conj (b i) * ⟪u i, v l⟫_ℂ) := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]

/-- A finite coherent pairing of the windowed Cartesian series is the
tensor pairing of its active spin row with the windowed spectator columns. -/
theorem newton_cartesian_matrix {c : Constants} (x : Realized c) {V : Set Space3}
    (hV : MeasurableSet V) {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    (j : ℕ) (a : ℝ) {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (c' : ι → ℂ)
    (p : κ → Amp) (hp : ∀ i, Amplitude (p i)) (d : κ → ℂ) :
    ⟪∑ i, c' i • x.F.expVec (g i), trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB
      (trialAnnularEnergyWindow j a) 0 (∑ i, d i • x.F.expVec (p i))⟫_ℂ =
    ⟪∑ i, c' i • ((((r : ℂ) ^ (m+2))⁻¹ •
      newtonSpinProduct (m+2) (newton_indicator_amp hV (hg i))) ⊗ₜ[ℂ]
      newtonCountWindow x.F hV j a r (m+2) (x.F.expVec (g i))),
      (newtonSpinRow c hR hmK hC hK).rTensor x.H.E
        (∑ i, d i • ((((r : ℂ) ^ (n+2))⁻¹ •
          newtonSpinProduct (n+2) (newton_indicator_amp hV (hp i))) ⊗ₜ[ℂ]
          newtonCountWindow x.F hV j a r (n+2) (x.F.expVec (p i))))⟫_ℂ := by
  let T := trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB
    (trialAnnularEnergyWindow j a) 0
  let W := newtonCountWindow x.F hV j a r
  let P := newtonSpinRow c hR hmK hC hK
  let Φ (k : ℕ) {f : Amp} (hf : Amplitude f) :=
    ((r : ℂ) ^ k)⁻¹ • newtonSpinProduct k (newton_indicator_amp hV hf)
  let u (i : ι) := x.F.expVec (g i)
  let v (l : κ) := x.F.expVec (p l)
  let U (i : ι) := Φ (m+2) (hg i) ⊗ₜ[ℂ] W (m+2) (u i)
  let V' (l : κ) := Φ (n+2) (hp l) ⊗ₜ[ℂ] W (n+2) (v l)
  have hEntry (i : ι) (l : κ) : ⟪u i, T (v l)⟫_ℂ = ⟪U i, P.rTensor x.H.E (V' l)⟫_ℂ := by
    rw [show ⟪u i, T (v l)⟫_ℂ = _ from
      newton_cartesian_pair x hV hR hmK hC hK j a hr hB hSupport (hg i) (hp l)]
    dsimp only [U, V', Φ, P, W, u, v]
    rw [ContinuousLinearMap.rTensor_tmul, TensorProduct.inner_tmul, map_smul,
      inner_smul_left, inner_smul_right, map_inv₀, map_pow, Complex.conj_ofReal]
    simp only [mul_assoc]
  change ⟪∑ i, c' i • u i, T (∑ l, d l • v l)⟫_ℂ =
    ⟪∑ i, c' i • U i, P.rTensor x.H.E (∑ l, d l • V' l)⟫_ℂ
  simp only [map_sum, map_smul]
  rw [cartesian_inner_sum u (fun l => T (v l)) c' d,
    cartesian_inner_sum U (fun l => P.rTensor x.H.E (V' l)) c' d]
  simp only [hEntry]

end QG.Scalar.Fields
