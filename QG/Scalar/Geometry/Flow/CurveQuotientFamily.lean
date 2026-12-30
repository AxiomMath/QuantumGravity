import QG.Scalar.Geometry.Flow.CurveQuotient

/-! Uniform square-root Cauchy control of Hamiltonian difference quotients for affine families. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry
open ScalarModel Boson Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

universe u
variable {c : Constants}

/-- Uniform order-three and order-eight trajectory bounds and a uniform
bound on the physical norm of the initial direction give one Cauchy constant
for all affine families on a common solved interval. -/
theorem HamiltonianBranch.family_quotient (H : HamiltonianBranch c) {ι : Type u} :
    ∃ r > 0, r ≤ H.radius ∧
      ∀ {T ρ L : ℝ} {S : Set ι} {x w : ι → Amp} {u : ℝ → ι → ℝ → Amp},
        0 ≤ T → 0 < ρ → 0 ≤ L →
        (∀ i ∈ S, SmoothEnergy (x i)) → (∀ i ∈ S, SmoothEnergy (w i)) →
        (∀ i ∈ S, normAmp (w i) ≤ L) →
        (∀ i ∈ S, ∀ h : ℝ, |h| ≤ ρ →
          solves r H.gradient.grad (x i + h • w i) (u h i) T) →
        (∀ i ∈ S, ∀ h : ℝ, |h| ≤ ρ → ∀ t, |t| ≤ T →
          ∀ m ∈ ({3, 8} : Finset ℕ), xNorm m (u h i t) ≤ L) →
        ∃ C > 0, ∀ i ∈ S, ∀ a b : ℝ, a ≠ 0 → |a| ≤ ρ → b ≠ 0 → |b| ≤ ρ →
          ∀ t, |t| ≤ T →
            normAmp (variationQuotient a (u a i t) (u 0 i t) -
              variationQuotient b (u b i t) (u 0 i t)) ≤
              C * (Real.sqrt |a| + Real.sqrt |b|) := by
  obtain ⟨r, hr, hrH, hcurve⟩ := HamiltonianBranch.curve_quotient.{u} H
  refine ⟨r, hr, hrH, ?_⟩
  intro T ρ L S x w u hT hρ hL hx hw hnorm hu hb
  let z (h : ℝ) (i : ι) := x i + h • w i
  have hz (i : ι) : z 0 i = x i := by simp only [z, zero_smul, add_zero]
  have hX (i : ι) (hi : i ∈ S) (h : ℝ) : SmoothEnergy (z h i) :=
    fun m => x_add (hx i hi m) (x_smul h (hw i hi m))
  have hdiff (i : ι) (hi : i ∈ S) (h : ℝ) : normAmp (z h i - z 0 i) ≤ L * |h| := by
    rw [hz, show z h i - x i = h • w i from add_sub_cancel_left (x i) (h • w i)]
    have hw₀ := (amplitude_norm_of_order (hw i hi 0)).1
    change normAmp ((h : ℂ) • w i) ≤ _
    rw [← ampLp_norm (amplitude_smul _ hw₀), ampLp_smul _ hw₀, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, ampLp_norm hw₀, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hnorm i hi) (abs_nonneg _)
  have hinit (i : ι) (h : ℝ) (hh : h ≠ 0) : variationQuotient h (z h i) (z 0 i) = w i := by
    rw [hz]
    change variationQuotient h (x i + h • w i) (x i) = w i
    rw [variationQuotient, add_sub_cancel_left, inv_smul_smul₀ hh]
  exact hcurve (x := z) hT hρ hL (fun i hi h _ => hX i hi h) (fun i hi h _ => hdiff i hi h)
    (fun i _ a b ha _ hb' _ => by
      rw [hinit i a ha, hinit i b hb', sub_self, normAmp_zero]
      exact mul_nonneg hL (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hu hb

end QG.Scalar.Geometry
