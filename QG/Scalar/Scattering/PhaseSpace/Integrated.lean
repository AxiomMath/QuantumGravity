import QG.Scalar.Scattering.PhaseSpace.MeasureSymmetry
import QG.Scalar.Scattering.Collision.Occupation.Symmetrized

open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

/-- Continuous, compactly supported complex tests on the regular shells
are integrable for a conserving measure. -/
theorem conservation_complex {r s : ℕ} {μ : Measure (Shell r × Shell s)}
    (hμ : Conservation μ) (f : Shell r × Shell s → ℂ) (hc : Continuous f)
    (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    Integrable f μ := by
  have component (a : ℂ → ℝ) (ha : Continuous a) (ha₀ : a 0 = 0) :
      Integrable (a ∘ f) μ :=
    (hμ.2 (a ∘ f) (ha.comp hc) (hs.comp_left ha₀)
      (fun z hz => ht z (tsupport_comp_subset ha₀ f hz))).1
  exact Integrable.re_im_iff.mp
    ⟨component Complex.re Complex.continuous_re Complex.zero_re,
      component Complex.im Complex.continuous_im Complex.zero_im⟩

private theorem conservation_complex_changeVariables {r s a b : ℕ}
    {μ : Measure (Shell r × Shell s)} {ν : Measure (Shell a × Shell b)}
    (hμ : Conservation μ) (hν : Conservation ν)
    (e : (Shell a × Shell b) ≃ₜ (Shell r × Shell s))
    (hm : ∀ z, (massShell (e z).1 ∧ massShell (e z).2) → massShell z.1 ∧ massShell z.2)
    (f : Shell r × Shell s → ℂ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2)
    (hreal : ∀ g : Shell r × Shell s → ℝ, Continuous g → HasCompactSupport g →
      (∀ z ∈ tsupport g, massShell z.1 ∧ massShell z.2) →
      (∫ z, g (e z) ∂ν) = ∫ z, g z ∂μ) :
    Integrable (f ∘ e) ν ∧ (∫ z, f (e z) ∂ν) = ∫ z, f z ∂μ := by
  have hf := conservation_complex hμ f hc hs ht
  have hfe := conservation_complex hν (f ∘ e) (hc.comp e.continuous) (hs.comp_homeomorph e)
    (fun z hz => hm z (ht (e z) (tsupport_comp_subset_preimage f e.continuous hz)))
  have component (c : ℂ → ℝ) (hc' : Continuous c) (hc₀ : c 0 = 0) :
      (∫ z, c (f (e z)) ∂ν) = ∫ z, c (f z) ∂μ :=
    hreal (c ∘ f) (hc'.comp hc) (hs.comp_left hc₀)
      (fun z hz => ht z (tsupport_comp_subset hc₀ f hz))
  refine ⟨hfe, Complex.ext ?_ ?_⟩
  · exact (integral_re hfe).symm.trans
      ((component Complex.re Complex.continuous_re Complex.zero_re).trans (integral_re hf))
  · exact (integral_im hfe).symm.trans
      ((component Complex.im Complex.continuous_im Complex.zero_im).trans (integral_im hf))

/-- Exchanging the shells preserves the complex integral for the
corresponding conserving measures. -/
theorem conservation_complex_swap {r s : ℕ} {μ : Measure (Shell r × Shell s)}
    {ν : Measure (Shell s × Shell r)} (hμ : Conservation μ) (hν : Conservation ν)
    (f : Shell r × Shell s → ℂ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    (∫ z, f z.swap ∂ν) = ∫ z, f z ∂μ :=
  (conservation_complex_changeVariables hμ hν (Homeomorph.prodComm (Shell s) (Shell r))
    (fun _ h => ⟨h.2, h.1⟩) f hc hs ht (conservation_swap hμ hν)).2

theorem symmetrize_integrable {r s : ℕ} {μ : Measure (Shell r × Shell s)} {M : KernelRS r s}
    (hμ : Conservation μ) (hM : PermutationKernel M) (u : Sector r) (v : Sector s)
    (hi : Integrable (contraction M u v) μ) :
    Integrable (contraction M (symmetrize u) (symmetrize v)) μ ∧
    (∫ z, contraction M (symmetrize u) (symmetrize v) z ∂μ) =
      ∫ z, contraction M u v z ∂μ := by
  let f := contraction M u v
  let e (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) :=
    (shellPermHomeomorph σ).prodCongr (shellPermHomeomorph τ)
  have heq (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) (z : Shell r × Shell s) :
      e σ τ z = (z.1 ∘ σ, z.2 ∘ τ) := by
    change (shellPermHomeomorph σ z.1, shellPermHomeomorph τ z.2) = _
    rw [shellPermHomeomorph_apply, shellPermHomeomorph_apply]
  have hperm (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) :
      Integrable (f ∘ e σ τ) μ ∧ (∫ z, f (e σ τ z) ∂μ) = ∫ z, f z ∂μ := by
    have hm : MeasurePreserving (e σ τ) μ μ := by
      rw [funext (heq σ τ)]
      exact conservation_permute_preserving hμ σ τ
    exact ⟨hm.integrable_comp_of_integrable hi, hm.integral_comp (e σ τ).measurableEmbedding f⟩
  constructor
  · have hs : Integrable (fun z => ∑ σ, ∑ τ, f (e σ τ z)) μ :=
      integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => (hperm σ τ).1
    apply (hs.div_const ((r.factorial : ℂ) * s.factorial)).congr
    exact Eventually.of_forall fun z => by
      simpa only [f, heq] using (contraction_symmetrize hM u v z).symm
  calc
    _ = ∫ z, (∑ σ, ∑ τ, f (e σ τ z)) / ((r.factorial : ℂ) * s.factorial) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simpa only [f, heq] using contraction_symmetrize hM u v z
    _ = (∑ σ, ∑ τ, ∫ z, f (e σ τ z) ∂μ) / ((r.factorial : ℂ) * s.factorial) := by
      rw [integral_div]
      congr 1
      calc
        _ = ∑ σ : Equiv.Perm (Fin r), ∫ z, ∑ τ, f (e σ τ z) ∂μ :=
          integral_finsetSum _ (fun σ _ => integrable_finsetSum _ fun τ _ => (hperm σ τ).1)
        _ = _ :=
          Finset.sum_congr rfl fun σ _ => integral_finsetSum _ fun τ _ => (hperm σ τ).1
    _ = _ := by
      simp_rw [fun σ τ => (hperm σ τ).2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc]
      exact mul_div_cancel_left₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)))

/-- For a permutation-invariant kernel, symmetrizing the packets preserves
the integrated contraction. -/
theorem integral_symmetrize {r s : ℕ} {μ : Measure (Shell r × Shell s)} {M : KernelRS r s}
    (hμ : Conservation μ) (hM : PermutationKernel M) (u : Sector r) (v : Sector s)
    (hc : Continuous (contraction M u v)) (hs : HasCompactSupport (contraction M u v))
    (ht : ∀ z ∈ tsupport (contraction M u v), massShell z.1 ∧ massShell z.2) :
    (∫ z, contraction M (symmetrize u) (symmetrize v) z ∂μ) =
      ∫ z, contraction M u v z ∂μ := by
  exact (symmetrize_integrable hμ hM u v (conservation_complex hμ _ hc hs ht)).2

end QG.Scalar.Scattering
