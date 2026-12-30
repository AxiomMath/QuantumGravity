import QG.Approximation.GramKernels.GaussianWeight

/-! Exchange the translated Gaussian integrals with the product Haar measure on the pair of phase variables. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {n : ℕ} {h : ℝ} {V : ActivePlane} {c : Constants} {H : Hilbert}

theorem integral_resultant {f : PhaseSpace n → PhaseSpace n → ℂ}
    (hf : Integrable (Function.uncurry f) (volume.prod volume)) (w : PhaseSpace n) :
    (∫ a, ∫ b, f a b) = ∫ r, ∫ a, f a (a-w+r) := by
  have hp : MeasurePreserving (fun z : PhaseSpace n × PhaseSpace n => (z.1,z.1-w+z.2))
      (volume.prod volume) (volume.prod volume) := by
    exact (MeasurePreserving.id volume).skew_product
      (g := fun a b => a-w+b) (by fun_prop)
      (Eventually.of_forall fun a => (measurePreserving_add_left volume (a-w)).map_eq)
  rw [← integral_integral_swap (f := fun a r => f a (a-w+r))
    (hp.integrable_comp_of_integrable hf)]
  exact integral_congr_ae (Eventually.of_forall fun a =>
    (integral_add_left_eq_self (f a) (a-w)).symm)

theorem inner_integral_first {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → H.E} (hf : Integrable f μ) (y : H.E) :
    ⟪∫ x, f x ∂μ,y⟫_ℂ = ∫ x, ⟪f x,y⟫_ℂ ∂μ := by
  rw [← inner_conj_symm,← integral_inner hf,← integral_conj]
  simp_rw [inner_conj_symm]

end QG.Approximation
