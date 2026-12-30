import QG.Approximation.Regulators.LayerAction
import QG.Geometry.Hamiltonian.SolvedPlanes

/-! Geometric interpolation of total solved jets on one envelope and every subrectangle, at arbitrary couplings and on arbitrary bounded shape boxes. -/

noncomputable section
open Finset Filter MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s a b G S J D : ℕ} {c : Constants} (P : WeightedAxes) (C : Chart c)
    (β : Series)

theorem box_jets (g s a b d : ℕ) :
    BoxPolynomial g s (jetSymbol (a := a) (b := b) P C β g s d) :=
  ⟨jetSymbol_family P C β g s d (fun _ => plane_bounds C _),
   fun _ => symbol_re _,fun e θ => jetSymbol_even P C β g s d θ (plane_bounds C _) e,
   fun q θ η h => jetSymbol_pure P C β g s d θ η q h (fun _ => plane_bounds C _)⟩

theorem box_layers (g s a b d : ℕ) :
    BoxPolynomial g s (layerSymbol (a := a) (b := b) P C β g s d) := by
  have he : layerSymbol (a := a) (b := b) P C β g s d =
      fun θ => homogeneousComponent d (jetSymbol P C β g s d θ) :=
    funext fun θ => (component_jet P C β d θ (plane_bounds C _)).symm
  rw [he]
  exact (box_jets P C β g s a b d).component d

variable {P C β} {U : Box a b → PhasePoly (G+S)} {ε : ℕ → ℝ} {δ μ : ℝ}

theorem interpolating_axes (c : Constants) :
    ∃ P, Interpolates P c := weighted_interpolation c (fun _ _ => 1)

theorem Interpolates.homogeneous (h : Interpolates P c)
    (C : Chart c) (hJ : 4 ≤ J) (hb : Through J β) (hD : J ≤ D)
    (hδ : 0 < δ) (m : ℕ) {V : ℕ → Box a b → PhasePoly (g+s)}
    (hv : ∀ d ∈ Ioc J D, BoxPolynomial g s (V d) ∧
      (∀ θ, (V d θ).IsHomogeneous d) ∧ 0 < ε d) :
    ∃ β' : Series, Through D β' ∧ AgreesThrough J β'.coeff β.coeff ∧
      (∑ d ∈ Ioc J D, blockPrice (β'.coeff d)) < δ ∧
      ∀ d ∈ Ioc J D, permitted m (β'.coeff d) ∧ LayerError P C β' g s d (V d) (ε d) :=
  h.block hJ hb hD hδ m (fun _ => plane_bounds C _) (fun β' => box_layers P C β' g s a b) hv

theorem Interpolates.padded (h : Interpolates P c)
    (C : Chart c) (hJ : 4 ≤ J) (hb : Through J β) (hD : J ≤ D)
    (hδ : 0 < δ) (m : ℕ) (hU : BoxPolynomial G S U) (hm : 0 < μ)
    (he : ∀ d ∈ Ioc J D, 0 < ε d) :
    ∃ β' : Series, Through D β' ∧ AgreesThrough J β'.coeff β.coeff ∧
      (∑ d ∈ Ioc J D, blockPrice (β'.coeff d)) < δ ∧
      (∀ d ∈ Ioc J D, permitted m (β'.coeff d)) ∧
      ∀ g s, g ≤ G → s ≤ S → ∀ hn : 0 < g+s,
        (∀ d ∈ Ioc J D, ε d ≤ dividedWidth c g s hn d) →
        ∀ θ, ∃ e, LayerFit P C β' g s hn J D μ (resize G S g s (U θ)) θ e := by
  obtain ⟨γ,hγ,ha,hp,hv⟩ := h.homogeneous C hJ hb hD hδ m (V := prescription U μ)
    (ε := fun d => μ * ε d) (fun d hd =>
      ⟨hU.prescription μ d,prescription_degree U μ d,mul_pos hm (he d hd)⟩)
  exact ⟨γ,hγ,ha,hp,fun d hd => (hv d hd).1,fun _ _ hg hs hn hε θ =>
    fit_layers hg hs hn hm hε (fun d hd => (hv d hd).2) θ (plane_bounds C _) (plane_bounds C _)⟩

end QG.Approximation
