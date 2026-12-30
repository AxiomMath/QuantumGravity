import QG.Approximation.Regulators.HighPart
import QG.Approximation.Regulators.BoxMajorants

/-! One ordered approximation error controls every restriction on the enlarged box. Divide only after deleting the missing letters. -/

noncomputable section
open Finset Filter MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {n g s G S a b J D d : ℕ} {c : Constants} {C : Chart c} {β : Series} {P : WeightedAxes}
    {U : Box a b → PhasePoly (G+S)} {μ ε : ℝ}

def dividedWidth (c : Constants) (g s : ℕ) (hn : 0 < g+s) (d : ℕ) :=
  tolerance c.quantum (coordinates (g+s)) hn ((d+1)/2)

theorem dividedWidth_pos (c : Constants) (g s : ℕ) (hn : 0 < g+s) (d : ℕ) :
    0 < dividedWidth c g s hn d :=
  tolerance_pos ..

def AtWidth (c : Constants) (g s : ℕ) (hn : 0 < g+s) (d : ℕ) (e : SymbolPoly (g+s)) :=
  Divided c.quantum (coordinates (g+s)) hn d e

theorem divide_error (hn : 0 < g+s) {v : SymbolPoly (g+s)}
    (hv : HomogeneousList d v) (hm : 0 < μ) (he : ε ≤ dividedWidth c g s hn d)
    (hb : coeffNorm v < μ * ε) : AtWidth c g s hn d (scaleList μ⁻¹ v) := by
  refine ⟨hv.scale _,?_⟩
  rw [coeff_scale,abs_of_pos (inv_pos.mpr hm),inv_mul_le_iff₀ hm]
  exact hb.le.trans (mul_le_mul_of_nonneg_left he hm.le)

theorem padded_error (μ : ℝ) (hm : 0 < μ) (d : ℕ) (v : SymbolPoly n) :
    (μ:ℂ) • symbol (radialLayer n d) + symbol v =
      symbol (withPadding μ d (scaleList μ⁻¹ v)) := by
  rw [withPadding,symbol_scale,symbol_append,smul_add,symbol_scale,Complex.ofReal_inv,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hm.ne')]

theorem LayerError.restrict (h : LayerError P C β G S d (prescription U μ d) (μ * ε))
    (hg : g ≤ G) (hs : s ≤ S) (hn : 0 < g+s) (hm : 0 < μ)
    (he : ε ≤ dividedWidth c g s hn d) (θ : Box a b)
    (H : PlaneBounds C (liftLinear (P.frameAt G S θ)))
    (h' : PlaneBounds C (liftLinear (P.frameAt g s θ))) :
    ∃ e, AtWidth c g s hn d e ∧ layerSymbol P C β g s d θ =
      homogeneousComponent d (resize G S g s (U θ)) + symbol (withPadding μ d e) := by
  obtain ⟨v,hv,hb,hv'⟩ := h θ
  obtain ⟨w,hw,hw',hew⟩ := resize_list (g := G) (s := S) (G := g) (S := s) hv
  refine ⟨_,divide_error hn hw hm he (hw'.trans_lt hb),?_⟩
  rw [← resize_layer P C β hg hs θ d H h',hv',map_add,hew,prescription,map_add,
    map_smul,resize_radial hg hs,resize_component,add_assoc,padded_error μ hm]

structure LayerFit (P : WeightedAxes) (C : Chart c) (β : Series)
    (g s : ℕ) (hn : 0 < g+s) (J D : ℕ) (μ : ℝ)
    (A : PhasePoly (g+s)) (θ : Box a b) (e : ℕ → SymbolPoly (g+s)) : Prop where
  small : ∀ d ∈ Ioc J D, AtWidth c g s hn d (e d)
  layers : ∀ d ∈ Ioc J D, layerSymbol P C β g s d θ =
    homogeneousComponent d A + symbol (withPadding μ d (e d))

theorem fit_layers (hg : g ≤ G) (hs : s ≤ S) (hn : 0 < g+s) (hm : 0 < μ)
    {r : ℕ → ℝ} (he : ∀ d ∈ Ioc J D, r d ≤ dividedWidth c g s hn d)
    (h : ∀ d ∈ Ioc J D, LayerError P C β G S d (prescription U μ d) (μ * r d))
    (θ : Box a b) (H : PlaneBounds C (liftLinear (P.frameAt G S θ)))
    (h' : PlaneBounds C (liftLinear (P.frameAt g s θ))) :
    ∃ e, LayerFit P C β g s hn J D μ (resize G S g s (U θ)) θ e := by
  choose! e h₁ h₂ using (fun d hd => (h d hd).restrict hg hs hn hm (he d hd) θ H h')
  exact ⟨e,h₁,h₂⟩

end QG.Approximation
