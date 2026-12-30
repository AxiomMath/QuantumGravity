import QG.Approximation.Symbols.Approximate
import QG.Approximation.Symbols.Install

/-! Arity-by-arity realization of homogeneous targets on the whole shape box. Corrections depend on the actual previous list and every earlier solved contribution. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s a b d J D : ℕ} {c : Constants} {C : Chart c} {P : WeightedAxes} {β : Series}
    {V : ℕ → Box a b → PhasePoly (g+s)} {ε : ℕ → ℝ} {δ : ℝ}

def LayerError (P : WeightedAxes) (C : Chart c) (β : Series) (g s d : ℕ)
    (V : Box a b → PhasePoly (g+s)) (ε : ℝ) :=
  ∀ θ, ∃ e : SymbolPoly (g+s), HomogeneousList d e ∧ coeffNorm e < ε ∧
    layerSymbol P C β g s d θ = V θ + symbol e

theorem LayerError.transfer {U : Box a b → PhasePoly (g+s)} {β' : Series}
    (he : LayerError P C β g s d U δ) (h : AgreesThrough d β'.coeff β.coeff) :
    LayerError P C β' g s d U δ := by
  unfold LayerError
  simp_rw [layer_agree P C β h]
  exact he

def Interpolates (P : WeightedAxes) (c : Constants) :=
  LeadingTests P.direction c (fun _ _ => 1) P.modes

theorem Interpolates.one (ht : Interpolates P c) (hd : 4 ≤ d) (hb : Through d β)
    (H : ∀ θ : Box a b, PlaneBounds C (liftLinear (P.frameAt g s θ)))
    (hu : BoxPolynomial g s (layerSymbol (a := a) (b := b) P C β g s (d+1)))
    {U : Box a b → PhasePoly (g+s)} (hv : BoxPolynomial g s U)
    (hh : ∀ θ, (U θ).IsHomogeneous (d+1)) (m : ℕ)
    {r : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ β' : Series, Through (d+1) β' ∧ AgreesThrough d β'.coeff β.coeff ∧
      permitted m (β'.coeff (d+1)) ∧ blockPrice (β'.coeff (d+1)) < δ ∧
        LayerError P C β' g s (d+1) U r := by
  obtain ⟨l,hl,hp,he⟩ := LeadingTests.correct ht (show 5 ≤ d+1 by omega) hu hv
    (layer_homogeneous P C β _) hh m (lt_min hδ (remaining_pos β)) hr
  obtain ⟨β',hb',ha,h'⟩ := install hd hb l (hp.trans_le (min_le_right _ _))
  refine ⟨β',hb',ha,h' ▸ hl,?_,fun θ => ?_⟩
  · rw [h']
    exact hp.trans_le (min_le_left _ _)
  rw [layer_update P C β (by omega) ha (hb _ (by omega)) θ (H θ),h']
  exact he θ

theorem Interpolates.block (ht : Interpolates P c) (hJ : 4 ≤ J)
    (hb : Through J β) (hD : J ≤ D) (hδ : 0 < δ) (m : ℕ)
    (H : ∀ θ : Box a b, PlaneBounds C (liftLinear (P.frameAt g s θ)))
    (hu : ∀ β' d, BoxPolynomial g s (layerSymbol (a := a) (b := b) P C β' g s d))
    (hv : ∀ d ∈ Finset.Ioc J D, BoxPolynomial g s (V d) ∧
      (∀ θ, (V d θ).IsHomogeneous d) ∧ 0 < ε d) :
    ∃ β' : Series, Through D β' ∧ AgreesThrough J β'.coeff β.coeff ∧
      (∑ d ∈ Finset.Ioc J D, blockPrice (β'.coeff d)) < δ ∧
      ∀ d ∈ Finset.Ioc J D, permitted m (β'.coeff d) ∧ LayerError P C β' g s d (V d) (ε d) := by
  induction D, hD using Nat.le_induction generalizing δ with
  | base => exact ⟨β,hb,fun _ _ => rfl,by simpa,by simp⟩
  | succ d hd ih =>
    have hx : Finset.Ioc J (d+1) = insert (d+1) (Finset.Ioc J d) := by
      ext i
      simp only [Finset.mem_Ioc,Finset.mem_insert]
      omega
    rw [hx] at hv ⊢
    obtain ⟨γ,hγ,ha,hp,he⟩ := ih (half_pos hδ) (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    obtain ⟨h₁,h₂,h₃⟩ := hv (d+1) (Finset.mem_insert_self ..)
    obtain ⟨γ',hγ',ha',hm,hp',he'⟩ := ht.one (hJ.trans hd) hγ H (hu _ _) h₁ h₂ m h₃ (half_pos hδ)
    refine ⟨γ',hγ',(ha'.mono hd).trans ha,?_,fun j hj => ?_⟩
    · rw [Finset.sum_insert (by simp)]
      have eq : ∑ i ∈ Finset.Ioc J d, blockPrice (γ'.coeff i) =
          ∑ i ∈ Finset.Ioc J d, blockPrice (γ.coeff i) :=
        Finset.sum_congr rfl fun i hi => congrArg blockPrice (ha' i (Finset.mem_Ioc.mp hi).2)
      rw [eq]
      exact (add_lt_add hp' hp).trans_eq (add_halves _)
    rcases Finset.mem_insert.mp hj with h | h
    · subst j
      exact ⟨hm,he'⟩
    have hj' := (Finset.mem_Ioc.mp h).2
    exact ⟨by rw [ha' j hj']; exact (he j h).1,(he j h).2.transfer (ha'.mono hj')⟩

end QG.Approximation
