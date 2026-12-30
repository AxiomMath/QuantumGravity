import QG.Oscillator.Basis
import QG.Spectral.Perturbation
import Mathlib.Analysis.Normed.Operator.Extend

/-! Extend a small polynomial correction from the Hermite core to the wall domain. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Oscillator

open ScalarModel Spectral
open Recognition (graphValue)

variable {H : Hilbert} {n : ℕ} {hbar : ℝ}

private theorem range_graph_eq {X : Type*} {T : PartialOp H} {a b : X → H.E}
    (h : ∀ p, Graph T (a p) (b p)) :
    {x : H.E × H.E | x.1 ∈ Set.range a ∧ Graph T x.1 x.2} =
      Set.range (fun p => (a p, b p)) := by
  ext ⟨v, w⟩
  constructor
  · rintro ⟨⟨p, rfl⟩, hw⟩
    refine ⟨p, Prod.ext rfl ?_⟩
    exact (h p).choose_spec.symm.trans (graphValue hw (h p).choose)
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact ⟨⟨p, rfl⟩, h p⟩

/-- A small bound on the shifted Hermite core gives the full self-adjoint
polynomial operator on the wall domain, with a compact shifted inverse. -/
theorem perturb_core (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (q : SymbolPoly n)
    (D : Module.End ℂ (CorePoly n)) {A : PartialOp H} {c : ℝ} {R : Op H}
    (hR : InverseAt A (-(c : ℂ)) R) (hc : IsCompactOperator R)
    (ha : ∀ v w, Graph A v w ↔
      (v, w) ∈ closure (Set.range fun p => (core hh U p, core hh U (D p))))
    (hsmall : ∀ p, ‖core hh U (polyQuant hbar q p) - core hh U (D p)‖ ≤
      (1/2 : ℝ) * ‖core hh U (D p) + (c : ℂ) • core hh U p‖) :
    ∃ (T : PartialOp H) (S : Op H), T.domain = A.domain ∧ IsSelfAdjoint T ∧
      IsCompactOperator S ∧ InverseAt T (-(c : ℂ)) S ∧
      OnCore T U hbar (fun f w => Represents U w (quantize hbar q f)) := by
  let a := core hh U
  let b := a.comp D
  let d := a.comp (polyQuant hbar q)
  let G := Set.range fun p => (a p, b p)
  let shifted : CorePoly n →ₗ[ℂ] H.E := b + (c : ℂ) • a
  let delta : CorePoly n →ₗ[ℂ] H.E := d - b
  have hA (p : CorePoly n) : Graph A (a p) (b p) :=
    (ha _ _).mpr (subset_closure ⟨p, rfl⟩)
  have hd : Dense (A.domain : Set H.E) := by
    refine Dense.mono ?_ (dense_core hh U)
    rintro _ ⟨p, rfl⟩
    exact (hA p).choose
  have hshifted : DenseRange shifted := by
    let shift : H.E × H.E → H.E := fun p => p.2 + (c : ℂ) • p.1
    have hshift : Continuous shift := by dsimp [shift]; fun_prop
    have himage : shift '' G ⊆ Set.range shifted := by
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, rfl⟩
    intro x
    have hx : shift (R x, x + -(c : ℂ) • R x) = x := by simp [shift]
    rw [← hx]
    apply closure_mono himage
    apply image_closure_subset_closure_image hshift
    exact ⟨_, (ha _ _).mp (hR.graph x), rfl⟩
  let K : Op H := delta.extendOfNorm shifted
  have hK (p : CorePoly n) : K (shifted p) = delta p :=
    LinearMap.extendOfNorm_eq hshifted ⟨1/2, hsmall⟩ p
  have hKn : ‖K‖ ≤ (1/2 : ℝ) :=
    LinearMap.opNorm_extendOfNorm_le hshifted (by norm_num) hsmall
  let T : PartialOp H := ⟨A.domain, A.toFun +
    K.toLinearMap.comp (A.toFun + (c : ℂ) • A.domain.subtype)⟩
  let correct : H.E × H.E → H.E := fun p => p.2 + K (p.2 + (c : ℂ) • p.1)
  have hcorrect : Continuous correct := by dsimp [correct]; fun_prop
  have hcorrect_core (p : CorePoly n) : correct (a p, b p) = d p := by
    change b p + K (shifted p) = d p
    rw [hK]
    change b p + (d p - b p) = d p
    abel
  have hT (p : CorePoly n) : Graph T (a p) (d p) := by
    refine ⟨(hA p).choose, ?_⟩
    change correct (a p, A ⟨a p, (hA p).choose⟩) = d p
    rw [(hA p).choose_spec, hcorrect_core]
  have hsym : T.IsFormalAdjoint T := by
    intro u v
    let C : Set ((H.E × H.E) × (H.E × H.E)) :=
      {p | ⟪correct p.1, p.2.1⟫_ℂ = ⟪p.1.1, correct p.2⟫_ℂ}
    have hclosed : IsClosed C :=
      isClosed_eq ((hcorrect.comp continuous_fst).inner continuous_snd.fst)
        (continuous_fst.fst.inner (hcorrect.comp continuous_snd))
    have hincl : G ×ˢ G ⊆ C := by
      rintro ⟨_, _⟩ ⟨⟨p, rfl⟩, ⟨r, rfl⟩⟩
      change ⟪correct (a p, b p), a r⟫_ℂ = ⟪a p, correct (a r, b r)⟫_ℂ
      rw [hcorrect_core, hcorrect_core]
      exact core_quant_symmetric hh U q p r
    have hm : (((u : H.E), A u), ((v : H.E), A v)) ∈ closure (G ×ˢ G) := by
      rw [closure_prod_eq]
      exact ⟨(ha _ _).mp ⟨u.property, rfl⟩, (ha _ _).mp ⟨v.property, rfl⟩⟩
    exact closure_minimal hincl hclosed hm
  have hdom : A.domain = T.domain := rfl
  have hKdiff : K.toLinearMap = resolventDifference hdom hR := by
    ext x
    rw [resolventDifference_apply]
    let u : A.domain := ⟨R x, (hR.graph x).choose⟩
    change K x = correct ((u : H.E), A u) - (x + -(c : ℂ) • R x)
    rw [show A u = x + -(c : ℂ) • R x from (hR.graph x).choose_spec]
    simp [correct, u]
  have hcore : IsGraphCore A (Set.range a) := by
    intro v w
    rw [range_graph_eq hA]
    exact ha v w
  obtain ⟨S, hcomp, hS, hsa, htransfer⟩ :=
    wall_perturbation hdom hd hsym c hR hc hKdiff (hKn.trans_lt (by norm_num))
  refine ⟨T, S, hdom.symm, hsa, hcomp, hS, (onCore_iff hh U T q).mpr ?_⟩
  intro v w
  have ht := htransfer _ hcore v w
  rw [range_graph_eq hT] at ht
  exact ht

end QG.Oscillator
