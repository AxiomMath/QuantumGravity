import QG.Cutoffs.Relative
import QG.Spectral.Core

/-! On the common diagonal domain, extend the summable tail correction after composing with
the shifted diagonal inverse. This holds for a general H-valued action on the Hermite
polynomials. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral

variable {H : Hilbert} {n : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} {T : PartialOp H} {L : CorePoly n →ₗ[ℂ] H.E}

theorem graphCoreIff (h : ∀ p, Graph T (core hh U p) (L p)) :
    IsGraphCore T (Set.range (core hh U)) ↔ HermiteClosure hh U L T := by
  have he : {x : H.E × H.E | x.1 ∈ Set.range (core hh U) ∧ Graph T x.1 x.2} =
      Set.range (fun p => (core hh U p, L p)) := by
    ext ⟨v,w⟩
    constructor
    · rintro ⟨⟨p,rfl⟩,hg⟩
      exact ⟨p,Prod.ext rfl (graphUnique (h p) hg)⟩
    · rintro ⟨p,hp⟩
      rw [← hp]
      exact ⟨⟨p,rfl⟩,h p⟩
  rw [IsGraphCore, he]
  rfl

theorem HermiteClosure.graph (h : HermiteClosure hh U L T) (p : CorePoly n) :
    Graph T (core hh U p) (L p) :=
  (h _ _).mpr (subset_closure ⟨p,rfl⟩)

theorem HermiteClosure.isCore (h : HermiteClosure hh U L T) :
    IsGraphCore T (Set.range (core hh U)) :=
  (graphCoreIff h.graph).mpr h

theorem HermiteClosure.symmetric (h : HermiteClosure hh U L T)
    (hs : ∀ p q, ⟪L p, core hh U q⟫_ℂ = ⟪core hh U p,L q⟫_ℂ) : T.IsFormalAdjoint T := by
  let G := Set.range (fun p => (core hh U p,L p))
  let C : Set ((H.E × H.E) × (H.E × H.E)) :=
    {z | ⟪z.1.2,z.2.1⟫_ℂ = ⟪z.1.1,z.2.2⟫_ℂ}
  have hc : IsClosed C := isClosed_eq (by fun_prop) (by fun_prop)
  have hi : G ×ˢ G ⊆ C := by
    rintro ⟨_,_⟩ ⟨⟨p,rfl⟩,⟨q,rfl⟩⟩
    exact hs p q
  intro x y
  exact closure_minimal hi hc (show (((x : H.E),T x),((y : H.E),T y)) ∈ closure (G ×ˢ G) by
    rw [closure_prod_eq]
    exact ⟨(h _ _).mp ⟨x.property,rfl⟩,(h _ _).mp ⟨y.property,rfl⟩⟩)

theorem perturbClosure {D : CorePoly n →ₗ[ℂ] H.E} {A : PartialOp H}
    {c : ℝ} {R : Op H} (ha : HermiteClosure hh U D A)
    (hi : InverseAt A (-(c : ℂ)) R) (hc : IsCompactOperator R)
    (hs : ∀ p q, ⟪L p, core hh U q⟫_ℂ = ⟪core hh U p,L q⟫_ℂ)
    (he : ∀ p, ‖L p - D p‖ ≤ 1/2 * ‖D p + (c : ℂ) • core hh U p‖) :
    ∃ (T : PartialOp H) (S : Op H), T.domain = A.domain ∧ IsSelfAdjoint T ∧
      IsCompactOperator S ∧ InverseAt T (-(c : ℂ)) S ∧ HermiteClosure hh U L T := by
  let shifted := D + (c : ℂ) • core hh U
  have hd : DenseRange shifted := by
    let f := fun x : H.E × H.E => x.2 + (c : ℂ) • x.1
    have hf : Continuous f := by unfold f; fun_prop
    let G := Set.range (fun p => (core hh U p,D p))
    have h : f '' G ⊆ Set.range shifted := by
      rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,rfl⟩
    intro x
    apply closure_mono h
    apply image_closure_subset_closure_image hf
    exact ⟨_, (ha _ _).mp (hi.graph x), by simp [f]⟩
  let K : Op H := (L - D).extendOfNorm shifted
  have hk (p) : K (shifted p) = L p - D p :=
    LinearMap.extendOfNorm_eq hd ⟨1/2,he⟩ p
  have hn : ‖K‖ ≤ (1/2 : ℝ) := LinearMap.opNorm_extendOfNorm_le hd (by norm_num) he
  let T : PartialOp H := ⟨A.domain, A.toFun +
    K.toLinearMap.comp (A.toFun + (c : ℂ) • A.domain.subtype)⟩
  have hdom : A.domain = T.domain := rfl
  have heq : K.toLinearMap = resolventDifference hdom hi := by
    ext x
    rw [resolventDifference_apply]
    let u : A.domain := ⟨R x,(hi.graph x).choose⟩
    change K x = A u + K (A u + (c : ℂ) • R x) - (x + -(c : ℂ) • R x)
    rw [show A u = _ from (hi.graph x).choose_spec]
    simp
  have ht (p) : Graph T (core hh U p) (L p) := by
    have h := graph_add_resolventDifference hdom hi heq (ha.graph p)
    rw [neg_smul, sub_neg_eq_add, show D p + (c : ℂ) • core hh U p = shifted p from rfl,
      hk, add_sub_cancel] at h
    exact h
  obtain ⟨S,hc',hi'⟩ := compact_inverseAt_perturbation hdom hi hc heq (hn.trans_lt (by norm_num))
  have hcl := (graphCoreIff ht).mp (graphCore_perturbation hdom hi heq hi' ha.isCore)
  have hd' : Dense (T.domain : Set H.E) := by
    apply (dense_core hh U).mono
    rintro _ ⟨p,rfl⟩
    exact (ht p).choose
  exact ⟨T,S,hdom.symm,selfAdjoint_of_inverseAt_conj hd' (hcl.symmetric hs) hi'
    (by simpa using hi'), hc',hi',hcl⟩

namespace RadialTests
variable {P : Expansion n} (R : RadialTests hh U P)

def model : PartialOp H := (basisSpectrum (occupationBasis hh U) R.diagonal).operator

/-- The infinite law is untruncated and has exactly the maximal
domain of the diagonal on the actual oscillator Hilbert space. -/
theorem close (hn : 0 < n) :
    ∃ T : PartialOp H, T.domain = R.model.domain ∧ IsSelfAdjoint T ∧
      HermiteClosure hh U (P.action hh U) T ∧
      ∃ (c : ℝ) (S : Op H), 0 < c ∧ IsCompactOperator S ∧ InverseAt T (-(c : ℂ)) S := by
  obtain ⟨c,hc,h⟩ := R.small hn
  let B := occupationBasis hh U
  obtain ⟨A,ha,hi,_,_⟩ := compact_resolvent_diagonal_nonneg B (basisOperator B R.diagonal)
    (R.escapes hn) (fun m => (R.diagonalPos m).le) hc
  have hd : HermiteClosure hh U ((core hh U).comp (weight hh U R.diagonal)) R.model :=
    weight_core hh U _
  obtain ⟨T,S,ht,hs,hS,hi',hl⟩ := perturbClosure hd hi ha (P.symmetric hh U) h
  exact ⟨T,ht,hs,hl,c,S,hc,hS,hi'⟩

theorem numberDomain (hn : 0 < n) (k : ℕ) :
    R.model.domain ≤ (numberOp hh U k).domain := by
  obtain ⟨c,hc,h⟩ := R.dominates hn k
  intro v hv
  have hg : Graph R.model v (R.model ⟨v,hv⟩) := ⟨hv,rfl⟩
  have hle (m) : |powerWeight k m| ≤ c⁻¹ * |R.diagonal m| := by
    rw [abs_of_pos (powerWeight_pos _ _), abs_of_pos (R.diagonalPos _),
      le_inv_mul_iff₀ hc]
    exact h m
  obtain ⟨y,hy,_⟩ := weight_graph_dominated hh U (inv_nonneg.mpr hc.le) hle hg
  rw [numberOp_eq]
  exact hy.choose

end RadialTests
end QG.Cutoffs
