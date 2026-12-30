import QG.Spectral.Diagonal
import QG.Recognition.Resolvent
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! A single compact resolvent of a self-adjoint partial operator gives a
real diagonal resolution, even for a nonreal shift. Restrict the original
operator to each nonzero eigenspace of R*R before taking spectral sums. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology Classical
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {T : PartialOp H} {z z' : ℂ} {R S : Op H}

theorem symmetricOfSelfAdjoint (ht : IsSelfAdjoint T) : T.IsFormalAdjoint T := by
  have ha := LinearPMap.adjoint_isFormalAdjoint ht.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp ht] at ha

theorem symmetricPair (hs : T.IsFormalAdjoint T) {v w x y : H.E}
    (h : Graph T v w) (k : Graph T x y) : ⟪w, x⟫_ℂ = ⟪v, y⟫_ℂ := by
  obtain ⟨hv, rfl⟩ := h
  obtain ⟨hx, rfl⟩ := k
  exact hs ⟨_, hv⟩ ⟨_, hx⟩

theorem selfAdjointGraph (ht : IsSelfAdjoint T) (v w : H.E) :
    Graph T v w ↔ ∀ x y, Graph T x y → ⟪w, x⟫_ℂ = ⟪v, y⟫_ℂ := by
  refine ⟨fun h _ _ k => symmetricPair (symmetricOfSelfAdjoint ht) h k, fun h => ?_⟩
  have hm (x : T.domain) : ⟪w, (x : H.E)⟫_ℂ = ⟪v, T x⟫_ℂ :=
    h _ _ ⟨x.property, rfl⟩
  rw [← LinearPMap.isSelfAdjoint_def.mp ht]
  exact ⟨LinearPMap.mem_adjoint_domain_of_exists v ⟨w, hm⟩,
    LinearPMap.adjoint_apply_eq ht.dense_domain _ hm⟩

namespace InverseAt

theorem injective (h : InverseAt T z R) : Function.Injective R := by
  intro x y he
  have h₁ := h.graph x
  rw [he] at h₁
  exact add_right_cancel (graphUnique h₁ (h.graph y))

theorem unique (h : InverseAt T z R) (h' : InverseAt T z S) : R = S := by
  ext x
  simpa only [add_sub_cancel_right] using (h _ _).mp (h'.graph x)

theorem adjoint (h : InverseAt T z R) (ht : IsSelfAdjoint T) :
    InverseAt T (star z) R.adjoint := by
  intro v w
  rw [selfAdjointGraph ht]
  constructor
  · intro hv
    apply ext_inner_right ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_left, inner_smul_left,
      hv _ _ (h.graph x), inner_add_right, inner_smul_right, starRingEnd_apply, star_star,
      add_sub_cancel_right]
  · intro hv x y hx
    have he := R.adjoint_inner_left (y - z • x) (w - star z • v)
    rw [hv, (h x y).mp hx, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_star] at he
    exact sub_left_inj.mp he.symm

theorem identity (h : InverseAt T z R) (k : InverseAt T z' S) (x : H.E) :
    R x - S x = (z - z') • R (S x) := by
  have he := (h _ _).mp (k.graph x)
  rw [map_sub, map_add, map_smul, map_smul] at he
  nth_rw 1 [← he]
  rw [sub_smul]
  abel

theorem commute (h : InverseAt T z R) (k : InverseAt T z' S) (x : H.E) :
    R (S x) = S (R x) := by
  by_cases he : z = z'
  · subst z'
    rw [h.unique k]
  apply smul_right_injective H.E (sub_ne_zero.mpr he)
  dsimp only
  rw [← h.identity k, ← neg_sub z' z, neg_smul, ← k.identity h, neg_sub]

theorem compact (h : InverseAt T z R) (k : InverseAt T z' S)
    (hc : IsCompactOperator R) : IsCompactOperator S := by
  have he : S = R * (1 - (z - z') • S) := by
    ext x
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul]
    rw [← h.identity k, sub_sub_cancel]
  rw [he]
  exact hc.comp_clm _

end InverseAt

/-- Include zero vectors to index all eigenspaces uniformly. -/
def Eigenpair (T : PartialOp H) := {p : ℝ × H.E // Graph T p.2 ((p.1 : ℂ) • p.2)}

def eigenvector (T : PartialOp H) (p : Eigenpair T) : H.E := p.val.2

def eigenvalue (p : Eigenpair T) : ℝ := p.val.1

theorem eigenGraph (p : Eigenpair T) :
    Graph T (eigenvector T p) ((eigenvalue p : ℂ) • eigenvector T p) := p.property

theorem eigenOrthogonal (hs : T.IsFormalAdjoint T) (p q : Eigenpair T)
    (hne : eigenvalue p ≠ eigenvalue q) :
    ⟪eigenvector T p, eigenvector T q⟫_ℂ = 0 := by
  have h := symmetricPair hs (eigenGraph p) (eigenGraph q)
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  exact (mul_eq_zero.mp (sub_mul _ _ _ |>.trans (sub_eq_zero.mpr h))).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

private theorem invariant_span (hs : T.IsFormalAdjoint T) (E : Submodule ℂ H.E)
    [FiniteDimensional ℂ E] (L : E →ₗ[ℂ] E)
    (hL : ∀ x : E, Graph T x (L x)) :
    E ≤ Submodule.span ℂ (Set.range (eigenvector T)) := by
  have hsym : L.IsSymmetric := fun x y => symmetricPair hs (hL x) (hL y)
  let b := hsym.eigenvectorBasis rfl
  have hb (i) : (b i : H.E) ∈ Set.range (eigenvector T) := by
    have he := hL (b i)
    rw [show L (b i) = (hsym.eigenvalues rfl i : ℂ) • b i from
      hsym.apply_eigenvectorBasis rfl i, Submodule.coe_smul_of_tower] at he
    exact ⟨⟨(hsym.eigenvalues rfl i, b i), he⟩, rfl⟩
  intro x hx
  have he := congrArg E.subtype (b.sum_repr ⟨x,hx⟩)
  rw [map_sum] at he
  change E.subtype ⟨x,hx⟩ ∈ _
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hb i))

open Module.End in
theorem eigenTotal (ht : IsSelfAdjoint T) (hR : InverseAt T z R)
    (hc : IsCompactOperator R) : Total (eigenvector T) := by
  let K := R.adjoint.comp R
  have hk : IsCompactOperator K := hc.clm_comp R.adjoint
  have hks : K.IsSymmetric := by
    intro x y
    change ⟪R.adjoint (R x), y⟫_ℂ = ⟪x, R.adjoint (R y)⟫_ℂ
    rw [R.adjoint_inner_left, R.adjoint_inner_right]
  have hadj := hR.adjoint ht
  have he : (⨆ μ, eigenspace K.toLinearMap μ) ≤
      Submodule.span ℂ (Set.range (eigenvector T)) := by
    apply iSup_le
    intro μ
    by_cases hμ : μ = 0
    · subst μ
      intro x hx
      have hz : R.adjoint (R x) = 0 := by
        exact (mem_eigenspace_iff.mp hx).trans (zero_smul ℂ x)
      have hz' := hR.injective (hadj.injective
        (show R.adjoint (R x) = R.adjoint (R 0) by rw [hz, map_zero, map_zero]))
      rw [hz']
      exact Submodule.zero_mem _
    let E := eigenspace K.toLinearMap μ
    let : FiniteDimensional ℂ E := ContinuousLinearMap.finite_dimensional_eigenspace hk μ hμ
    have hp (x : H.E) (hx : x ∈ E) : R.adjoint (R x) = μ • x :=
      mem_eigenspace_iff.mp hx
    have ha (x : H.E) (hx : x ∈ E) : R.adjoint x ∈ E := by
      apply mem_eigenspace_iff.mpr
      change R.adjoint (R (R.adjoint x)) = μ • R.adjoint x
      rw [hR.commute hadj x, hp x hx, map_smul]
    let L : E →ₗ[ℂ] E :=
      μ⁻¹ • R.adjoint.toLinearMap.restrict ha + z • LinearMap.id
    apply invariant_span (symmetricOfSelfAdjoint ht) E L
    intro x
    rw [hR]
    change R (μ⁻¹ • R.adjoint (x : H.E) + z • (x : H.E) - z • (x : H.E)) = (x : H.E)
    rw [add_sub_cancel_right, map_smul, hR.commute hadj, hp _ x.property, inv_smul_smul₀ hμ]
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  exact eq_bot_iff.mpr ((Submodule.orthogonal_le he).trans_eq
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hk hks))

/-- Spectral theorem on the full domain. The spectral resolution realizes
the original operator, including its multiplicities. -/
theorem spectrumOfCompact (ht : IsSelfAdjoint T) (hR : InverseAt T z R)
    (hc : IsCompactOperator R) : ∃ B : Spectrum H,
    B.operator = T ∧ Diagonal B (eigenvector T) eigenvalue ∧ Total (eigenvector T) := by
  have hd := eigenTotal ht hR hc
  have hs := symmetricOfSelfAdjoint ht
  obtain ⟨B, hB⟩ := diagonalSpectral _ _ hd (eigenOrthogonal hs)
  have hb : Diagonal B (eigenvector T) eigenvalue := hB
  have inc {v w : H.E} (h : Graph T v w) : Graph (B.mult freq) v w := by
    apply (hb.graph hd freqMeas v w).mpr
    intro i
    have hp := symmetricPair hs (eigenGraph i) h
    rw [inner_smul_left, Complex.conj_ofReal] at hp
    exact hp.symm
  refine ⟨B, graphExt fun v w => ⟨fun h => ?_, inc⟩, hb, hd⟩
  exact (selfAdjointGraph ht v w).mpr fun _ _ k =>
    symmetricPair (realSymmetric B measurable_id) h (inc k)

theorem compactSpectralCore (ht : IsSelfAdjoint T) (hR : InverseAt T z R)
    (hc : IsCompactOperator R) :
    IsGraphCore T (Submodule.span ℂ (Set.range (eigenvector T)) : Set H.E) := by
  obtain ⟨B, he, hb, hd⟩ := spectrumOfCompact ht hR hc
  have h : IsGraphCore B.operator (Submodule.span ℂ (Set.range (eigenvector T)) : Set H.E) :=
    hb.core hd freqMeas
  exact he ▸ h

end QG.Spectral
