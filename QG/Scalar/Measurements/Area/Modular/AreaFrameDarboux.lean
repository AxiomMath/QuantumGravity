import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Darboux generators normalized for the physical Weyl multiplier. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

universe u

/-- A spanning family of symplectic pairs normalized so that twice the mixed
pairing is the coordinate Kronecker delta. -/
structure DarbouxFamily {E : Type u} [AddCommGroup E] [Module ℝ E]
    (σ : LinearMap.BilinForm ℝ E) (n : ℕ) where
  q : Fin n → E
  p : Fin n → E
  skew : ∀ i j, σ (q i) (q j) = 0 ∧ σ (p i) (p j) = 0 ∧
    2 * σ (q i) (p j) = if i = j then 1 else 0
  spans : ∀ v : E, ∃ a b : Fin n → ℝ, v = ∑ i, (a i • q i + b i • p i)

private theorem darbouxPair_nondegenerate {E : Type u} [AddCommGroup E] [Module ℝ E]
    (σ : LinearMap.BilinForm ℝ E) (ha : σ.IsAlt) {q p : E} (hqp : σ q p ≠ 0) :
    (σ.restrict (Submodule.span ℝ {q, p})).Nondegenerate := by
  let P := Submodule.span ℝ {q, p}
  have hq : q ∈ P := Submodule.subset_span (by simp)
  have hp : p ∈ P := Submodule.subset_span (by simp)
  have hpq : σ p q ≠ 0 := fun h => hqp (ha.isRefl _ _ h)
  have hl (v : P) (hv : ∀ u : P, σ.restrict P v u = 0) : v = 0 := by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp v.property
    have he (u : P) : a * σ q u + b * σ p u = 0 := by
      have h := hv u
      change σ (v : E) (u : E) = 0 at h
      rw [← hab, map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
      exact h
    have hA := he ⟨p, hp⟩
    change a * σ q p + b * σ p p = 0 at hA
    rw [ha.self_eq_zero, mul_zero, add_zero] at hA
    have hB := he ⟨q, hq⟩
    change a * σ q q + b * σ p q = 0 at hB
    rw [ha.self_eq_zero, mul_zero, zero_add] at hB
    apply Subtype.ext
    rw [← hab, (mul_eq_zero.mp hA).resolve_right hqp, (mul_eq_zero.mp hB).resolve_right hpq,
      zero_smul, zero_smul, add_zero]
    rfl
  exact ⟨hl, fun v hv => hl v fun z => ha.isRefl _ _ (hv z)⟩

private theorem darbouxFamily_of_finrank (d : ℕ) :
    ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E],
      Module.finrank ℝ E = d →
      ∀ σ : LinearMap.BilinForm ℝ E, σ.IsAlt → σ.Nondegenerate →
        ∃ n, Nonempty (DarbouxFamily σ n) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro E _ _ _ hd σ ha hn
    by_cases hd0 : d = 0
    · let : Subsingleton E := Module.finrank_zero_iff.mp (hd.trans hd0)
      exact ⟨0, ⟨⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
        fun v => ⟨Fin.elim0, Fin.elim0, Subsingleton.elim _ _⟩⟩⟩⟩
    obtain ⟨q, hq0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℝ E by rw [hd]; exact Nat.pos_of_ne_zero hd0)
    obtain ⟨p₀, hp₀⟩ : ∃ p, σ q p ≠ 0 := by
      by_contra! h
      exact hq0 (hn.1 q h)
    let p := (2 * σ q p₀)⁻¹ • p₀
    have hqp : 2 * σ q p = 1 := by
      rw [show σ q p = (2 * σ q p₀)⁻¹ * σ q p₀ by rw [map_smul, smul_eq_mul]]
      rw [mul_left_comm, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hp₀)]
    let P := Submodule.span ℝ {q, p}
    let Q := σ.orthogonal P
    have hq : q ∈ P := Submodule.subset_span (by simp)
    have hp : p ∈ P := Submodule.subset_span (by simp)
    have hP : (σ.restrict P).Nondegenerate :=
      darbouxPair_nondegenerate σ ha (fun h => by simp [h] at hqp)
    have hc : IsCompl P Q := σ.isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl hP
    have hQ : (σ.restrict Q).Nondegenerate := by
      apply σ.nondegenerate_restrict_of_disjoint_orthogonal ha.isRefl
      change Disjoint (σ.orthogonal P) (σ.orthogonal (σ.orthogonal P))
      rw [σ.orthogonal_orthogonal hn ha.isRefl]
      exact hc.disjoint.symm
    have hlt : Module.finrank ℝ Q < d := by
      have hp_pos : 0 < Module.finrank ℝ P :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨q, hq⟩, fun h => hq0 (congrArg Subtype.val h)⟩
      change Module.finrank ℝ (σ.orthogonal P) < d
      rw [σ.finrank_orthogonal hn, hd]
      omega
    obtain ⟨n, ⟨D⟩⟩ := ih _ hlt Q rfl (σ.restrict Q) (fun v => ha.self_eq_zero v) hQ
    let q' : Fin (n + 1) → E := Fin.cons q (fun i => (D.q i : E))
    let p' : Fin (n + 1) → E := Fin.cons p (fun i => (D.p i : E))
    have horth (v : E) (hv : v ∈ P) (u : Q) : σ v u = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp u.property v hv
    refine ⟨n + 1, ⟨⟨q', p', ?_, ?_⟩⟩⟩
    · intro i j
      refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa [q', p'] using
            And.intro (ha.self_eq_zero q) (And.intro (ha.self_eq_zero p) hqp)
        · simp only [q', p', Fin.cons_zero, Fin.cons_succ, Ne.symm (Fin.succ_ne_zero j), ite_false]
          exact ⟨horth q hq (D.q j), horth p hp (D.p j), by rw [horth q hq (D.p j), mul_zero]⟩
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp only [q', p', Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false]
          exact ⟨ha.isRefl _ _ (horth q hq (D.q i)), ha.isRefl _ _ (horth p hp (D.p i)),
            by rw [ha.isRefl _ _ (horth p hp (D.q i)), mul_zero]⟩
        · simpa only [q', p', Fin.cons_succ, Fin.succ_inj, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using D.skew i j
    · intro v
      have hv : v ∈ P ⊔ Q := hc.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨vP, hvP, vQ, hvQ, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨a₀, b₀, hab₀⟩ := Submodule.mem_span_pair.mp hvP
      obtain ⟨a, b, hab⟩ := D.spans ⟨vQ, hvQ⟩
      have hQ' : vQ = ∑ i, (a i • (D.q i : E) + b i • (D.p i : E)) := by
        have h := congrArg Q.subtype hab
        simpa only [map_sum, map_add, map_smul, Submodule.coe_subtype] using h
      refine ⟨Fin.cons a₀ a, Fin.cons b₀ b, ?_⟩
      rw [Fin.sum_univ_succ, ← hab₀, hQ']
      simp only [q', p', Fin.cons_zero, Fin.cons_succ]

/-- Every finite-dimensional nondegenerate alternating form has a spanning
Darboux family, including the zero-dimensional case. -/
theorem exists_darbouxFamily {E : Type u} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (σ : LinearMap.BilinForm ℝ E) (ha : σ.IsAlt) (hn : σ.Nondegenerate) :
    ∃ n, Nonempty (DarbouxFamily σ n) :=
  darbouxFamily_of_finrank _ E rfl σ ha hn

end QG.Scalar.Laboratory
