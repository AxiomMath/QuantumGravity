import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
import QG.Scalar.Integration.ClockLines.RegisteredLineRealBasis

/-! Orthogonal infinite summands exchanged by the mate on a projection kernel. -/

noncomputable section

open QG.ScalarModel
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredLineMateSplit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

private theorem closedSpan_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ℕ → E} {U : Submodule ℂ E} (hU : IsClosed (U : Set E)) (h : ∀ n, v n ∈ U) :
    (Submodule.span ℂ (Set.range v)).topologicalClosure ≤ U := by
  apply Submodule.topologicalClosure_minimal _ _ hU
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)

private theorem infinite_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U : Submodule ℂ E} {v : ℕ → E}
    (hv : Orthonormal ℂ v) (hU : ∀ n, v n ∈ U) : ¬FiniteDimensional ℂ U := by
  intro hfin
  let w : ℕ → U := fun n => ⟨v n, hU n⟩
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp hv
  exact Module.Finite.not_linearIndependent_of_infinite w hw.linearIndependent

/-- Split the kernel of the original projection into two infinite orthogonal
summands exchanged by the Fock mate. -/
theorem exists_mateSplit {H : Hilbert} {hbar : ℝ} {F : Fock H hbar}
    (P : Op H) (hP : IsStarProjection P) (hinf : ¬FiniteDimensional ℂ P.ker)
    (T : Symmetries F) (hcomm : Function.Commute P T.mate) :
    ∃ A N : Op H, IsStarProjection A ∧ IsStarProjection N ∧
      P * A = 0 ∧ P * N = 0 ∧ A * N = 0 ∧ P + A + N = 1 ∧
      (∀ u, T.mate (A u) = N (T.mate u)) ∧
      ¬FiniteDimensional ℂ A.range ∧ ¬FiniteDimensional ℂ N.range := by
  classical
  let M := QG.Scalar.Binding.RowMate.mateOp T
  let : CompleteSpace P.ker := P.isClosed_ker.completeSpace_coe
  have hker (x : H.E) (hx : x ∈ P.ker) : M x ∈ P.ker := by
    change P x = 0 at hx
    change P (T.mate x) = 0
    rw [hcomm x, hx]
    exact map_zero M
  let J : P.ker →SL[starRingEnd ℂ] P.ker := M.restrict hker
  have hJ : Function.Involutive J := fun x => Subtype.ext (T.involutive x)
  have hj (x y : P.ker) : ⟪J x, J y⟫_ℂ = conj ⟪x, y⟫_ℂ :=
    T.anti x y
  obtain ⟨b, hb⟩ := RegisteredLineRealBasis.exists_fixed_natBasis J hJ hj hinf
  let v : ℕ → H.E := fun n => b n
  have hv (n : ℕ) : M (v n) = v n := congrArg Subtype.val (hb n)
  have hvK (n : ℕ) : v n ∈ P.ker := (b n).property
  have hinner (i j : ℕ) : ⟪v i, v j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j

  let s : ℂ := (Real.sqrt 2 : ℝ)
  let t : ℂ := s / 2
  have hs : s ^ 2 = 2 := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ht : conj t = t := by
    dsimp [t, s]
    rw [show (2 : ℂ) = (↑(2 : ℝ) : ℂ) by norm_num, map_div₀, Complex.conj_ofReal,
      Complex.conj_ofReal]
  have hst : s * t = 1 := by
    dsimp [t]
    linear_combination hs / 2
  have ht₂ : t * t * 2 = 1 := by
    dsimp [t]
    linear_combination hs / 2
  let q (z : ℂ) (n : ℕ) : H.E := t • (v (2 * n) + z • v (2 * n + 1))
  let a := q Complex.I
  let d := q (-Complex.I)
  have hi (r z : ℂ) (i j : ℕ) :
      ⟪q r i, q z j⟫_ℂ = if i = j then t * t * (1 + conj r * z) else 0 := by
    have heo : 2 * i ≠ 2 * j + 1 := by omega
    have hoe : 2 * i + 1 ≠ 2 * j := by omega
    simp only [q, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hinner, ht, heo, hoe, ite_false, mul_zero, add_zero, zero_add]
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      ring
    · have hee : 2 * i ≠ 2 * j := by omega
      simp [h, hee]
  have ha : Orthonormal ℂ a := by
    rw [orthonormal_iff_ite]
    intro i j
    have h : conj Complex.I * Complex.I = 1 := by rw [Complex.conj_I, neg_mul,
      Complex.I_mul_I, neg_neg]
    simpa only [a, h, show (1 : ℂ) + 1 = 2 by norm_num, ht₂] using hi Complex.I Complex.I i j
  have hd : Orthonormal ℂ d := by
    rw [orthonormal_iff_ite]
    intro i j
    have h : conj (-Complex.I) * -Complex.I = 1 := by
      rw [map_neg, Complex.conj_I, neg_neg, mul_neg, Complex.I_mul_I, neg_neg]
    simpa only [d, h, show (1 : ℂ) + 1 = 2 by norm_num, ht₂] using hi (-Complex.I) (-Complex.I) i j
  have had (i j : ℕ) : ⟪a i, d j⟫_ℂ = 0 := by
    have h : conj Complex.I * -Complex.I = -1 := by
      rw [Complex.conj_I, neg_mul_neg, Complex.I_mul_I]
    simpa [a, d, h] using hi Complex.I (-Complex.I) i j
  have hm (i : ℕ) : M (a i) = d i := by
    simp only [a, d, q, map_smulₛₗ, map_add, ht, hv, Complex.conj_I]
  have hm' (i : ℕ) : M (d i) = a i := by
    rw [← hm i]
    exact T.involutive _

  let U := (Submodule.span ℂ (Set.range a)).topologicalClosure
  let V := (Submodule.span ℂ (Set.range d)).topologicalClosure
  have hU : IsClosed (U : Set H.E) := Submodule.isClosed_topologicalClosure _
  have hV : IsClosed (V : Set H.E) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace U := hU.completeSpace_coe
  let : CompleteSpace V := hV.completeSpace_coe
  have haU (n : ℕ) : a n ∈ U :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  have hdV (n : ℕ) : d n ∈ V :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  have hqK (z : ℂ) (n : ℕ) : q z n ∈ P.ker :=
    P.ker.smul_mem _ (P.ker.add_mem (hvK _) (P.ker.smul_mem _ (hvK _)))
  have hUK : U ≤ P.ker := closedSpan_le P.isClosed_ker (hqK Complex.I)
  have hVK : V ≤ P.ker := closedSpan_le P.isClosed_ker (hqK (-Complex.I))
  have huv : U ⟂ V := by
    have hle : V ≤ Uᗮ := by
      apply closedSpan_le U.isClosed_orthogonal
      intro n
      have hp : U ≤ (ℂ ∙ d n)ᗮ := by
        apply closedSpan_le (ℂ ∙ d n).isClosed_orthogonal
        intro i
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (had i n)
      exact fun x hx => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hp hx)
    exact (Submodule.isOrtho_iff_le.mpr hle).symm
  have hUV : U ≤ V.comap M.toLinearMap := by
    apply closedSpan_le (hV.preimage M.continuous)
    exact fun i => show M (a i) ∈ V from hm i ▸ hdV i
  have hVU : V ≤ U.comap M.toLinearMap := by
    apply closedSpan_le (hU.preimage M.continuous)
    exact fun i => show M (d i) ∈ U from hm' i ▸ haU i

  let A : Op H := U.starProjection
  let N : Op H := V.starProjection
  have hpA : P * A = 0 := by
    ext u
    exact hUK (U.starProjection_apply_mem u)
  have hpN : P * N = 0 := by
    ext u
    exact hVK (V.starProjection_apply_mem u)
  have hAN : A * N = 0 := huv.starProjection_comp_starProjection
  have hex (u : H.E) : T.mate (A u) = N (T.mate u) := by
    change M (A u) = V.starProjection (M u)
    symm
    apply Submodule.eq_starProjection_of_mem_orthogonal (K := V) (hUV (U.starProjection_apply_mem u))
    intro y hy
    have h := T.anti (M y) (u - A u)
    change ⟪M (M y), M (u - A u)⟫_ℂ = conj ⟪M y, u - A u⟫_ℂ at h
    have hmy : M y ∈ U := hVU hy
    have hz := Submodule.inner_right_of_mem_orthogonal hmy (U.sub_starProjection_mem_orthogonal u)
    rw [show M (M y) = y from T.involutive y, map_sub, hz, map_zero] at h
    exact h

  -- The projection sum fixes the basis of the kernel, by undoing each pair.
  let D : Op H := A + N - 1
  have hUD : U ≤ D.ker := by
    intro x hx
    change A x + N x - x = 0
    rw [Submodule.starProjection_eq_self_iff.mpr hx,
      (Submodule.starProjection_apply_eq_zero_iff V).mpr (Submodule.isOrtho_iff_le.mp huv hx),
      add_zero, sub_self]
  have hVD : V ≤ D.ker := by
    intro x hx
    change A x + N x - x = 0
    rw [(Submodule.starProjection_apply_eq_zero_iff U).mpr (Submodule.isOrtho_iff_le.mp huv.symm hx),
      Submodule.starProjection_eq_self_iff.mpr hx, zero_add, sub_self]
  have hpair (z : ℂ) (n : ℕ) : s • q z n = v (2 * n) + z • v (2 * n + 1) := by
    simp only [q, smul_smul, hst, one_smul]
  have hvD (n : ℕ) : v n ∈ D.ker := by
    have hp : v (2 * (n / 2)) + Complex.I • v (2 * (n / 2) + 1) ∈ D.ker := by
      rw [← hpair]
      exact D.ker.smul_mem _ (hUD (haU _))
    have hn : v (2 * (n / 2)) + (-Complex.I) • v (2 * (n / 2) + 1) ∈ D.ker := by
      rw [← hpair]
      exact D.ker.smul_mem _ (hVD (hdV _))
    by_cases h : n % 2 = 0
    · have hn' : 2 * (n / 2) = n := by omega
      have he := D.ker.smul_mem (1 / 2 : ℂ) (D.ker.add_mem hp hn)
      rw [← hn']
      convert he using 1
      module
    · have hn' : 2 * (n / 2) + 1 = n := by omega
      have hiD : Complex.I • v (2 * (n / 2) + 1) ∈ D.ker := by
        convert D.ker.smul_mem (1 / 2 : ℂ) (D.ker.sub_mem hp hn) using 1
        module
      have ho := D.ker.smul_mem (-Complex.I) hiD
      rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, hn'] at ho
  have hKD : P.ker ≤ D.ker := by
    have hle : (Submodule.span ℂ (Set.range (⇑b))).topologicalClosure ≤
        D.ker.comap P.ker.subtype := by
      apply closedSpan_le (D.isClosed_ker.preimage continuous_subtype_val)
      exact hvD
    rw [b.dense_span] at hle
    exact fun u hu => hle (Submodule.mem_top : (⟨u, hu⟩ : P.ker) ∈ ⊤)
  have hsum : P + A + N = 1 := by
    ext u
    have hp : P (P u) = P u := congrArg (fun Q : Op H => Q u) hP.isIdempotentElem
    have hu : u - P u ∈ P.ker := by
      change P (u - P u) = 0
      rw [map_sub, hp, sub_self]
    have horth : P u ∈ P.kerᗮ := by
      intro x hx
      change P x = 0 at hx
      change ⟪x, P u⟫_ℂ = 0
      rw [← P.adjoint_inner_left, show P.adjoint = P from hP.isSelfAdjoint.star_eq,
        hx, inner_zero_left]
    have ha0 : A (P u) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff U).mpr (fun x hx => horth x (hUK hx))
    have hn0 : N (P u) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff V).mpr (fun x hx => horth x (hVK hx))
    have h := hKD hu
    change A (u - P u) + N (u - P u) - (u - P u) = 0 at h
    rw [map_sub, map_sub, ha0, hn0, sub_zero, sub_zero, sub_eq_zero] at h
    change P u + A u + N u = u
    rw [add_assoc, h]
    abel
  refine ⟨A, N, isStarProjection_starProjection, isStarProjection_starProjection,
    hpA, hpN, hAN, hsum, hex, ?_, ?_⟩
  · change ¬FiniteDimensional ℂ U.starProjection.range
    rw [Submodule.range_starProjection]
    exact infinite_of_orthonormal ha haU
  · change ¬FiniteDimensional ℂ V.starProjection.range
    rw [Submodule.range_starProjection]
    exact infinite_of_orthonormal hd hdV

end QG.Scalar.Integration.RegisteredLineMateSplit
