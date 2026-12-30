import QG.Scalar.BlackHoles.Records.Memory.Schmidt
import QG.Scalar.BlackHoles.Records.Memory.Subadditive

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {H K L R M W : Hilbert}

/-- The carrier of a split with two finite legs is finite-dimensional. -/
theorem finiteDimensional_split [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E]
    (J : Split H K L) : FiniteDimensional ℂ L.E :=
  (productBasis J (stdOrthonormalBasis ℂ H.E)
    (stdOrthonormalBasis ℂ K.E)).toBasis.finiteDimensional_of_finite

private theorem pair_left_total {ι : Type} {f : ι → H.E} (hf : Total f) (J : Split H K L) :
    Total (fun p : ι × K.E => J.pair (f p.1) p.2) := by
  let S := Submodule.span ℂ (Set.range (fun p : ι × K.E => J.pair (f p.1) p.2))
  apply (totalSpan _).mpr
  change Dense (S : Set L.E)
  apply Dense.of_closure
  apply J.full.mono
  change _ ≤ S.topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨x, y, rfl⟩
  let P := pairWith J y
  have hmap : Submodule.span ℂ (Set.range f) ≤ S.comap P.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(i, y), rfl⟩
  have hsub : P '' (Submodule.span ℂ (Set.range f) : Set H.E) ⊆ (S : Set L.E) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hmap hu
  exact closure_mono hsub (image_closure_subset_closure_image P.continuous
    ⟨x, (totalSpan _).mp hf x, rfl⟩)

/-- Reassociate the three legs using density of product vectors on each carrier. -/
theorem reassociateSplit_exists (J : Split H K L) (Q : Split L R W) (B : Split K R M) :
    ∃ C : Split H M W,
      (∀ x y z, C.pair x (B.pair y z) = Q.pair (J.pair x y) z) ∧
      (∀ X, C.left.pull X = Q.left.pull (J.left.pull X)) ∧
      (∀ Y, C.right.pull (B.left.pull Y) = Q.left.pull (J.right.pull Y)) ∧
      (∀ Z, C.right.pull (B.right.pull Z) = Q.right.pull Z) := by
  obtain ⟨F, ⟨P⟩⟩ := hasSplit H M
  let f (p : (H.E × K.E) × R.E) := P.pair p.1.1 (B.pair p.1.2 p.2)
  have hf : Total f := by
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp (pair_left_total (pairTotal B) (swapLegs P))).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨⟨y, z⟩, x⟩, rfl⟩
    exact ⟨((x, y), z), rfl⟩
  have ht := pair_left_total (pairTotal J) Q
  obtain ⟨U, hU⟩ := totalEquiv ht hf (by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply]
    change ⟪Q.pair (J.pair p.1.1 p.1.2) p.2, Q.pair (J.pair q.1.1 q.1.2) q.2⟫_ℂ =
      ⟪P.pair p.1.1 (B.pair p.1.2 p.2), P.pair q.1.1 (B.pair q.1.2 q.2)⟫_ℂ
    rw [Q.inner, J.inner, P.inner, B.inner, mul_assoc])
  let C := transportSplit P U
  have hC (x : H.E) (y : K.E) (z : R.E) :
      C.pair x (B.pair y z) = Q.pair (J.pair x y) z :=
    U.symm_apply_eq.mpr (hU ((x, y), z)).symm
  refine ⟨C, hC, fun X => ?_, fun Y => ?_, fun Z => ?_⟩
  · apply onTotal ht
    rintro ⟨⟨x, y⟩, z⟩
    change C.left.pull X (Q.pair (J.pair x y) z) = Q.left.pull (J.left.pull X) (Q.pair (J.pair x y) z)
    conv_lhs => rw [← hC, C.first, hC]
    rw [Q.first, J.first]
  · apply onTotal ht
    rintro ⟨⟨x, y⟩, z⟩
    change C.right.pull (B.left.pull Y) (Q.pair (J.pair x y) z) =
      Q.left.pull (J.right.pull Y) (Q.pair (J.pair x y) z)
    conv_lhs => rw [← hC, C.second, B.first, hC]
    rw [Q.first, J.second]
  · apply onTotal ht
    rintro ⟨⟨x, y⟩, z⟩
    change C.right.pull (B.right.pull Z) (Q.pair (J.pair x y) z) = Q.right.pull Z (Q.pair (J.pair x y) z)
    conv_lhs => rw [← hC, C.second, B.second, hC]
    rw [Q.second]

/-- A finite-dimensional normal state is the left reduction of a pure state on a finite split. -/
theorem finitePurification [FiniteDimensional ℂ L.E] (ρ : State L) :
    ∃ (R W : Hilbert) (Q : Split L R W) (ω : State W),
      FiniteDimensional ℂ R.E ∧ FiniteDimensional ℂ W.E ∧
        Pure ω ∧ Reduced Q.left.pull ω ρ := by
  obtain ⟨e, p, hp, hpm, hpr⟩ := finiteSpectral ρ
  let ι := Fin (Module.finrank ℂ L.E)
  let R := Register ι
  let b : OrthonormalBasis ι ℂ R.E := EuclideanSpace.basisFun ι ℂ
  let : FiniteDimensional ℂ R.E := b.toBasis.finiteDimensional_of_finite
  obtain ⟨W, ⟨Q⟩⟩ := hasSplit L R
  let v : W.E := ∑ i, (Real.sqrt (p i) : ℂ) • Q.pair (e i) (b i)
  have hslice (i : ι) : schmidtSlice (swapLegs Q) v (b i) = (Real.sqrt (p i) : ℂ) • e i := by
    change (pairWith Q (b i)).adjoint v = _
    simp only [v, map_sum, map_smul, pairWith_adjoint, b.inner_eq_ite, ite_smul, one_smul,
      zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hread (T : Op L) : ev v (Q.left.pull T) = ρ.read T := by
    rw [← show (swapLegs Q).right.pull T = Q.left.pull T from rfl,
      schmidtSlice_read (swapLegs Q) b v T, hpr T]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hslice, ev, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
  have hv : ‖v‖ = 1 := by
    have h := congrArg Complex.re (hread (1 : Op L))
    rw [Q.left.total, readOne, Complex.one_re, ev, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)
  let ω : State W := Density.pure v hv
  have hω (T : Op W) : ω.read T = ev v T := pureRead v hv T
  exact ⟨R, W, Q, ω, inferInstance, finiteDimensional_split Q, ⟨v, hv, hω⟩,
    fun T => ((hω (Q.left.pull T)).trans (hread T)).symm⟩

/-- The entropy triangle inequality for the actual reductions of a finite split. -/
theorem entropy_triangle [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E]
    [FiniteDimensional ℂ L.E] (J : Split H K L) {ρ : State L} {a : State H} {b : State K}
    (ha : Reduced J.left.pull ρ a) (hb : Reduced J.right.pull ρ b) :
    |entropy ρ - entropy a| ≤ entropy b := by
  have hu := entropy_subadditive J ha hb (finiteEntropy a) (finiteEntropy b) (finiteEntropy ρ)
  obtain ⟨R, W, Q, ω, hR, _, hω, hρ⟩ := finitePurification ρ
  let : FiniteDimensional ℂ R.E := hR
  obtain ⟨M, ⟨B⟩⟩ := hasSplit K R
  let := finiteDimensional_split B
  obtain ⟨C, _, hCL, hCK, hCR⟩ := reassociateSplit_exists J Q B
  obtain ⟨c, hc⟩ := channelState Q.right ω
  obtain ⟨d, hd⟩ := channelState C.right ω
  have ha' : Reduced C.left.pull ω a := fun T => by rw [ha T, hρ, hCL]
  have hb' : Reduced B.left.pull d b := fun T => by rw [hb T, hρ, ← hCK, hd]
  have hc' : Reduced B.right.pull d c := fun T => by rw [← hd, hCR, hc]
  have hρc : entropy ρ = entropy c := pure_entropy_eq Q hω hρ (fun T => (hc T).symm)
  have had : entropy a = entropy d := pure_entropy_eq C hω ha' (fun T => (hd T).symm)
  have hl := entropy_subadditive B hb' hc' (finiteEntropy b) (finiteEntropy c) (finiteEntropy d)
  rw [← had, ← hρc] at hl
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end QG.Scalar.Records
