import QG.Canonical.BlackHoles.Exchange
import QG.Scalar.BlackHoles.Records.Memory.Units
import QG.Recognition.Normal

/-! Disjoint square-root weights turn common diagonal mixtures into a scalar compression. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Scalar.Records
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.PrivateMixture

open private basisIso basisIso_ket from QG.Canonical.BlackHoles.Exchange

variable {H : Hilbert} {N d n : ℕ}

private def mixture (e : Fin N → H.E) (w : Fin d → Fin N → ℝ) (j : Fin d) : H.E :=
  ∑ i, (Real.sqrt (w j i) : ℂ) • e i

private theorem mixture_entry (e : Fin N → H.E) (w : Fin d → Fin N → ℝ)
    (hw : ∀ j i, 0 ≤ w j i) (hdis : ∀ j l, j ≠ l → ∀ i, w j i * w l i = 0)
    (T : Op H) (hT : ∀ i i', i ≠ i' → ⟪e i, T (e i')⟫_ℂ = 0) (j l : Fin d) :
    ⟪mixture e w j, T (mixture e w l)⟫_ℂ =
      if j = l then ∑ i, (w j i : ℂ) * ⟪e i, T (e i)⟫_ℂ else 0 := by
  have hsum : ⟪mixture e w j, T (mixture e w l)⟫_ℂ =
      ∑ i, ((Real.sqrt (w j i) : ℂ) * (Real.sqrt (w l i) : ℂ)) * ⟪e i, T (e i)⟫_ℂ := by
    simp only [mixture, map_sum, sum_inner, inner_sum, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ i' : Fin N, if i = i' then
          ((Real.sqrt (w j i) : ℂ) * (Real.sqrt (w l i) : ℂ)) * ⟪e i, T (e i)⟫_ℂ else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i' _
        by_cases h : i = i'
        · subst i'
          rw [ite_eq_left rfl]
          ring
        · simp only [ite_eq_right h, hT i' i (Ne.symm h), mul_zero]
      _ = _ := by simp
  rw [hsum]
  by_cases hjl : j = l
  · subst l
    rw [ite_eq_left rfl]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw j i)]
  · rw [ite_eq_right hjl]
    apply Finset.sum_eq_zero
    intro i _
    rcases mul_eq_zero.mp (hdis j l hjl i) with h | h
    · simp [h]
    · simp [h]

/-- Disjoint probability mixtures with the same diagonal readings give an isometric scalar compression. -/
theorem scalar_compression (A : Fin n → Op H) (e : Fin N → H.E) (he : Orthonormal ℂ e)
    (hoff : ∀ k i i', i ≠ i' → ⟪e i, A k (e i')⟫_ℂ = 0)
    (him : ∀ i k, (⟪e i, A k (e i)⟫_ℂ).im = 0)
    (w : Fin d → Fin N → ℝ) (hw : ∀ j i, 0 ≤ w j i) (hn : ∀ j, ∑ i, w j i = 1)
    (hdis : ∀ j l, j ≠ l → ∀ i, w j i * w l i = 0)
    (m : Fin n → ℝ) (hmean : ∀ j k, ∑ i, w j i * (⟪e i, A k (e i)⟫_ℂ).re = m k) :
    ∃ V : Iso (Dits d) H,
      (∀ j, V (ket j) = ∑ i, (Real.sqrt (w j i) : ℂ) • e i) ∧
      ∀ k v u, ⟪V v, A k (V u)⟫_ℂ = (m k : ℂ) * ⟪v, u⟫_ℂ := by
  have hone (j : Fin d) : ∑ i, (w j i : ℂ) * ⟪e i, (1 : Op H) (e i)⟫_ℂ = 1 := by
    have hui (i : Fin N) : ⟪e i, e i⟫_ℂ = 1 := by
      simpa using (orthonormal_iff_ite.mp he i i)
    simp only [one_apply_eq_self, hui, mul_one]
    rw [← Complex.ofReal_sum, hn j, Complex.ofReal_one]
  have horth : Orthonormal ℂ (mixture e w) := by
    apply orthonormal_iff_ite.mpr
    intro j l
    have hz (i i' : Fin N) (h : i ≠ i') : ⟪e i, (1 : Op H) (e i')⟫_ℂ = 0 := by
      rw [one_apply_eq_self]
      exact he.inner_eq_zero h
    change ⟪mixture e w j, (1 : Op H) (mixture e w l)⟫_ℂ = _
    rw [mixture_entry e w hw hdis 1 hz j l, hone j]
  let V : Iso (Dits d) H := basisIso (mixture e w) horth
  have hket (j : Fin d) : V (ket j) = mixture e w j := basisIso_ket _ _ _
  have hcomplex_mean (j : Fin d) (k : Fin n) :
      ∑ i, (w j i : ℂ) * ⟪e i, A k (e i)⟫_ℂ = (m k : ℂ) := by
    calc
      _ = ∑ i, ((w j i * (⟪e i, A k (e i)⟫_ℂ).re : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        have hreal : ((⟪e i, A k (e i)⟫_ℂ).re : ℂ) = ⟪e i, A k (e i)⟫_ℂ := by
          apply Complex.ext
          · exact Complex.ofReal_re _
          · rw [Complex.ofReal_im, him i k]
        rw [Complex.ofReal_mul, hreal]
      _ = _ := by rw [← Complex.ofReal_sum, hmean j k]
  have hcompressed (k : Fin n) :
      sandwich V.toContinuousLinearMap (A k) = (m k : ℂ) • (1 : Op (Dits d)) := by
    apply op_ext_ket
    intro j l
    rw [sandwichEntry]
    change ⟪V (ket j), A k (V (ket l))⟫_ℂ = _
    rw [hket j, hket l, mixture_entry e w hw hdis (A k) (hoff k) j l, hcomplex_mean j k]
    rw [smul_apply, one_apply_eq_self, inner_smul_right, ket_inner]
    by_cases h : j = l <;> simp [h]
  refine ⟨V, hket, fun k v u => ?_⟩
  calc
    _ = ⟪v, sandwich V.toContinuousLinearMap (A k) u⟫_ℂ :=
      (sandwichEntry V.toContinuousLinearMap (A k) v u).symm
    _ = _ := by rw [hcompressed k, smul_apply, one_apply_eq_self, inner_smul_right]

end QG.Scalar.Binding.PrivateMixture
