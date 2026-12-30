import QG.Oscillator.BandFloor
import QG.Spectral.MatrixDomain

/-! Passage from finite occupation forms to the original form and operator domains. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Oscillator
open ScalarModel Spectral Recognition

variable {n : ℕ} {H : Hilbert} {b : HilbertBasis (Occupation n) ℂ H.E}
    {T : Entries n} {A : Spectrum H} {x y v : H.E} {b₀ κ Δ : ℝ}

/-- A positive finite form floor relative to number controls the full number
form on the original Hilbert space. -/
theorem numberRootOfFormFloor (h : MatrixRealization A b T) (hb₀ : 0 < b₀)
    (hfloor : ∀ (s : Finset (Occupation n)) (u : Occupation n → ℂ),
      (∑ j ∈ s, b₀ * (level j : ℝ) * ‖u j‖ ^ 2) ≤ (finiteMatrixForm s T u u).re)
    (hg : Graph A.root x y) :
    ∃ z, Graph (basisSpectrum b (fun j => (level j : ℝ))).root x z ∧
      b₀ * ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  let e (j : Occupation n) : ℝ := level j
  let N := basisSpectrum b e
  have hsqrt : 0 < Real.sqrt b₀ := Real.sqrt_pos.mpr hb₀
  have hsq : Real.sqrt b₀ ^ 2 = b₀ := Real.sq_sqrt hb₀.le
  have hcore (x' : H.E) (hx' : x' ∈ Submodule.span ℂ (Set.range b))
      (y' : H.E) (hy' : Graph A.root x' y') :
      ∃ z, Graph (N.mult rad) x' z ∧ ‖z‖ ≤ (Real.sqrt b₀)⁻¹ * ‖y'‖ := by
    obtain ⟨s, u, rfl⟩ := exists_basis_sum b hx'
    obtain ⟨w, hw, _⟩ := h.columns.action s u
    let z := ∑ j ∈ s, (rad (e j) * u j) • b j
    have hz : Graph (N.mult rad) (∑ j ∈ s, u j • b j) z := by
      simpa only [z, smul_smul, mul_comm] using
        graphSum s u ((basisDiagonal b e).graphAt radMeas)
    have hnorm : b₀ * ‖z‖ ^ 2 = ∑ j ∈ s, b₀ * (level j : ℝ) * ‖u j‖ ^ 2 := by
      rw [show z = ∑ j ∈ s, (rad (e j) * u j) • b j from rfl,
        basis_sum_norm_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, mul_pow, radSq (show 0 ≤ e j from Nat.cast_nonneg _), ← mul_assoc]
    refine ⟨z, hz, ?_⟩
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hsqrt).2
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hsqrt.le) (norm_nonneg _)).1
    rw [mul_pow, hsq, mul_comm, hnorm, rootNormPair h.nonnegative hy' hw, h.columns.pair hw]
    exact hfloor s u
  obtain ⟨z, hz, hzbound⟩ :=
    extendGraphBound h.core (multClosed N radMeas) (1 : Op H) (inv_nonneg.mpr hsqrt.le)
      (by simpa only [one_apply_eq_self] using hcore) hg
  refine ⟨z, ?_, ?_⟩
  · change Graph (N.mult rad) x z
    simpa only [one_apply_eq_self] using hz
  · rw [← div_eq_inv_mul] at hzbound
    have hle := (le_div_iff₀ hsqrt).mp hzbound
    have hle' := (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hsqrt.le) (norm_nonneg _)).2 hle
    rwa [mul_pow, hsq, mul_comm] at hle'

theorem numberRootOfOperatorFloor (h : MatrixRealization A b T) (hb₀ : 0 < b₀)
    (hfloor : ∀ (s : Finset (Occupation n)) (u : Occupation n → ℂ),
      (∑ j ∈ s, b₀ * (level j : ℝ) * ‖u j‖ ^ 2) ≤ (finiteMatrixForm s T u u).re)
    (hg : Graph A.operator x y) :
    ∃ z, Graph (basisSpectrum b (fun j => (level j : ℝ))).root x z ∧
      b₀ * ‖z‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨w, hw, _⟩ := (rootSquare h.nonnegative x y).mp hg
  rw [← rootNormPair h.nonnegative hw hg]
  exact numberRootOfFormFloor h hb₀ hfloor hw

/-- The finite one-line gap is inherited by the closed spectral form. -/
theorem gapOfFormCore (h : MatrixRealization A b T)
    (hgap : ∀ (s : Finset (Occupation n)) (u : Occupation n → ℂ),
      κ * (∑ j ∈ s, ‖u j‖ ^ 2) +
        Δ * ((∑ j ∈ s, ‖u j‖ ^ 2) - ‖⟪v, ∑ j ∈ s, u j • b j⟫_ℂ‖ ^ 2) ≤
          (finiteMatrixForm s T u u).re)
    (hg : Graph A.root x y) :
    κ * ‖x‖ ^ 2 + Δ * (‖x‖ ^ 2 - ‖⟪v,x⟫_ℂ‖ ^ 2) ≤ ‖y‖ ^ 2 := by
  obtain ⟨a, c, hac, ha, hc⟩ := h.core.approximate hg
  have hv : Tendsto (fun i => ⟪v,a i⟫_ℂ) atTop (𝓝 (⟪v,x⟫_ℂ)) :=
    tendsto_const_nhds.inner ha
  refine le_of_tendsto_of_tendsto
    (((ha.norm.pow 2).const_mul κ).add (((ha.norm.pow 2).sub (hv.norm.pow 2)).const_mul Δ))
    (hc.norm.pow 2) (Eventually.of_forall fun i => ?_)
  obtain ⟨s, u, hu⟩ := exists_basis_sum b (hac i).1
  obtain ⟨w, hw, _⟩ := h.columns.action s u
  have hw' := hu ▸ hw
  change κ * ‖a i‖ ^ 2 + Δ * (‖a i‖ ^ 2 - ‖⟪v,a i⟫_ℂ‖ ^ 2) ≤ ‖c i‖ ^ 2
  rw [rootNormPair h.nonnegative (hac i).2 hw', ← hu, basis_sum_norm_sq, h.columns.pair hw]
  exact hgap s u

theorem gapOfOperatorCore (h : MatrixRealization A b T)
    (hgap : ∀ (s : Finset (Occupation n)) (u : Occupation n → ℂ),
      κ * (∑ j ∈ s, ‖u j‖ ^ 2) +
        Δ * ((∑ j ∈ s, ‖u j‖ ^ 2) - ‖⟪v, ∑ j ∈ s, u j • b j⟫_ℂ‖ ^ 2) ≤
          (finiteMatrixForm s T u u).re)
    (hg : Graph A.operator x y) :
    κ * ‖x‖ ^ 2 + Δ * (‖x‖ ^ 2 - ‖⟪v,x⟫_ℂ‖ ^ 2) ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨w, hw, _⟩ := (rootSquare h.nonnegative x y).mp hg
  rw [← rootNormPair h.nonnegative hw hg]
  exact gapOfFormCore h hgap hw

/-- A positive gap away from a unit line forces every vector at the floor
to equal its orthogonal projection onto that line. -/
theorem eigen_eq_projection_of_gap (hv : ‖v‖ = 1) (hΔ : 0 < Δ)
    (hgap : ∀ {x' y' : H.E}, Graph A.operator x' y' →
      κ * ‖x'‖ ^ 2 + Δ * (‖x'‖ ^ 2 - ‖⟪v,x'⟫_ℂ‖ ^ 2) ≤ (⟪x',y'⟫_ℂ).re)
    (hg : Graph A.operator x (κ • x)) :
    x = ⟪v,x⟫_ℂ • v := by
  let a : ℂ := ⟪v,x⟫_ℂ
  have hnorm : ‖x - a • v‖ ^ 2 = ‖x‖ ^ 2 - ‖a‖ ^ 2 := by
    have hinner : (⟪x,a • v⟫_ℂ).re = ‖a‖ ^ 2 := by
      rw [inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) x v]
      change (a * conj a).re = ‖a‖ ^ 2
      rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, norm_smul, hv, mul_one, hinner]
    ring
  have hpair : (⟪x,κ • x⟫_ℂ).re = κ * ‖x‖ ^ 2 := by
    rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hle := hgap hg
  change κ * ‖x‖ ^ 2 + Δ * (‖x‖ ^ 2 - ‖a‖ ^ 2) ≤ (⟪x,κ • x⟫_ℂ).re at hle
  rw [hpair, ← hnorm] at hle
  have hnonpos : Δ * ‖x - a • v‖ ^ 2 ≤ 0 := by linarith
  have hz := nonpos_of_mul_nonpos_right hnonpos hΔ
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))))

end QG.Oscillator
