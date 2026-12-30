import QG.Scalar.BlackHoles.Records.Memory.EntropyPinching

/-! Weight-normalized entropy estimates for the rectangular columns of a bin. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Records

open QG.ScalarModel InnerProductSpace

/-- The entropy of a normalized positive matrix is bounded by the logarithm
of the number of its nonzero eigenvalues. -/
theorem entropy_normalizedPSD_le_log_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hw : 0 < A.trace.re) :
    entropy (normalizedPSDState A hA hw) ≤ Real.log A.rank := by
  let ρ := normalizedPSDState A hA hw
  let c := EuclideanSpace.basisFun ι ℂ
  let N := ((A.trace.re : ℂ)⁻¹) • A
  let D := (densityOperator ρ).toLinearMap
  have hD : D = Matrix.toLin c.toBasis c.toBasis N := normalizedPSDState_densityOperator A hA hw
  obtain ⟨b, p, hp, h₁, hr⟩ := finiteSpectral ρ
  have hdiag : LinearMap.toMatrix b.toBasis b.toBasis D = Matrix.diagonal (fun i => (p i : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr (densityOperator ρ (b j)) i = _
    rw [densityOperator_apply_of_spectral_read ρ b p hr, b.coe_toBasis_repr_apply,
      b.repr_apply_apply, inner_smul_right, b.inner_eq_ite, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h]
  let I := {i // (p i : ℂ) ≠ 0}
  have hcard : Fintype.card I = A.rank := by
    calc
      _ = (Matrix.diagonal (fun i => (p i : ℂ))).rank := (Matrix.rank_diagonal _).symm
      _ = Module.finrank ℂ (LinearMap.range D) := by
        rw [← hdiag, Matrix.rank_eq_finrank_range_toLin _ b.toBasis b.toBasis, Matrix.toLin_toMatrix]
      _ = N.rank := by rw [hD, ← Matrix.rank_eq_finrank_range_toLin N c.toBasis c.toBasis]
      _ = A.rank := Matrix.rank_smul_of_mem_nonZeroDivisors A
        (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne')))
  have hsum (f : ℝ → ℝ) (hf : f 0 = 0) : (∑ i : I, f (p i.val)) = ∑ i, f (p i) := by
    rw [← Finset.subtype_univ (fun i => (p i : ℂ) ≠ 0),
      Finset.sum_subtype_eq_sum_filter (fun i => f (p i))]
    apply Finset.sum_filter_of_ne
    intro i _ hi
    contrapose! hi
    have hz : p i = 0 := Complex.ofReal_eq_zero.mp hi
    rw [hz, hf]
  have hmass : ∑ i : I, p i.val = 1 := (hsum id rfl).trans h₁
  let : Nonempty I := by
    by_contra! h
    let : IsEmpty I := h
    simp at hmass
  rw [show entropy (normalizedPSDState A hA hw) = entropy ρ from rfl,
    entropyRead_unique (finiteEntropy ρ) (entropy_spectral ρ b p hp h₁ hr),
    ← hsum entropyWeight (by simp [entropyWeight]), ← hcard]
  exact entropy_le_log_card (fun i : I => p i.val) (fun i => hp i.val) hmass

/-- For a rectangular Gram of positive weight, either carrier bounds the
entropy of the normalized column reduction. -/
theorem entropy_normalizedGram_le_log_cards {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (V : Matrix κ ι ℂ) (hw : 0 < (Vᴴ * V).trace.re) :
    let G := Vᴴ * V
    let ρ := normalizedPSDState G (Matrix.posSemidef_conjTranspose_mul_self V) hw
    entropy ρ ≤ min (Real.log (Fintype.card ι)) (Real.log (Fintype.card κ)) := by
  intro G ρ
  have hG := Matrix.posSemidef_conjTranspose_mul_self V
  have hpos : 0 < G.rank := by
    rw [hG.isHermitian.rank_eq_card_non_zero_eigs]
    apply Fintype.card_pos_iff.mpr
    by_contra! h
    have he : hG.isHermitian.eigenvalues = 0 := funext fun i =>
      by_contradiction fun hi => h.false ⟨i, hi⟩
    have hz := hG.isHermitian.eigenvalues_eq_zero_iff.mp he
    simp [hz] at hw
  have hlo := entropy_normalizedPSD_le_log_rank G hG hw
  refine hlo.trans (le_min (Real.log_le_log (Nat.cast_pos.mpr hpos) ?_)
    (Real.log_le_log (Nat.cast_pos.mpr hpos) ?_))
  · exact_mod_cast G.rank_le_card_width
  · exact_mod_cast (Matrix.rank_mul_le_left Vᴴ V).trans (Vᴴ.rank_le_card_width)

/-- A Frobenius purity price for a rectangular bin implies the weight-corrected
lower score. The factor of two accounts for the two terms in the purity price. -/
theorem entropy_normalizedGram_bin_lower {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (V : Matrix κ ι ℂ) (hw : 0 < (Vᴴ * V).trace.re)
    (x D B : ℝ) (hD : 0 < D) (hB : 0 < B)
    (hprice : ‖Vᴴ * V‖ ^ 2 ≤ B * (Real.exp (-x) + D⁻¹)) :
    let G := Vᴴ * V
    let w := G.trace.re
    let ρ := normalizedPSDState G (Matrix.posSemidef_conjTranspose_mul_self V) hw
    min x (Real.log D) + 2 * Real.log w - Real.log B - Real.log 2 ≤ entropy ρ := by
  intro G w ρ
  let y := min x (Real.log D)
  have hw' : 0 < w := hw
  have h₁ : Real.exp (-x) ≤ Real.exp (-y) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
  have h₂ : D⁻¹ ≤ Real.exp (-y) := by
    rw [← Real.exp_log hD, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have hpos : 0 < ‖G‖ ^ 2 / w ^ 2 := by
    rw [← normalizedPSDState_purity G hG hw]
    exact (stateEntropy_ge_negLog_purity ρ).1
  have hnorm : ‖G‖ ^ 2 / w ^ 2 ≤ B * 2 * Real.exp (-y) / w ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg w)
    calc
      _ ≤ B * (Real.exp (-x) + D⁻¹) := hprice
      _ ≤ B * (Real.exp (-y) + Real.exp (-y)) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hB.le
      _ = _ := by ring
  have hlog := Real.log_le_log hpos hnorm
  rw [Real.log_div (show B * 2 * Real.exp (-y) ≠ 0 by positivity) (pow_ne_zero 2 hw'.ne'),
    Real.log_mul (show B * 2 ≠ 0 by positivity) (Real.exp_pos (-y)).ne',
    Real.log_mul hB.ne' (by norm_num), Real.log_exp, Real.log_pow] at hlog
  have he := normalizedPSDState_entropy_lower G hG hw
  change -Real.log (‖G‖ ^ 2 / w ^ 2) ≤ entropy ρ at he
  change y + 2 * Real.log w - Real.log B - Real.log 2 ≤ entropy ρ
  linarith

/-- The per-bin score is a lower bound together with both carrier-size upper bounds. -/
theorem entropy_normalizedGram_bin_bounds {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (V : Matrix κ ι ℂ) (hw : 0 < (Vᴴ * V).trace.re)
    (x D B : ℝ) (hD : 0 < D) (hB : 0 < B)
    (hprice : ‖Vᴴ * V‖ ^ 2 ≤ B * (Real.exp (-x) + D⁻¹)) :
    let G := Vᴴ * V
    let w := G.trace.re
    let ρ := normalizedPSDState G (Matrix.posSemidef_conjTranspose_mul_self V) hw
    (min x (Real.log D) + 2 * Real.log w - Real.log B - Real.log 2 ≤ entropy ρ) ∧
    entropy ρ ≤ min (Real.log (Fintype.card ι)) (Real.log (Fintype.card κ)) :=
  ⟨entropy_normalizedGram_bin_lower V hw x D B hD hB hprice,
    entropy_normalizedGram_le_log_cards V hw⟩

section Binned

variable {κ ι : Type} [Fintype κ] {m : ℕ}

/-- Keep the columns belonging to a single label and set the others to zero. -/
def gramBinColumn (label : ι → Fin m) (k : Fin m) (V : Matrix κ ι ℂ) : Matrix κ ι ℂ :=
  Matrix.of fun a i => if label i = k then V a i else 0

theorem gramBinColumn_gram_apply (label : ι → Fin m) (k : Fin m)
    (V : Matrix κ ι ℂ) (i j : ι) :
    ((gramBinColumn label k V)ᴴ * gramBinColumn label k V) i j =
      if label i = k ∧ label j = k then (Vᴴ * V) i j else 0 := by
  by_cases hi : label i = k <;> by_cases hj : label j = k <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, gramBinColumn, hi, hj]

/-- The sum of the individual bin Grams is exactly the pinched full Gram. -/
theorem gramBinColumn_gram_sum (label : ι → Fin m) (V : Matrix κ ι ℂ) :
    (∑ k, (gramBinColumn label k V)ᴴ * gramBinColumn label k V) = pinchMatrix label (Vᴴ * V) := by
  ext i j
  simp only [Matrix.sum_apply, gramBinColumn_gram_apply, pinchMatrix, Matrix.of_apply]
  by_cases h : label i = label j
  · simp [← h]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => h (hk.1.trans hk.2.symm)

variable [Fintype ι]

/-- The rank of a bin Gram is at most the number of columns actually in that bin. -/
theorem gramBinColumn_gram_rank_le_card (label : ι → Fin m) (k : Fin m) (V : Matrix κ ι ℂ) :
    ((gramBinColumn label k V)ᴴ * gramBinColumn label k V).rank ≤
      (Finset.univ.filter fun i => label i = k).card := by
  apply Matrix.rank_le_card_of_support_subset
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  by_contra h
  apply hi
  funext j
  simp [Matrix.row, gramBinColumn_gram_apply, h]

/-- The bin weight as a fraction of the total squared column mass. -/
def gramBinProbability (label : ι → Fin m) (k : Fin m) (V : Matrix κ ι ℂ) : ℝ :=
  ((gramBinColumn label k V)ᴴ * gramBinColumn label k V).trace.re / (Vᴴ * V).trace.re

variable [DecidableEq ι]

/-- A positive-weight bin is represented by its normalized Gram. The choice
of state at a zero-weight bin has no effect on the weighted entropy. -/
def gramBinState (label : ι → Fin m) (k : Fin m) (V : Matrix κ ι ℂ)
    (hw : 0 < (Vᴴ * V).trace.re) : State (Register ι) :=
  if hk : 0 < ((gramBinColumn label k V)ᴴ * gramBinColumn label k V).trace.re then
    normalizedPSDState _ (Matrix.posSemidef_conjTranspose_mul_self (gramBinColumn label k V)) hk
  else normalizedPSDState _ (Matrix.posSemidef_conjTranspose_mul_self V) hw

private theorem normalizedPSDState_gramBin_entry (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hw : 0 < A.trace.re) (i j : ι) :
    ⟪ket i, densityOperator (normalizedPSDState A hA hw) (ket j)⟫_ℂ =
      (A.trace.re : ℂ)⁻¹ * A i j := by
  let b := EuclideanSpace.basisFun ι ℂ
  let N := ((A.trace.re : ℂ)⁻¹) • A
  change ⟪b i, (densityOperator (normalizedPSDState A hA hw)).toLinearMap (b j)⟫_ℂ = _
  rw [normalizedPSDState_densityOperator]
  change ⟪b i, Matrix.toLin b.toBasis b.toBasis N (b j)⟫_ℂ = _
  rw [← b.repr_apply_apply, ← b.coe_toBasis_repr_apply]
  change b.toBasis.repr (Matrix.toLin b.toBasis b.toBasis N (b.toBasis j)) i = _
  rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]
  rfl

/-- The full normalized Gram entropy lies between the mean bin entropy less
the pinching cost and the mean bin entropy plus the entropy of the bin labels.
The bin weights are the actual trace fractions, including zero-weight bins. -/
theorem entropy_normalizedGram_binned (hm : 0 < m) (label : ι → Fin m) (V : Matrix κ ι ℂ)
    (hw : 0 < (Vᴴ * V).trace.re) :
    let ρ := normalizedPSDState _ (Matrix.posSemidef_conjTranspose_mul_self V) hw
    let mean := ∑ k, gramBinProbability label k V * entropy (gramBinState label k V hw)
    mean - Real.log m ≤ entropy ρ ∧
      entropy ρ ≤ mean + ∑ k, entropyWeight (gramBinProbability label k V) := by
  intro ρ mean
  let G := Vᴴ * V
  let Gk (k : Fin m) := (gramBinColumn label k V)ᴴ * gramBinColumn label k V
  let p (k : Fin m) := gramBinProbability label k V
  let σ (k : Fin m) := gramBinState label k V hw
  let w := G.trace.re
  have hw' : 0 < w := hw
  have hGk (k : Fin m) : (Gk k).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have htr (k : Fin m) := Complex.nonneg_iff.mp (hGk k).trace_nonneg
  have hp (k : Fin m) : 0 ≤ p k := div_nonneg (htr k).1 hw'.le
  have hsum : ∑ k, Gk k = pinchMatrix label G := gramBinColumn_gram_sum label V
  have hmass : ∑ k, (Gk k).trace.re = w := by
    change _ = G.trace.re
    rw [← Complex.re_sum, ← Matrix.trace_sum, hsum, pinchMatrix_trace]
  have hp₁ : ∑ k, p k = 1 := by
    change (∑ k, (Gk k).trace.re / w) = 1
    rw [← Finset.sum_div, hmass, div_self hw'.ne']
  obtain ⟨τ, hτ, hlo, hhi⟩ := finite_mixture Finset.univ σ p (fun k _ => hp k) hp₁
  have hentry (k : Fin m) (i j : ι) :
      (p k : ℂ) * ⟪ket i, densityOperator (σ k) (ket j)⟫_ℂ =
        (w : ℂ)⁻¹ * Gk k i j := by
    by_cases hk : 0 < (Gk k).trace.re
    · have hσk : σ k = normalizedPSDState (Gk k) (hGk k) hk := dite_eq_left hk
      rw [hσk, normalizedPSDState_gramBin_entry]
      change (((Gk k).trace.re / w : ℝ) : ℂ) * _ = _
      rw [Complex.ofReal_div, div_eq_mul_inv]
      have hn : ((Gk k).trace.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
      calc
        _ = ((Gk k).trace.re * ((Gk k).trace.re : ℂ)⁻¹) * ((w : ℂ)⁻¹ * Gk k i j) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]
    · have hz : (Gk k).trace.re = 0 := le_antisymm (le_of_not_gt hk) (htr k).1
      have htrace : (Gk k).trace = 0 := Complex.ext hz (htr k).2.symm
      have hzero : Gk k = 0 := (hGk k).trace_eq_zero_iff.mp htrace
      change (((Gk k).trace.re / w : ℝ) : ℂ) * _ = _
      rw [hz, zero_div, Complex.ofReal_zero, zero_mul, hzero, Matrix.zero_apply, mul_zero]
  have ht (i j : ι) : ⟪ket i, densityOperator τ (ket j)⟫_ℂ =
      if label i = label j then ⟪ket i, densityOperator ρ (ket j)⟫_ℂ else 0 := by
    rw [densityOperator_entry, hτ]
    calc
      _ = ∑ k, (w : ℂ)⁻¹ * Gk k i j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← densityOperator_entry (σ k) (ket j) (ket i)]
        exact hentry k i j
      _ = _ := by
        rw [← Finset.mul_sum, ← Matrix.sum_apply, hsum]
        change (w : ℂ)⁻¹ * pinchMatrix label G i j =
          if label i = label j then ⟪ket i, densityOperator (normalizedPSDState G _ hw) (ket j)⟫_ℂ else 0
        rw [normalizedPSDState_gramBin_entry]
        by_cases h : label i = label j <;> simp [pinchMatrix, h, w]
  obtain ⟨hinc, hcost⟩ := entropy_pinching (H := Register ι) (EuclideanSpace.basisFun ι ℂ)
    hm label ρ τ ht
  change mean ≤ entropy τ at hlo
  change entropy τ ≤ mean + ∑ k, entropyWeight (p k) at hhi
  exact ⟨by linarith, (sub_nonneg.mp hinc).trans hhi⟩

end Binned


end QG.Scalar.Records
