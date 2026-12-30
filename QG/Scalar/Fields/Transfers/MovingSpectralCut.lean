import QG.Boson.Removal.Transfer
import QG.Spectral.Calculus
import QG.Spectral.Cuts

/-! Sharp compressions of the shifted spectral weight and a quantitative
tail price in its first inverse graph. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

private def weightSymbol (e : ℝ) : ℂ := (1 + |e| : ℝ)

private theorem weightSymbol_meas : Measurable weightSymbol := by
  unfold weightSymbol
  fun_prop

private theorem weightSymbol_norm (e : ℝ) : ‖weightSymbol e‖ = 1 + |e| := by
  exact Complex.norm_real _ |>.trans (abs_of_nonneg (by positivity))

private def inverseSymbol (m : ℕ) (e : ℝ) : ℂ := ((1 + |e|) ^ (-(m : ℝ)) : ℝ)

private theorem inverseSymbol_bb (m : ℕ) : IsBoundedBorel (inverseSymbol m) := by
  refine ⟨?_, 1, ?_⟩
  · unfold inverseSymbol
    fun_prop
  · intro e
    rw [inverseSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + |e|) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr (Nat.cast_nonneg m))

private theorem inverseSymbol_one (e : ℝ) : inverseSymbol 1 e = (((1 + |e|)⁻¹ : ℝ) : ℂ) := by
  simp [inverseSymbol, Real.rpow_neg (by positivity : 0 ≤ 1 + |e|)]

/-- The spectral projection onto `1 + |e| ≤ n`. -/
def movingCutProjection (E : Spectrum H) (n : ℕ) : Op H :=
  E.P (band weightSymbol n)

/-- The bounded restriction of the first graph weight to the cut. -/
def movingCutWeight (E : Spectrum H) (n : ℕ) : Op H :=
  E.bounded (cut weightSymbol n)

theorem movingCutProjection_star (E : Spectrum H) (n : ℕ) :
    IsStarProjection (movingCutProjection E n) := by
  let h := bandMeas weightSymbol_meas n
  refine ⟨?_, E.symm _ h⟩
  change E.P (band weightSymbol n) * E.P (band weightSymbol n) = E.P (band weightSymbol n)
  rw [← E.inter _ _ h h, inter_self]

theorem movingCutWeight_self (E : Spectrum H) (n : ℕ) :
    IsSelfAdjoint (movingCutWeight E n) := by
  change (E.bounded (cut weightSymbol n)).adjoint = E.bounded (cut weightSymbol n)
  rw [boundedAdj _ (cutBB weightSymbol_meas n)]
  congr 1
  funext e
  change star (cut weightSymbol n e) = cut weightSymbol n e
  by_cases he : e ∈ band weightSymbol n
  · simp [cut, he, weightSymbol]
  · simp [cut, he]

theorem movingCutProjection_commute (E : Spectrum H) (m n : ℕ) :
    Commute (movingCutProjection E n) (Removal.graphInverse E m) := by
  unfold movingCutProjection
  rw [← boundedInd _ (bandMeas weightSymbol_meas n)]
  change Commute (E.bounded _) (E.bounded (inverseSymbol m))
  apply ContinuousLinearMap.ext
  intro v
  simpa only [mul_apply_eq_comp, ← boundedMul _ (indBB (bandMeas weightSymbol_meas n))
    (inverseSymbol_bb m), ← boundedMul _ (inverseSymbol_bb m)
    (indBB (bandMeas weightSymbol_meas n))] using
    congrArg (fun f => E.bounded f v) (mul_comm (ind (band weightSymbol n)) (inverseSymbol m))

theorem movingCutWeight_commute (E : Spectrum H) (m n : ℕ) :
    Commute (movingCutWeight E n) (Removal.graphInverse E m) := by
  change Commute (E.bounded (cut weightSymbol n)) (E.bounded (inverseSymbol m))
  apply ContinuousLinearMap.ext
  intro v
  simpa only [mul_apply_eq_comp, ← boundedMul _ (cutBB weightSymbol_meas n) (inverseSymbol_bb m),
    ← boundedMul _ (inverseSymbol_bb m) (cutBB weightSymbol_meas n)] using
    congrArg (fun f => E.bounded f v) (mul_comm (cut weightSymbol n) (inverseSymbol m))

theorem movingCutWeight_cancel (E : Spectrum H) (n : ℕ) :
    Removal.graphInverse E 1 * movingCutWeight E n = movingCutProjection E n := by
  unfold movingCutProjection
  rw [← boundedInd _ (bandMeas weightSymbol_meas n)]
  apply ContinuousLinearMap.ext
  intro v
  change E.bounded (inverseSymbol 1) (E.bounded (cut weightSymbol n) v) = _
  rw [boundedMul _ (inverseSymbol_bb 1) (cutBB weightSymbol_meas n)]
  congr 2
  funext e
  rw [Pi.mul_apply, inverseSymbol_one]
  by_cases he : e ∈ band weightSymbol n
  · have h : (1 + |e| : ℝ) ≠ 0 := by positivity
    simp only [cut, ind, indicator_of_mem he, Pi.one_apply, weightSymbol]
    exact_mod_cast inv_mul_cancel₀ h
  · simp [cut, ind, he]

/-- The discarded part of the inverse first weight has norm at most `1/n`.
The zero index is omitted since the cut there is identically zero. -/
theorem movingCutProjection_tail (E : Spectrum H) {n : ℕ} (hn : 0 < n) :
    ‖(1 - movingCutProjection E n) * Removal.graphInverse E 1‖ ≤ (n : ℝ)⁻¹ := by
  let s := band weightSymbol n
  have hs := bandMeas weightSymbol_meas n
  have hP : 1 - movingCutProjection E n = E.P sᶜ := by
    change 1 - E.P s = E.P sᶜ
    rw [sub_eq_iff_eq_add]
    apply ContinuousLinearMap.ext
    intro v
    have h := graphAdd (indBB hs.compl).1 (indBB hs).1
      (graphBounded E (indBB hs.compl) v) (graphBounded E (indBB hs) v)
    have hi : ind sᶜ + ind s = 1 := by
      funext e
      by_cases he : e ∈ s <;> simp [ind, he]
    rw [hi, boundedInd _ hs.compl, boundedInd _ hs] at h
    exact graphUnique (graphOne E v) h
  rw [hP, ← boundedInd _ hs.compl]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : E.bounded (ind sᶜ) * Removal.graphInverse E 1 =
      E.bounded (ind sᶜ * inverseSymbol 1) := by
    ext v
    exact boundedMul _ (indBB hs.compl) (inverseSymbol_bb 1) v
  rw [heq]
  refine boundedNorm E (bbMul (indBB hs.compl) (inverseSymbol_bb 1)) (by positivity) fun e => ?_
  rw [Pi.mul_apply, inverseSymbol_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 1 + |e|))]
  by_cases he : e ∈ s
  · rw [ind, indicator_of_notMem (show e ∉ sᶜ from fun hc => hc he), norm_zero, zero_mul]
    positivity
  · have hlt : (n : ℝ) < 1 + |e| := by
      have h : ¬ ‖weightSymbol e‖ ≤ (n : ℝ) := he
      rw [weightSymbol_norm] at h
      exact lt_of_not_ge h
    rw [ind, indicator_of_mem (show e ∈ sᶜ from he), Pi.one_apply, norm_one, one_mul]
    exact inv_anti₀ hp hlt.le

end QG.Scalar.Fields
