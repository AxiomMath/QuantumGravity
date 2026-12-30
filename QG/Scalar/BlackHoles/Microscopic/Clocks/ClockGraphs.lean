import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockBlocks
import QG.Scalar.BlackHoles.Microscopic.Clocks.PlacementGraphs

/-! Both clock directions preserve the same fixed graph orders on the
shared ordinary-price bands. -/

noncomputable section

open ContinuousLinearMap Set MeasureTheory QG.ScalarModel
open scoped Classical

namespace QG.Scalar.Microscopic.ClockBlocks

/-- Bands with a fixed lower and upper multiple of their dyadic scale
have uniformly bounded membership multiplicity. -/
theorem dyadicBandMultiplicity (l u : ℕ → ℝ) {a b : ℝ} {L : ℕ}
    (ha : 0 < a) (hb : b < a * (2 : ℝ) ^ L)
    (hlo : ∀ i, a * (2 : ℝ) ^ i ≤ l i) (hhi : ∀ i, u i ≤ b * (2 : ℝ) ^ i) :
    BandMultiplicity (fun i => Icc (l i) (u i)) L := by
  intro s e
  simp only [Set.indicator]
  rw [← Finset.sum_filter]
  let t := s.filter fun i => e ∈ Icc (l i) (u i)
  change (∑ _ ∈ t, (1 : ℝ)) ≤ (L : ℝ)
  rw [Finset.sum_const, nsmul_one]
  exact_mod_cast (show t.card ≤ L from by
    by_cases h : t.Nonempty
    · let i := t.min' h
      have hi := (Finset.mem_filter.mp (t.min'_mem h)).2
      have hsub : t ⊆ Finset.Ico i (i + L) := by
        intro j hj
        rw [Finset.mem_Ico]
        refine ⟨t.min'_le j hj, ?_⟩
        by_contra! hj'
        have he : e ≤ b * (2 : ℝ) ^ i := hi.2.trans (hhi i)
        have he' : a * (2 : ℝ) ^ j ≤ e := (hlo j).trans (Finset.mem_filter.mp hj).2.1
        have hlt : b * (2 : ℝ) ^ i < a * (2 : ℝ) ^ j := calc
          _ < (a * (2 : ℝ) ^ L) * (2 : ℝ) ^ i :=
            mul_lt_mul_of_pos_right hb (by positivity)
          _ = a * (2 : ℝ) ^ (i + L) := by rw [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) hj') ha.le
        exact (not_lt_of_ge (he'.trans he)) hlt
      exact (Finset.card_le_card hsub).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp)

variable {H : Hilbert} {ι : Type} (A : ClockBlocks H ι) (E : Spectrum H)
  (l u : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hlu : ∀ i, l i ≤ u i)
  (hs : ∀ i v, E.P (Icc (l i) (u i)) ((A.block i).activeProjection v) =
    (A.block i).activeProjection v)
  {M : ℝ} (hM : BandMultiplicity (fun i => Icc (l i) (u i)) M)

/-- The graph-localized correction on the full two-copy clock range. -/
private def bands (U : Unitary H H)
    (hU : ∀ v, (∀ i, (A.block i).activeProjection v = 0) → U v = v)
    (hp : ∀ i v, (A.block i).activeProjection (U ((A.block i).activeProjection v)) =
      U ((A.block i).activeProjection v)) : PlacementBands E U ι where
  term i := (unitaryOp U - 1) * (A.block i).activeProjection
  inputLow := l
  inputHigh := u
  outputLow := l
  outputHigh := u
  inputNonnegative := hl
  outputNonnegative := hl
  outputOrdered := hlu
  input i v := by
    let P := (A.block i).activeProjection
    let T := E.P (Icc (l i) (u i))
    have hTP : T * P = P := ContinuousLinearMap.ext (hs i)
    have hPT : P * T = P := by
      have hP : IsSelfAdjoint P := (A.block i).activeProjection_project.isSelfAdjoint
      have hT : IsSelfAdjoint T := E.symm _ measurableSet_Icc
      simpa only [star_mul, hP.star_eq, hT.star_eq] using congrArg star hTP
    change U (P (T v)) - P (T v) = U (P v) - P v
    rw [show P (T v) = P v from DFunLike.congr_fun hPT v]
  output i v := by
    let P := (A.block i).activeProjection
    let T := E.P (Icc (l i) (u i))
    change T (U (P v) - P v) = U (P v) - P v
    rw [map_sub, hs, ← hp i v, hs, hp]
  strongSum v := A.correctionSum U hU v
  normBound := 2
  normBound_nonnegative := by norm_num
  localNorm i v := by
    let P := (A.block i).activeProjection
    change ‖U (P v) - P v‖ ≤ 2 * ‖v‖
    have hP : ‖P‖ ≤ 1 := (A.block i).activeProjection_project.norm_le
    have hv := (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    calc
      _ ≤ ‖U (P v)‖ + ‖P v‖ := norm_sub_le ..
      _ = ‖P v‖ + ‖P v‖ := by rw [U.norm_map]
      _ ≤ _ := by linarith
  inputBound := M
  inputBound_nonnegative := by simpa using hM ∅ (0 : ℝ)
  inputSquares := bandAnalysis E _ (fun _ => measurableSet_Icc) hM
  outputBound := M
  outputBound_nonnegative := by simpa using hM ∅ (0 : ℝ)
  outputSquares := bandSynthesis E _ (fun _ => measurableSet_Icc) hM

include hl hlu hs hM in
/-- Same-order graph estimates hold for the rotation and its inverse when
the whole original and installed clock blocks share comparable bands. -/
theorem graphControls (hE : E.nonnegative) {W : ℝ} (hW : 0 < W)
    (hcompare : ∀ i, 1 + u i ≤ W * (1 + l i)) :
    GraphControl E A.unitary ∧ GraphControl E A.unitary.symm := by
  have inside (i : ι) (v : H.E) : A.unitary ((A.block i).activeProjection v) =
      (A.block i).unitary ((A.block i).activeProjection v) :=
    A.unitary_block i ⟨v, rfl⟩
  have inside' (i : ι) (v : H.E) : A.unitary.symm ((A.block i).activeProjection v) =
      (A.block i).unitary.symm ((A.block i).activeProjection v) :=
    A.inverse_block i ⟨v, rfl⟩
  let D := A.bands E l u hl hlu hs hM A.unitary
    (fun v h => A.unitary_rest v (fun i => ((A.block i).active_zero_iff v).mp (h i)))
    (fun i v => by
      rw [inside, (A.block i).unitary_apply]
      exact (A.block i).active_operator v ((A.block i).image.adjoint v))
  let D' := A.bands E l u hl hlu hs hM A.unitary.symm
    (fun v h => A.inverse_rest v (fun i => ((A.block i).active_zero_iff v).mp (h i)))
    (fun i v => by
      rw [inside', (A.block i).unitary_symm_apply]
      exact (A.block i).reverse.active_operator v ((A.block i).image.adjoint v))
  constructor
  · apply D.graphControl hE hW (k := 1) le_rfl
    intro i
    change 1 + u i ≤ W * (1 + l i) ^ (1 : ℝ)
    simpa only [Real.rpow_one] using hcompare i
  · apply D'.graphControl hE hW (k := 1) le_rfl
    intro i
    change 1 + u i ≤ W * (1 + l i) ^ (1 : ℝ)
    simpa only [Real.rpow_one] using hcompare i

end QG.Scalar.Microscopic.ClockBlocks
