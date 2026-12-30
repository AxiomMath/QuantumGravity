import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedRowHilbertSum
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseCompression

/-! The initial coarse cut and its successive differences form the actual
orthogonal rows for the second trial operator. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding

variable {H : Hilbert}

private theorem reverseAbsorbs {P Q : Op H} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : Q * P = P) : P * Q = P := by
  simpa only [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using congrArg star h

private theorem coarseCuts_absorb (R : ℕ → Op H) (hR : ∀ i, IsStarProjection (R i))
    (hStep : ∀ i, R (i+1) * R i = R i) {i j : ℕ} (hij : i ≤ j) :
    R j * R i = R i := by
  induction j, hij using Nat.le_induction with
  | base => exact (hR i).isIdempotentElem.eq
  | succ j _ h =>
    rw [← h, ← mul_assoc, hStep j]

/-- The initial row is the first cut. Later rows are adjacent differences. -/
def coarseTrialRow (R : ℕ → Op H) : ℕ → Op H
  | 0 => R 0
  | i + 1 => R (i+1) - R i

private theorem coarseTrialRow_projection (R : ℕ → Op H) (hR : ∀ i, IsStarProjection (R i))
    (hStep : ∀ i, R (i+1) * R i = R i) (i : ℕ) : IsStarProjection (coarseTrialRow R i) := by
  cases i with
  | zero => exact hR 0
  | succ i =>
    change IsStarProjection (R (i+1) - R i)
    constructor
    · change (R (i+1) - R i) * (R (i+1) - R i) = R (i+1) - R i
      rw [sub_mul, mul_sub, mul_sub, (hR (i+1)).isIdempotentElem.eq, (hR i).isIdempotentElem.eq,
        hStep i, reverseAbsorbs (hR i) (hR (i+1)) (hStep i), sub_self, sub_zero]
    · exact (hR (i+1)).isSelfAdjoint.sub (hR i).isSelfAdjoint

private theorem coarseTrialRow_apart (R : ℕ → Op H) (hR : ∀ i, IsStarProjection (R i))
    (hStep : ∀ i, R (i+1) * R i = R i) :
    Pairwise (fun i j => coarseTrialRow R i * coarseTrialRow R j = 0) := by
  have hLater {i j : ℕ} (hij : i < j) : coarseTrialRow R j * coarseTrialRow R i = 0 := by
    cases j with
    | zero => omega
    | succ j =>
      have h (k : ℕ) (hk : k ≤ j) : coarseTrialRow R (j+1) * R k = 0 := by
        change (R (j+1) - R j) * R k = 0
        rw [sub_mul, coarseCuts_absorb R hR hStep (show k ≤ j+1 by omega),
          coarseCuts_absorb R hR hStep hk, sub_self]
      cases i with
      | zero => exact h 0 (Nat.zero_le _)
      | succ i =>
        change coarseTrialRow R (j+1) * (R (i+1) - R i) = 0
        rw [mul_sub, h (i+1) (by omega), h i (by omega), sub_zero]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · have hi := (coarseTrialRow_projection R hR hStep i).isSelfAdjoint.star_eq
    have hj := (coarseTrialRow_projection R hR hStep j).isSelfAdjoint.star_eq
    simpa only [star_mul, hi, hj, star_zero] using congrArg star (hLater h)
  · exact hLater h

private theorem coarseTrialRow_partial (R : ℕ → Op H) (v : H.E) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), coarseTrialRow R i v) = R n v := by
  induction n with
  | zero => simp [coarseTrialRow]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change (∑ i ∈ Finset.range (n+1), coarseTrialRow R i v) + (R (n+1) v - R n v) = R (n+1) v
    rw [ih]
    abel

private theorem coarseTrialRow_hasSum (R : ℕ → Op H) (hR : ∀ i, IsStarProjection (R i))
    (hStep : ∀ i, R (i+1) * R i = R i) (v : H.E)
    (hLim : Tendsto (fun n => R n v) atTop (𝓝 v)) :
    HasSum (fun n => coarseTrialRow R n v) v := by
  let U := coarseTrialRow R
  let G (i : ℕ) : Submodule ℂ H.E := (U i).range
  let w (i : ℕ) : G i := ⟨U i v, ⟨v, rfl⟩⟩
  have hOrtho : OrthogonalFamily ℂ (fun i => G i) (fun i => (G i).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij
    apply Submodule.isOrtho_iff_inner_eq.mpr
    rintro _ ⟨u, rfl⟩ _ ⟨z, rfl⟩
    have hUi := (coarseTrialRow_projection R hR hStep i).isSelfAdjoint.star_eq
    change (U i).adjoint = U i at hUi
    change ⟪U i u, U j z⟫_ℂ = 0
    rw [← (U i).adjoint_inner_right, hUi]
    change ⟪u, (U i * U j) z⟫_ℂ = 0
    rw [coarseTrialRow_apart R hR hStep hij, zero_apply, inner_zero_right]
  have hs : Summable (fun i => ‖w i‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ‖v‖ ^ 2) (fun i => sq_nonneg _) fun n => ?_
    rw [← hOrtho.norm_sum w]
    cases n with
    | zero => simp
    | succ n =>
      change ‖∑ i ∈ Finset.range (n+1), U i v‖ ^ 2 ≤ ‖v‖ ^ 2
      rw [coarseTrialRow_partial R v n]
      have hn := (R n).le_of_opNorm_le ((hR n).norm_le _) v
      simp only [one_mul] at hn
      exact pow_le_pow_left₀ (norm_nonneg _) hn _
  have hSum : Summable (fun i => U i v) := (hOrtho.summable_iff_norm_sq_summable w).mpr hs
  have hNat := hSum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hVal : Tendsto (fun n => R n v) atTop (𝓝 (∑' n, U n v)) := by
    refine hNat.congr fun n => ?_
    exact coarseTrialRow_partial R v n
  have hEq := tendsto_nhds_unique hVal hLim
  have h := hSum.hasSum
  rw [hEq] at h
  exact h

/-- Adjacent differences of strongly exhaustive nested projections form
the orthogonal Hilbert sum of their actual ranges. -/
def coarseTrialRows (R : ℕ → Op H) (hR : ∀ i, IsStarProjection (R i))
    (hStep : ∀ i, R (i+1) * R i = R i) (hLim : ∀ v, Tendsto (fun n => R n v) atTop (𝓝 v)) :
    FixedRowHilbertSum H where
  fixed := 1
  row := coarseTrialRow R
  fixedProjection := IsStarProjection.one _
  rowProjection := coarseTrialRow_projection R hR hStep
  apart := coarseTrialRow_apart R hR hStep
  rowFixed _ := mul_one _
  rowSum v := coarseTrialRow_hasSum R hR hStep v (hLim v)

/-- Any operator commuting with the nested cuts preserves their rows. -/
theorem coarseTrialRows_commute (R : ℕ → Op H) (hR : ∀ i, IsStarProjection (R i))
    (hStep : ∀ i, R (i+1) * R i = R i) (hLim : ∀ v, Tendsto (fun n => R n v) atTop (𝓝 v))
    (Q : Op H) (hQ : ∀ i, Commute (R i) Q) (i : Option ℕ) :
    Commute ((coarseTrialRows R hR hStep hLim).projection i) Q := by
  cases i with
  | none =>
    change Commute (1 - 1) Q
    rw [sub_self]
    exact Commute.zero_left _
  | some j =>
    cases j with
    | zero => exact hQ 0
    | succ j => exact (hQ (j+1)).sub_left (hQ j)

/-- The lower free-energy bands lying in the rounded cuts suffice for strong
exhaustion as the coarse endpoints tend to infinity. -/
theorem coarseTrialCuts_exhaust (A : Spectrum H) (d : ℕ → ℝ)
    (hd : Tendsto d atTop atTop) (R : ℕ → Op H) (hR : ∀ i, IsStarProjection (R i))
    (hL : ∀ i, R i * A.P (Iio (d i / 2)) = A.P (Iio (d i / 2))) (v : H.E) :
    Tendsto (fun i => R i v) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp (bandLimit A freqMeas v)) ε hε).exists
  let B := A.P (band freq n)
  have hB (i : ℕ) (hi : 2 * ((n : ℝ) + 1) ≤ d i) : R i * B = B := by
    have hsub : band freq n ⊆ Iio (d i / 2) := by
      intro e he
      have heb : |e| ≤ (n : ℝ) := by
        simpa only [band, freq, Complex.norm_real, Real.norm_eq_abs, mem_ofPred_eq] using he
      exact lt_of_le_of_lt ((le_abs_self _).trans heb) (by linarith)
    have hcut : A.P (Iio (d i / 2)) * B = B := by
      change A.P (Iio (d i / 2)) * A.P (band freq n) = A.P (band freq n)
      rw [← A.inter _ _ measurableSet_Iio (bandMeas freqMeas n), inter_eq_right.mpr hsub]
    calc
      R i * B = R i * (A.P (Iio (d i / 2)) * B) := by rw [hcut]
      _ = B := by rw [← mul_assoc, hL i, hcut]
  filter_upwards [hd.eventually (eventually_ge_atTop (2 * ((n : ℝ) + 1)))] with i hi
  have hAB : R i (B v) = B v := DFunLike.congr_fun (hB i hi) v
  have hEq : (1 - R i : Op H) (B v - v) = R i v - v := by
    change (B v - v) - R i (B v - v) = _
    rw [map_sub, hAB]
    abel
  rw [dist_eq_norm, ← hEq]
  have hb := ((1 - R i : Op H).le_of_opNorm_le ((hR i).one_sub.norm_le _) (B v - v))
  rw [one_mul, ← dist_eq_norm] at hb
  exact hb.trans_lt hn

end QG.Scalar.Scattering
