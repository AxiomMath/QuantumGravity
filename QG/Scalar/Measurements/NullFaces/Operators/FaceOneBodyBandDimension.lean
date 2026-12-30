import QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBand

/-! Positive-radius momentum bands are infinite-dimensional. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate ENNReal Function InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson

private def faceBandScalar (U : Set Space3) : Amp :=
  fun k i => if i = sc then U.indicator (fun _ => (1 : ℂ)) k else 0

private theorem faceBandScalar_zero {U : Set Space3} {k : Space3} (hk : k ∉ U) :
    faceBandScalar U k = 0 := by
  funext i
  simp [faceBandScalar, Set.indicator_of_notMem hk]

private theorem faceBandScalar_valid {U : Set Space3}
    (hMeas : MeasurableSet U) (hFin : volume U ≠ ⊤) : Amplitude (faceBandScalar U) := by
  constructor
  · intro i
    by_cases hi : i = sc
    · simp only [faceBandScalar, ite_eq_left hi]
      exact memLp_indicator_const 2 hMeas.nullMeasurableSet (1 : ℂ) (Or.inr hFin)
    · simp [faceBandScalar, hi]
  · exact Eventually.of_forall fun k => by simp [Screen, faceBandScalar, tt, sc]

private theorem faceBandScalar_ortho {U V : Set Space3} (hUV : Disjoint U V) :
    pairAmp (faceBandScalar U) (faceBandScalar V) = 0 := by
  rw [pairAmp, ← integral_zero (α := Space3) (G := ℂ)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change (∑ i, conj (faceBandScalar U k i) * faceBandScalar V k i) = 0
  by_cases hk : k ∈ U
  · rw [faceBandScalar_zero (fun h => Set.disjoint_left.mp hUV hk h)]
    simp
  · rw [faceBandScalar_zero hk]
    simp

private theorem faceBandScalar_ne_zero {U : Set Space3} (hAmp : Amplitude (faceBandScalar U))
    (hVol : 0 < volume U) : ampLp (faceBandScalar U) ≠ 0 := by
  intro h
  have hRep := frameRep_ampLp hAmp
  rw [h] at hRep
  have hz := hRep.symm.trans realFrame_rep_zero
  have hNull : ∀ᵐ k ∂volume, k ∉ U := by
    filter_upwards [hz] with k hk hU
    have hc := congrFun hk sc
    simp [faceBandScalar, Set.indicator_of_mem hU] at hc
  exact hVol.ne' (by simpa using (ae_iff.mp hNull))

/-- The full band containing a nonempty open ball has infinite complex dimension.
The scalar channel witnesses this dimension, and the Hilbert space still contains
every screened fibre component. -/
theorem faceOneBodyBand_not_finiteDimensional {S : Set Space3} {q : Space3} {r : ℝ}
    (hr : 0 < r) (hS : Metric.ball q r ⊆ S) :
    ¬ FiniteDimensional ℂ (faceOneBodyBand S) := by
  let t (n : ℕ) := r / ((n : ℝ) + 1)
  have ht : StrictAnti t := by
    intro i j hij
    apply div_lt_div_of_pos_left hr (by positivity)
    have hCast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith
  let U (n : ℕ) : Set Space3 := {k | t (n + 1) < dist k q ∧ dist k q < t n}
  have hBall (n : ℕ) : U n ⊆ Metric.ball q r := by
    intro k hk
    apply hk.2.trans_le
    simpa [t] using ht.antitone (Nat.zero_le n)
  have hOpen (n : ℕ) : IsOpen (U n) :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hVol (n : ℕ) : 0 < volume (U n) := by
    apply (hOpen n).measure_pos (volume : Measure Space3)
    let m := (t (n + 1) + t n) / 2
    have hMid := ht (Nat.lt_succ_self n)
    have hNonneg : 0 ≤ m := by dsimp [m, t]; positivity
    have hAxis : ‖axis 0‖ = 1 := by
      change ‖PiLp.single 2 (β := fun _ : Axis => ℝ) 0 1‖ = 1
      rw [PiLp.norm_single, norm_one]
    refine ⟨m • axis 0 + q, ?_⟩
    change t (n + 1) < dist (m • axis 0 + q) q ∧ dist (m • axis 0 + q) q < t n
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hNonneg, hAxis, mul_one]
    dsimp [m]
    constructor <;> linarith
  have hDisj : Pairwise (Disjoint on U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro k hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_lt_of_ge (ht.antitone (Nat.succ_le_of_lt h)))
        (hi.1.trans hj.2)
    · exact (not_lt_of_ge (ht.antitone (Nat.succ_le_of_lt h)))
        (hj.1.trans hi.2)
  have hA (n : ℕ) : Amplitude (faceBandScalar (U n)) :=
    faceBandScalar_valid (hOpen n).measurableSet ((measure_mono (hBall n)).trans_lt measure_ball_lt_top).ne
  let z (n : ℕ) : faceOneBodyBand S :=
    faceAmpOfBand _ (hA n)
      (Eventually.of_forall fun _ hk => faceBandScalar_zero (fun hk' => hk (hS (hBall n hk'))))
  have hLI : LinearIndependent ℂ z := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro n hn
      exact faceBandScalar_ne_zero (hA n) (hVol n) (congrArg Subtype.val hn)
    · intro i j hij
      change ⟪ampLp (faceBandScalar (U i)), ampLp (faceBandScalar (U j))⟫_ℂ = 0
      rw [ampLp_inner (hA i) (hA j), faceBandScalar_ortho (hDisj hij)]
  intro hFinite
  exact Module.Finite.not_linearIndependent_of_infinite z hLI

end QG.Scalar.Laboratory
