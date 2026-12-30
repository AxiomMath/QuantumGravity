import QG.Scalar.Dynamics.Einstein.Fluctuations.HighTaylor
import QG.Scalar.Fields.Probes.Moments.ResponseGraphCore

/-! Closing the repeated and mixed Stone columns on the full incident graph. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open private cauchy_of_bound from QG.Spectral.Core

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c}

private theorem response_first_of_squareGraph {H : Hilbert} (G : Spectrum H) {u y : H.E}
    (h : Graph (G.mult (freq * freq)) u y) :
    ∃ z, Graph G.operator u z ∧ ‖z‖ ≤ ‖y‖ + ‖u‖ := by
  have hShift := graphAdd (freqMeas.mul freqMeas) bbOne.1 h (graphOne G u)
  have hScalar : ∀ᵐ t ∂G.law u, ‖freq t‖ ≤ 1 * ‖(freq * freq + (1 : ℝ → ℂ)) t‖ := by
    apply ae_of_all
    intro t
    change ‖(t : ℂ)‖ ≤ 1 * ‖(t : ℂ) * (t : ℂ) + 1‖
    rw [← Complex.ofReal_mul t t, ← Complex.ofReal_one, ← Complex.ofReal_add]
    simp only [one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (mul_self_nonneg t) zero_le_one)]
    nlinarith only [sq_abs t, sq_nonneg (|t| - 1/2)]
  obtain ⟨z, hz, hzN⟩ := graphOfDomination freqMeas ((freqMeas.mul freqMeas).add bbOne.1)
    hShift zero_le_one hScalar
  exact ⟨z, hz, (by simpa only [one_mul] using hzN : ‖z‖ ≤ ‖y+u‖).trans (norm_add_le _ _)⟩

private theorem response_insertions_limit (w : Field x) (letters : List (ResponseLetter x))
    {C : ℝ} (hC : 0 ≤ C) {u y : ℕ → x.H.E} {v z : x.H.E}
    (hu : Tendsto u atTop (𝓝 v)) (hy : Tendsto y atTop (𝓝 z))
    (hInsert : ∀ n, ResponseWordInsertionBound w (u n) (C * ‖y n‖) letters)
    (hDiff : ∀ n m, ResponseWordInsertionBound w (u n - u m) (C * ‖y n - y m‖) letters) :
    ResponseWordInsertionBound w v (C * ‖z‖) letters := by
  induction letters with
  | nil => trivial
  | cons a rear ih =>
    refine ⟨?_, ih (fun n => (hInsert n).2) (fun n m => (hDiff n m).2)⟩
    cases a with
    | inl U => trivial
    | inr f =>
      let U := responseWordUnitary w 0 rear
      have hColumn (n : ℕ) : ∃ b, Graph (w.Φ f).operator (U (u n)) b ∧ ‖b‖ ≤ C * ‖y n‖ :=
        (hInsert n).1
      choose b hb hbN using hColumn
      have hbDiff (n m : ℕ) : ‖b n - b m‖ ≤ C * ‖y n - y m‖ := by
        obtain ⟨q, hq, hqN⟩ := (hDiff n m).1
        have h := graphSub (hb n) (hb m)
        rw [← map_sub] at h
        rwa [graphUnique h hq]
      obtain ⟨b₀, hb₀⟩ := cauchySeq_tendsto_of_complete (cauchy_of_bound hC hy.cauchySeq hbDiff)
      exact ⟨b₀, graphLimit (multClosed (w.Φ f) freqMeas)
        ((U.continuous.tendsto _).comp hu) hb₀ (Eventually.of_forall hb),
        le_of_tendsto_of_tendsto hb₀.norm (hy.norm.const_mul _) (Eventually.of_forall hbN)⟩

/-- The pair price on a submodule core of the incident graph extends to
that graph with the original constant for both kinds of column. -/
theorem response_pair_of_core (w : Field x) (letters : List (ResponseLetter x))
    {C : ℝ} (hC : 0 ≤ C) {E : Submodule ℂ x.H.E}
    (hCore : IsGraphCore (x.F.energy.power (46/15)) (E : Set x.H.E))
    (hPair : ∀ v ∈ E, ∀ y, Graph (x.F.energy.power (46/15)) v y →
      ResponsePairPrice w v (C * ‖y‖) letters)
    {v y : x.H.E} (hy : Graph (x.F.energy.power (46/15)) v y) :
    ResponsePairPrice w v (C * ‖y‖) letters := by
  intro front rear f hSplit
  let U := responseWordUnitary w 0 rear
  let G := w.Φ f
  obtain ⟨u, p, hCoreGraph, hu, hp⟩ := hCore.approximate hy
  have hColumn (n : ℕ) : ∃ z z', Graph G.operator (U (u n)) z ∧ Graph G.operator z z' ∧
      ‖z'‖ ≤ C * ‖p n‖ ∧ ResponseWordInsertionBound w z (C * ‖p n‖) front :=
    hPair _ (hCoreGraph n).1 _ (hCoreGraph n).2 front rear f hSplit
  choose z z' hz hz' hzN hInsert using hColumn
  have hDiff (n m : ℕ) : ‖z' n - z' m‖ ≤ C * ‖p n - p m‖ ∧
      ResponseWordInsertionBound w (z n - z m) (C * ‖p n - p m‖) front := by
    obtain ⟨b, b', hb, hb', hbN, hMixed⟩ := hPair _ (E.sub_mem (hCoreGraph n).1 (hCoreGraph m).1) _
      (graphSub (hCoreGraph n).2 (hCoreGraph m).2) front rear f hSplit
    have hFirst := graphSub (hz n) (hz m)
    rw [← map_sub] at hFirst
    have hbEq := graphUnique hFirst hb
    have hSecond := graphSub (hz' n) (hz' m)
    rw [hbEq] at hSecond
    rw [graphUnique hSecond hb', hbEq]
    exact ⟨hbN, hMixed⟩
  obtain ⟨q', hq'⟩ := cauchySeq_tendsto_of_complete
    (cauchy_of_bound hC hp.cauchySeq (fun n m => (hDiff n m).1))
  have hSquares (n : ℕ) : Graph (G.mult (freq * freq)) (U (u n)) (z' n) :=
    (graphProduct freqMeas freqMeas (hz n)).mp (hz' n)
  have hU := (U.continuous.tendsto v).comp hu
  have hSq := graphLimit (multClosed G (freqMeas.mul freqMeas)) hU hq' (Eventually.of_forall hSquares)
  obtain ⟨q, hq, _⟩ := response_first_of_squareGraph G hSq
  have hZ : Tendsto z atTop (𝓝 q) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun n => dist (z' n) q' + dist (U (u n)) (U v))
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · have hDiffSq := graphSub (hSquares n) hSq
      obtain ⟨b, hb, hbN⟩ := response_first_of_squareGraph G hDiffSq
      simp only [dist_eq_norm]
      rw [graphUnique (graphSub (hz n) hq) hb]
      exact hbN
    · simpa only [Function.comp_apply, zero_add] using
        ((tendsto_iff_dist_tendsto_zero.mp hq').add (tendsto_iff_dist_tendsto_zero.mp hU))
  exact ⟨q, q', hq, (graphProduct freqMeas freqMeas hq).mpr hSq,
    le_of_tendsto_of_tendsto hq'.norm (hp.norm.const_mul _) (Eventually.of_forall hzN),
    response_insertions_limit w front hC hZ hp hInsert (fun n m => (hDiff n m).2)⟩

end QG.Scalar.Fields
