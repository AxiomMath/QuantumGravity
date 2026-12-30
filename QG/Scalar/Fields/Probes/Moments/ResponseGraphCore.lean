import QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
import QG.Spectral.Core

/-! Closing fixed-strength insertion estimates from finite incident energy cuts. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H : Hilbert} {c : Constants} {x : Realized c}

open private responseExperimentLetters_valid from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

private theorem response_band_nest (A : Spectrum H) (m n : ℕ) (hmn : m ≤ n)
    (v : H.E) : A.P (band freq n) (A.P (band freq m) v) = A.P (band freq m) v := by
  have h := A.inter (band freq n) (band freq m) (bandMeas freqMeas n) (bandMeas freqMeas m)
  have hs : band freq m ⊆ band freq n :=
    fun _ he => (show ‖freq _‖ ≤ (m : ℝ) from he).trans (Nat.cast_le.mpr hmn)
  rw [Set.inter_eq_right.mpr hs] at h
  exact (DFunLike.congr_fun h v).symm

/-- Vectors fixed by some finite projection of the incident energy. -/
def responseFiniteBands (A : Spectrum H) : Submodule ℂ H.E where
  carrier := {v | ∃ n : ℕ, A.P (band freq n) v = v}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro u v ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, ?_⟩
    have hu := response_band_nest A m (max m n) (le_max_left _ _) u
    have hv := response_band_nest A n (max m n) (le_max_right _ _) v
    rw [hm] at hu
    rw [hn] at hv
    rw [map_add, hu, hv]
  smul_mem' := by
    rintro r v ⟨n, hn⟩
    exact ⟨n, by rw [map_smul, hn]⟩

theorem responseFiniteBands_core (A : Spectrum H) (p : ℝ) :
    IsGraphCore (A.power p) (responseFiniteBands A : Set H.E) := by
  intro v z
  constructor
  · intro hg
    apply isClosed_closure.mem_of_tendsto
      ((bandLimit A freqMeas v).prodMk_nhds (bandLimit A freqMeas z))
    exact Eventually.of_forall fun n => subset_closure
      ⟨⟨n, response_band_nest A n n le_rfl v⟩, projectionGraph (bandMeas freqMeas n) (powerMeas p) hg⟩
  · exact fun h => graphMem.mpr
      (closure_minimal (t := ((A.power p).graph : Set (H.E × H.E)))
        (fun _ hp => graphMem.mp hp.2) (multClosed A (powerMeas p)) h)

/-- A uniform Stone bound on finite incident energy bands extends to
the entire incident power graph. The exact unitary suffix is applied
before the Stone generator throughout. -/
theorem responseStoneGraph_of_finiteBands (A G : Spectrum H) (U : Unitary H H) (p : ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (v z : H.E), A.P (band freq n) v = v → Graph (A.power p) v z →
      ∃ d, Graph G.operator (U v) d ∧ ‖d‖ ≤ C * ‖z‖)
    {v z : H.E} (hz : Graph (A.power p) v z) :
    ∃ d, Graph G.operator (U v) d ∧ ‖d‖ ≤ C * ‖z‖ := by
  apply extendGraphBound (responseFiniteBands_core A p) (multClosed G freqMeas) (unitaryOp U) hC ?_ hz
  rintro u ⟨n, hn⟩ y hy
  exact h n u y hn hy

private theorem responseWordInsertionBound_of_suffixes (w : Field x) (v : x.H.E)
    (letters : List (ResponseLetter x)) {C : ℝ}
    (h : ∀ (front rear : List (ResponseLetter x)) (f : Amp),
      letters = front ++ Sum.inr f :: rear →
      ∃ d, Graph (w.Φ f).operator (responseWordUnitary w 0 rear v) d ∧ ‖d‖ ≤ C) :
    ResponseWordInsertionBound w v C letters := by
  induction letters with
  | nil => trivial
  | cons a rest ih =>
    refine ⟨?_, ih ?_⟩
    · cases a with
      | inl U => trivial
      | inr f => exact h [] rest f rfl
    · intro front rear f he
      exact h (a :: front) rear f (congrArg (List.cons a) he)

/-- Uniform finite-band bounds for the true Stone insertions give the genuine
strong slope on the whole incident domain and retain its operator graph bound.
The input order 23/15 is kept in the same laboratory experiment throughout. -/
theorem responseSlope_of_finiteBandInsertions (w : Field x) (s : TestsAtMarks)
    {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (h : ∀ (front rear : List (ResponseLetter x)) (f : Amp),
      responseExperimentLetters w L s = front ++ Sum.inr f :: rear →
      ∀ (n : ℕ) (v z : x.H.E), x.F.energy.P (band freq n) v = v →
      Graph (x.F.energy.power (23 / 15)) v z →
      ∃ d, Graph (w.Φ f).operator (responseWordUnitary w 0 rear v) d ∧ ‖d‖ ≤ C * ‖z‖) :
    let D (v : x.H.E) := deriv (fun b => quantumResponse w s L b v) 0
    SlopeAt w s L D ∧ ∀ v z, Graph (x.F.energy.power (23 / 15)) v z →
      ‖D v‖ ≤ ((responseExperimentLetters w L s).length : ℝ) * (C * ‖z‖) := by
  have hDeriv (v z : x.H.E) (hz : Graph (x.F.energy.power (23 / 15)) v z) :
      ∃ d, HasDerivAt (fun b => quantumResponse w s L b v) d 0 ∧
        ‖d‖ ≤ ((responseExperimentLetters w L s).length : ℝ) * (C * ‖z‖) := by
    have hInsert : ResponseWordInsertionBound w v (C * ‖z‖) (responseExperimentLetters w L s) :=
      responseWordInsertionBound_of_suffixes w v _ fun front rear f he =>
        responseStoneGraph_of_finiteBands x.F.energy (w.Φ f) (responseWordUnitary w 0 rear)
          (23 / 15) hC (h front rear f he) hz
    simpa only [responseExperimentLetters_apply w hL] using
      responseWord_hasDerivAt_le w v (responseExperimentLetters w L s) (mul_nonneg hC (norm_nonneg _))
        (responseExperimentLetters_valid w hL s) hInsert
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨d, hd, _⟩ := hDeriv v _ (show Graph (x.F.energy.power (23 / 15)) v
      ((x.F.energy.power (23 / 15)) ⟨v, hv⟩) from ⟨hv, rfl⟩)
    simpa only [hd.deriv] using hd
  · intro v z hz
    obtain ⟨d, hd, hn⟩ := hDeriv v z hz
    simpa only [hd.deriv] using hn

end QG.Scalar.Fields
