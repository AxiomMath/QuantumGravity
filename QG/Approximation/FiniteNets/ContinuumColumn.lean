import QG.Approximation.FiniteNets.BoundedMark

/-! Successive columns on the continuum and the exact sequence of sample letters. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {Z : Cutoffs.Values H}
    {k n : ℕ} {K : Set Label}

def column (D : Dynamics H hbar) (x : H.E) : List ProductLetter → H.E
  | [] => x
  | l :: w => realAction (current D) D.energy l (column D x w)

theorem column_value (h : Cutoffs.Runs D Z) (w : Cutoffs.Mixed n) (z : Cutoffs.Sample n) :
    column D D.S.vacuum (w.map (sampleLetter hbar z)) = Z n w z := by
  induction w with
  | nil => exact (h.start n z).symm
  | cons m w ih =>
    rw [List.map_cons,column,ih]
    have hg := h.step n m w z
    cases m with
    | energy | gen i | dir i => exact applied_eq hg
    | heat i =>
      exact (everywhereGraph (Cutoffs.flight D (z.1 i).2.2 (z.2 i))).mp hg
    | disp i =>
      rw [sampleLetter,realAction,now,Snapshot.act_move]
      exact (everywhereGraph (D.S.act
        (.disp (Cutoffs.labelAt z i))).toLinearIsometry.toContinuousLinearMap).mp hg

theorem column_vacuum (D : Dynamics H hbar) : D.S.vacuum ∈ regularSet D.energy := by
  intro p
  let v := D.S.vacuum
  have hz : Graph D.energy.operator v ((0:ℝ) • v) := by rw [zero_smul]; exact D.zero
  refine ⟨_, (graphCongr D.energy (powerMeas (p:ℝ)) (measurable_const (a := powerSymbol p 0))
    (((eigenLaw D.energy _ _).mp hz).mono fun _ h => congrArg (powerSymbol p) h)).mpr
      (graphConst ..)⟩

def marks (K : Set Label) (j : ℕ) := {l | Accepts K l ∧ onDate j l}

def InList (K : Set Label) (j k : ℕ) (w : List ProductLetter) :=
  w.length ≤ k ∧ ∀ l ∈ w, l ∈ marks K j

def testedSet (D : Dynamics H hbar) (x : H.E) (K : Set Label) (j k : ℕ) :=
  column D x '' {w | InList K j k w}

theorem tested_mono (D : Dynamics H hbar) (x : H.E) (K : Set Label) (j k : ℕ) :
    testedSet D x K j k ⊆ testedSet D x K j (k+1) :=
  Set.image_mono fun _ hw => ⟨hw.1.trans (Nat.le_succ _),hw.2⟩

abbrev timeBall (j : ℕ) := {ζ : Cutoffs.Date | ‖ζ.val‖ ≤ j}

theorem compact_dates (j : ℕ) : IsCompact (timeBall j) := by
  have hs : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  exact hs.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall (0 : ℂ) (j:ℝ)) |>.of_isClosed_subset
      (isClosed_le continuous_subtype_val.norm continuous_const) (by
        intro z hz
        change ‖z.val‖ ≤ j at hz
        simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] using hz)

end QG.Approximation
