import QG.Scalar.Measurements.Stations.Pulses.StationWaitedAxes

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags QG.Boson MeasureTheory
open scoped Classical Matrix

set_option autoImplicit false

/-- The field and every untouched port retain their coordinate laws through the listed exchanges. -/
theorem stationWaitedFold {c : Constants} {x : Realized c} {w : Field x}
    {α β ι Key Row : Type} [Fintype α] [Fintype β] {lab : Apparatus x}
    {R : Columns lab.equipment (StationNumberLabel ι Key)}
    {L : ℝ} {K H D Y Z : Hilbert}
    (J : Split lab.H K Y) (Q : Split x.H H Y) (B : Split lab.equipment D Y)
    (hQ : ∀ X, Q.left.pull X = J.left.pull (lab.split.left.pull X))
    (hB : ∀ X, B.left.pull X = J.left.pull (lab.split.right.pull X))
    (sectors : Sectors x.H) (hs : x.F = sectors.fock c.hbar)
    (f : AxisIndex β → Amp) (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (wait : StationPulseWait lab R L) (ports : Row → Finset ι)
    (G : ∀ j, Matrix (AxisIndex β) (AxisIndex ↥(ports j)) ℝ)
    (N : ∀ j, Matrix (AxisIndex α) (AxisIndex ↥(ports j)) ℝ)
    (F : Row → Unitary Y Y) (l : List Row) (hd : l.Pairwise (fun i j => Disjoint (ports i) (ports j)))
    (hStep : ∀ j ∈ l, ∃ (T : OscFrame w ι) (g : ℝ → AxisIndex ↥(ports j) → Amp)
        (U : Return lab T (ports j) g) (key : Key) (W : Unitary lab.H lab.H)
        (O : Op lab.H) (cap : ℕ) (a t : ℝ),
      StationPulseRow (lab := lab) T R (ports j) key W O cap ∧
      Shift (fun i => g 0 (i,false)) (fun i => g 0 (i,true)) ∧
      (∀ k, g 0 k =ᵐ[volume] ∑ i, G j i k • f i) ∧ F j = stationWaitedExchange J U W L a t)
    {E : Submodule ℂ Z.E} {S : AxisIndex α → Module.End ℂ Z.E}
    (V : Unitary Z Y) (P : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hF : StationFieldAxes (x := x) Q f E S V P)
    (hP : ∀ j ∈ l, StationPortAxes R B (ports j) E S V (N j)) :
    let V' := l.foldl (fun v j => v.trans (F j)) V
    let P' := l.foldl (fun p j => p + (N j-p*G j)*symplecticAdjoint (G j)) P
    StationFieldAxes (x := x) Q f E S V' P' ∧
    ∀ (I : Finset ι) (A : Matrix (AxisIndex α) (AxisIndex ↥I) ℝ),
      (∀ j ∈ l, Disjoint (ports j) I) → StationPortAxes R B I E S V A →
      StationPortAxes R B I E S V' A := by
  induction l generalizing V P with
  | nil =>
    exact ⟨hF, fun _ _ _ h => h⟩
  | cons j l ih =>
    obtain ⟨hApart, hTail⟩ := List.pairwise_cons.mp hd
    obtain ⟨T, g, U, key, W, O, cap, a, t, row, hg, hG, hExchange⟩ :=
      hStep j List.mem_cons_self
    have hField : StationFieldAxes (x := x) Q f E S (V.trans (F j))
        (P + (N j-P*G j)*symplecticAdjoint (G j)) := by
      rw [hExchange]
      exact (hF.waited sectors hs hf row wait J hQ hB U hg (G j) hG
        (hP j List.mem_cons_self) a t).1
    have hPort {I : Finset ι} {A : Matrix (AxisIndex α) (AxisIndex ↥I) ℝ}
        (hDisjoint : Disjoint (ports j) I) (h : StationPortAxes R B I E S V A) :
        StationPortAxes R B I E S (V.trans (F j)) A := by
      rw [hExchange]
      exact h.waited row wait U J hB hDisjoint a t
    have h := ih hTail
      (fun k hk => hStep k (List.mem_cons_of_mem j hk)) _ _ hField
      (fun k hk => hPort (hApart k hk) (hP k (List.mem_cons_of_mem j hk)))
    refine ⟨h.1, ?_⟩
    intro I A hDisjoint hInitial
    exact h.2 I A (fun k hk => hDisjoint k (List.mem_cons_of_mem j hk))
      (hPort (hDisjoint j List.mem_cons_self) hInitial)

end QG.Scalar.Measurements.Stations
