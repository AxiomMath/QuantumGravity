import QG.Witness.UsedStock
import QG.Witness.HistoryBounds

/-! Use both admissions for approximate stocks. Equivalent stocks
can use one admission under presentation invariance. -/

noncomputable section
open MeasureTheory
namespace QG.Witness
open ScalarModel Recognition

variable {c : Constants} {x : Realized c} {H K : Hilbert} {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {V W : Ensemble x.H Y} {δ : ℝ}

theorem SameOutput.evaluate {V W : Ensemble H Y} (h : SameOutput V W) (A : Y → Op H) :
    V.evaluate A = W.evaluate A := by
  rw [Ensemble.evaluate,Ensemble.evaluate,← h.1]
  exact integral_congr_ae (h.2.mono fun _ hy => hy _)

theorem SameOutput.self (V : Ensemble H Y) : SameOutput V V :=
  ⟨rfl,ae_of_all _ fun _ _ => rfl⟩

variable [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z] {n k : ℕ}
    {r : Request x.H} {u : Y → ℕ × (ℕ → ℝ)}
    {I J : Instrument x.H r.port Y r.outcome}

theorem Used.control (h : Used x V r u I) (hu : Measurable u) :
    SameOutput (advance V I) (advance V (controlled r.proposed u hu)) :=
  h.next ((usedIff hu).mpr (h.agrees.mono fun _ hy => hy.1)) (.self V)

theorem ReadingBound.stockSuffix (h : ReadingBound V W δ)
    (hi : Used x V r u I) (hj : Used x W r u J) (hu : Measurable u)
    (Q : Adaptive r.port (Y × r.outcome) H Z n) :
    ReadingBound (Q.run (advance V I)) (Q.run (advance W J)) δ := by
  intro A ha hb
  rw [((hi.control hu).follow Q).evaluate,((hj.control hu).follow Q).evaluate]
  exact ((h.next _).follow Q) A ha hb

theorem Adaptive.reachedStock (P : Adaptive H X x.H Y k) (s : X) {ρ σ : State H}
    (he : SameState ρ σ) (hs : StockStable x) (h : Used x (P.output s ρ) r u I)
    (hu : Measurable u) (Q : Adaptive r.port (Y × r.outcome) K Z n) :
    Used x (P.output s σ) r u (controlled r.proposed u hu) ∧
    SameOutput (Q.run (advance (P.output s ρ) I))
      (Q.run (advance (P.output s σ) (controlled r.proposed u hu))) :=
  h.replace hs ⟨P.presentation he s,P.conditionalPresentation s he⟩ hu Q

theorem Adaptive.usedIdle {R : Type} [Countable R] (P : Adaptive H X x.H Y k)
    (s : X) {σ : Density (Idle H R)} {ρ : State H} (hm : HasMarginal σ ρ)
    (hs : StockStable x) (h : Used x (P.output s ρ) r u I)
    (Q : Adaptive r.port (Y × r.outcome) K Z n) :
    let A := (P.idle R).output s σ
    let V := P.output s ρ
    (∀ᵐ y ∂A.law, ∀ τ, HasMarginal (A.state y) τ →
      x.Q.operation {r with history := u y,stock := τ} = some r.proposed) ∧
    IsMarginal ((Q.idle R).run (advance A (extendInstrument R I))) (Q.run (advance V I)) := by
  have hp : IsMarginal ((P.idle R).output s σ) (P.output s ρ) := P.idleRecords s hm
  have ha : Admitted x (P.output s ρ) r u := h.agrees.mono fun _ hy => hy.1
  exact ⟨ha.idleStock r u hs hp,Q.idleResult (hp.next I)⟩

end QG.Witness
