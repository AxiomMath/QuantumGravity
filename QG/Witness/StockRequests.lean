import QG.Witness.Stock

/-! Access after an arbitrary finite prefix. Test the request on
the actual conditional stock and the actual setting. The admission
rule is used only at the reached records, up to their null sets. -/

noncomputable section
open MeasureTheory
namespace QG.Witness
open ScalarModel Recognition

variable {c : Constants} {x : Realized c} {Y : Type} [MeasurableSpace Y]

def StockStable (x : Realized c) : Prop :=
  ∀ (r : Request x.H) (ρ σ : State x.H), SameState ρ σ →
    (Installed x {r with stock := ρ} ↔ Installed x {r with stock := σ})

theorem installedIff (r : Request x.H) : Installed x r ↔ x.θ.available r = true := by
  rw [Installed,x.Q.implements]
  cases x.θ.available r <;> simp

def Admitted (x : Realized c) (V : Ensemble x.H Y) (r : Request x.H)
    (u : Y → ℕ × (ℕ → ℝ)) : Prop :=
  ∀ᵐ y ∂V.law, Installed x {r with history := u y, stock := V.state y}

variable {V W : Ensemble x.H Y} (r : Request x.H) (u : Y → ℕ × (ℕ → ℝ))

theorem StockStable.admitted (h : StockStable x) (hp : V.law = W.law)
    (he : ∀ᵐ y ∂V.law, SameState (V.state y) (W.state y)) :
    Admitted x V r u ↔ Admitted x W r u := by
  unfold Admitted
  rw [← hp]
  exact Filter.eventually_congr (he.mono fun y hy =>
    h {r with history := u y} _ _ hy)

def PrefixStable (x : Realized c) : Prop :=
  ∀ (H : Hilbert) (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] (n : ℕ) (P : Adaptive H X x.H Y n)
    (s : X) (ρ σ : State H), SameState ρ σ →
    ∀ (r : Request x.H) (u : Y → ℕ × (ℕ → ℝ)), Measurable u →
      (Admitted x (P.output s ρ) r u ↔ Admitted x (P.output s σ) r u)

/-- The empty prefix recovers the necessity of the stock test. -/
theorem stableIffPrefix : StockStable x ↔ PrefixStable x := by
  constructor
  · intro h H X Y _ _ _ _ n P s ρ σ he r u _
    exact h.admitted r u (P.presentation he s) (P.conditionalPresentation s he)
  intro h r ρ σ he
  have e := h x.H Unit Unit 0 .done () ρ σ he r (fun _ => r.history) measurable_const
  simpa only [Admitted,Adaptive.output,Adaptive.run,initial,id_eq,Filter.eventually_const] using e

theorem stableIffRule : PrefixStable x ↔
    ∀ (r : Request x.H) (ρ σ : State x.H), SameState ρ σ →
      x.θ.available {r with stock := ρ} = x.θ.available {r with stock := σ} := by
  rw [← stableIffPrefix,StockStable]
  refine forall_congr' fun r => forall_congr' fun ρ => forall_congr' fun σ => imp_congr_right fun _ => ?_
  rw [installedIff,installedIff]
  exact Bool.eq_iff_iff.symm

theorem Admitted.stock (h : Admitted x V r u) (hs : StockStable x) :
    ∀ᵐ y ∂V.law, ∀ τ, SameState (V.state y) τ →
      x.Q.operation {r with history := u y, stock := τ} = some r.proposed :=
  h.mono fun y hy τ he => (hs {r with history := u y} _ τ he).mp hy

theorem Admitted.idleStock {R : Type} [Countable R] {A : Ensemble (joint x.H R) Y}
    (h : Admitted x V r u) (hs : StockStable x) (hm : IsMarginal A V) :
    ∀ᵐ y ∂A.law, ∀ τ, HasMarginal (A.state y) τ →
      x.Q.operation {r with history := u y, stock := τ} = some r.proposed := by
  rw [hm.1]
  filter_upwards [h.stock r u hs,hm.2] with y hy hm' τ ht
  exact hy τ fun T => (marginalIff.mp hm' T).symm.trans (marginalIff.mp ht T)

theorem globalsAdmit (h : globals x) (V : Ensemble x.H Y) : Admitted x V r u :=
  ae_of_all _ fun _ => h _

end QG.Witness
