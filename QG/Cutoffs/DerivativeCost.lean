import QG.Cutoffs.ChargedTerms
import QG.Cutoffs.OriginalCharge

/-! Quantitative version of the number graph and damped operator estimates for derivatives
on all reached rectangles. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Construction Oscillator
open QG.Approximation hiding Pattern

variable {c : Constants} {n : ℕ}

/-- Compare oriented columns in a number graph, and the product
after right damping in operator norm into the same graph. -/
def WordGraphCost (r : Regulator c) (a : Site) (l l' : Level) (k : ℕ) (β : Decay)
    (w : Pattern n) (d : List (Fin n)) (z : Sample n) (δ : ℝ) : Prop :=
  let D := (r.law a l).dyn
  let D' := (r.law a l').dyn
  let T := numberPower r a k
  let B := rootInput c.quantum (r.coordinates a) β.val
  (∃ x y u v, ColumnAt D w z.1 d z.2 x ∧ ColumnAt D' w z.1 d z.2 y ∧
    Graph T x u ∧ Graph T y v ∧ dist x y ≤ δ ∧ dist u v ≤ δ) ∧
    ∃ X Y, After D T B w d z X ∧ After D' T B w d z Y ∧ dist X Y ≤ δ

variable {p : Plan c} {a : Site} {l l' : Level} {ε : ℝ} {z : Sample n}

theorem RadialData.chargeDerivative (I : RadialData p) {v : WordTest}
    (hl : allowedAt p.series.threshold a l) (hl' : allowedAt p.series.threshold a l')
    (hc : Charge c.quantum (p.coordinates a) v (outcome (I.regulator.law a l))
      (outcome (I.regulator.law a l')) ε)
    (hz : sampleSize c.hbar z ≤ v.R) (w : Pattern n) (d : List (Fin n))
    (hk : w.length + d.length ≤ v.k) :
    WordGraphCost I.regulator a l l' v.m ⟨v.α,v.pos⟩ w d z
      (coefficientSum (derivatives c.hbar w d) * ε) := by
  obtain ⟨hd,u,t,hu,ht,hut⟩ := I.chargeTerms hl hl' hc hz (derivatives c.hbar w d)
    fun _ h => (derivativeLength h).trans hk
  exact ⟨⟨_,_,u,t,(I.runsAt hl).mixed (oscillatorHalfStep _) w d z,
    (I.runsAt hl').mixed (oscillatorHalfStep _) w d z,hu,ht,hd,hut⟩,
    I.chargeAfter hl hl' hc hz w d hk⟩

variable {L : Bands} {P : WeightedAxes} {t : Counts → Demand}
    {m : ℕ → ℕ} (b : TestedSeries c P L t m) {i k : ℕ} {β : Decay}

theorem allowedFromStage (ha : (counts a).index ≤ i)
    (hl : allowedAt (fun _ _ => b.degrees.J i) a l) :
    allowedAt b.series.threshold a l := by
  rw [show b.series.threshold = b.degrees.threshold from b.built.padded.threshold]
  rcases hl with rfl | ⟨d,u,hd,hi,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨d,u,hd,(b.degrees.increasing.monotone ha).trans hi,rfl⟩

theorem degreeWords (ha : (counts a).index ≤ i) (hb : InBox a (i+1))
    (hl : allowedAt (fun _ _ => b.degrees.J i) a l)
    (hl' : allowedAt (fun _ _ => b.degrees.J i) a l')
    (hk : k ≤ i+1) (hβ : (largeTest (i+1)).α ≤ β.val)
    (hz : sampleSize c.hbar z ≤ (largeTest (i+1)).R)
    (w : Pattern n) (d : List (Fin n)) (hw : w.length + d.length ≤ i+1) :
    WordGraphCost b.data.regulator a l l' k β w d z
      (coefficientSum (derivatives c.hbar w d) * dyadic i) := by
  let v := {largeTest (i+1) with m := k,α := β.val,pos := β.property}
  have hc := chargeRestrict (degreeCharge b ha hb hl hl')
    (v := v) ⟨le_rfl,hk,hβ,le_rfl⟩ le_rfl
  exact (testedData b).chargeDerivative (allowedFromStage b ha hl)
    (allowedFromStage b ha hl') hc hz w d hw

end QG.Cutoffs
