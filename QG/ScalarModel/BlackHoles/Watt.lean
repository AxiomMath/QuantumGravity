import QG.ScalarModel.BlackHoles.Calorimeter

/-! Volume V · Complete power statistics and coupling for an individual level reading at an
intermediate date. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} {D : Placement Y T} {A : Occupation B} {h : R ≥ A.first}
variable {L : Chart D} {N : Link D L}
variable {G : Smoother} {Z : Sorted N A i h} (P : Photo G Z) (E : Balance N R)

def freqWeight (v : Letters.E) (s : Live B) (l : Fin (P.counts s).n) :=
  Z.mean s v true ((P.counts s).take l)

def signal (v : Letters.E) (f : ∀ s, Record (s := s) (T.atKey s) → ℝ) :=
  ∑ s ∈ Z.settings, ∑ l, freqWeight P v s l * f s ((P.counts s).result l)

def line (v : Letters.E) (s : Live B) (j : Bin) (t : ℝ) :=
  ∑ l, freqWeight P v s l * ∑ a ∈ Finset.range (T.atKey s).noSlots,
    (((P.counts s).result l).emitted a j:ℝ) * mass s.val j.2 * kernel G R (t-openingDate Z s a)

def power (v : Letters.E) (q : Selection) (t : ℝ) :=
  signal P v fun s r => watthour G Z s r q t

def fourierPower (v : Letters.E) (q : Selection) (t : ℝ) :=
  ∑ s ∈ Z.settings, Z.mean s v true (P.phase s q t)

def entryPrice (s : Live B) (T : Table B) :=
  mass s.val (T.atKey s).initial+(T.atKey s).d.partner

def remaining (Z : Sorted N A i h) (G : Smoother) (s : Live B)
    (r : Record (s := s) (T.atKey s)) (t : ℝ) :=
  entryPrice s T - ∫ u in Set.Iic t,
    let partner := ∑ a ∈ Finset.range (T.atKey s).noSlots,
      if threshold s.val < mass s.val (r.m a) ∧ mass s.val (r.m (a+1)) ≤ threshold s.val then
        (T.atKey s).d.partner * kernel G R (u-openingDate Z s a) else 0
    watthour G Z s r none u + partner

def coupled (v : Letters.E) (t ε : ℝ) :=
  let u := actualAt A i h t v
  let w := E.V (ordinary x u)
  ∃ (D : Spectrum E.H) (μ : Measure Plane),
    D.operator = everywhere E.level ∧ IsProbabilityMeasure μ ∧
    μ.map Prod.fst = D.law w ∧
    (∀ S, MeasurableSet S →
      let z := if 0 ∈ S then (1:ℝ) else 0
      (μ.map Prod.snd).real S = z + signal P v (fun s r =>
        (if remaining Z G s r t ∈ S then 1 else 0)-z)) ∧
    (∫⁻ p, ENNReal.ofReal ((p.1-p.2)^2) ∂μ) ≤ ENNReal.ofReal (ε^2)

def watts (q : Selection) (d ε δ : ℝ) (l : ℕ) :=
  ∀ v, ‖v‖ = 1 → 1-δ ≤ signal P v (fun _ _ => 1) ∧
    ∀ y ∈ interior B.pair F i d,
      let u := R^3*y
      let a := limiting F q (z B.pair F i y)
      signal P v (fun s r => (R^2*watthour G Z s r q u-a)^2) ≤ ε^2 ∧
      (∑ s ∈ Z.settings, Z.mean s v true ((R^2 • P.phase s q u-a • (1 : Op x.H))^2)) ≤ ε^2 ∧
      |power P v q u-fourierPower P v q u| ≤ R^(-4+ε) ∧
      (0 < l →
        |iteratedDeriv l (power P v q) u| ≤ R^(-5+ε)*W R/((W R)^l) ∧
        (∑ s ∈ Z.settings, ∑' j, |iteratedDeriv l (line P v s j) u|) ≤ R^(-5+ε)*W R/((W R)^l)) ∧
      (q = none →
        let w := E.V (ordinary x (actualAt A i h u v))
        |(ev w E.level).re-signal P v (fun s r => remaining Z G s r u)| ≤ R^(-3/4+ε) ∧
        coupled P E v u (R^(-3/4+ε)))

end IdleLaw

end BH
end QG.ScalarModel
