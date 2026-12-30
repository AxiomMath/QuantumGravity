import QG.ScalarModel.BlackHoles.OldFlux

/-! Volume V · Additional energy dating, delayed old cut, compensation at the measured
retarded join and the uniform storage tests. -/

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
variable (O : HistoryRead Z) (U : GeometryRead B i R)

structure Dating (Z : Sorted N A i h) where
  θ : ℝ
  cut : 0 < θ ∧ ∀ s ∈ Z.settings, (T.atKey s).d.x₀ < θ
  job : ℝ → ℝ
  positive : smoothDensity job 130 145
  rising : ℝ → ℝ
  ramps : step rising 0 1
  join : ℝ → ℝ
  bridge : step join (1/3) (2/3)
  ages : Live B → Set ℝ
  typical : ∀ s, MeasurableSet (ages s) ∧ ∀ a ∈ ages s,
    |a-origin B.Y i R| ≤ R^(1/4:ℝ)

variable (J₀ : Dating Z)
def ordinaryPart (G : Smoother) (j : Bin) (s : Live B) (r : Record (s := s) (T.atKey s)) (t : ℝ) :=
  ∑ a ∈ Finset.range (T.atKey s).noSlots, if J₀.θ*R ≤ mass s.val (r.m a) then
    (r.emitted a j:ℝ)*mass s.val j.2*kernel G R (t-openingDate Z s a) else 0

def contemporary (s : Live B) (j : Bin) (t : ℝ) :=
  ∑ l, freqWeight P (ket 0) s l *
    ordinaryPart J₀ G j s ((P.counts s).result l) t

def newPower (t : ℝ) :=
  signal P (ket 0) (fun s r =>
    ∑ a ∈ Finset.range (T.atKey s).noSlots,
      let w := t-openingDate Z s a
      let m := mass s.val (r.m a)
      let A := if J₀.θ*R ≤ m then kernel G R w else finalKernel G R w
      let e := if threshold s.val < m ∧ mass s.val (r.m (a+1)) ≤ threshold s.val then
        (T.atKey s).d.partner else 0
      mass s.val (index (r.emitted a))*A + e*finalKernel G R w) +
    ∑ s ∈ Z.settings, ∑ a ∈ Finset.range (T.atKey s).noSlots,
      O.clock s a (ket 0)*finalKernel G R (t-openingDate Z s a)

def oldPower (G : Smoother) (t : ℝ) :=
  ∫ u, kernel G R (t-u)*J₀.rising ((u-Late.t₀ R)/R^2+2)*
    ∑ s ∈ Z.settings, ∫ a in J₀.ages s,
      let m := M (tag s.val)
      let V := last (tag s.val)
      O.density s (ket 0) a u*(1-J₀.rising (((u-a)/m - V)/r s.val.1-1))

def joining (G : Smoother) (t : ℝ) :=
  let β := J₀.join ((t-Late.t₀ R)/R^2)
  (β-1)*deriv U.ret (Late.t₀ R) + β*oldPower O J₀ G t

def difference :=
  U.ret (Late.t₀ R) - ∫ t in Set.Ici (Late.t₀ R), joining O U J₀ G t+newPower P O J₀ t

def supplied (t : ℝ) :=
  joining O U J₀ G t + difference P O U J₀ * J₀.job (t/R^3)/R^3 + newPower P O J₀ t

def balanceMass (t : ℝ) :=
  if t < Late.t₀ R then U.ret t else ∫ u in Set.Ici t, supplied P O U J₀ u

def lastMass (l : ℕ) (d ε C : ℝ) :=
  let M := balanceMass P O U J₀
  let p := supplied P O U J₀
  let v := fun t => E.V (ordinary x (actualAt A i h t (ket 0)))
  let t₀ := Late.t₀ R
  |difference P O U J₀| ≤ R^(-1+ε) ∧
    J₀.θ ≤ ε ∧ (∀ s ∈ Z.settings, (T.atKey s).d.x₀ + 1/Real.sqrt (Real.log R) ≤ ε*J₀.θ) ∧
    IntegrableOn p (Set.Ici t₀) ∧ M t₀ = U.ret t₀ ∧ HasDerivAt M (deriv U.ret t₀) t₀ ∧
    (∀ t ≥ t₀, 0 ≤ newPower P O J₀ t ∧ newPower P O J₀ t ≤ p t ∧ HasDerivAt M (-p t) t ∧
      (Z.col ≤ t → M t = 0) ∧ |iteratedDeriv l p t| ≤ R^(-2+ε)/(W R)^l ∧
      |M t-inputEnergy A i h (ket 0) +
        ∫ u in Set.Iic t, oldFlux O (ket 0) u+newPower P O J₀ u| ≤ R^(-3/4+ε)) ∧
    (∀ t ∈ Set.Icc (startTime B R) (C*R^3),
      |M t/R-z B.pair F i (t/R^3)| ≤ ε ∧ squares E.left (v t) (M t) ≤ R*ε ∧
      (t ≤ (sourceEnd B.pair i-d)*R^3 → |M t-means B i R t| ≤ R^(-1/2+ε))) ∧
    ∀ y, Late.interior B.pair F i true d y →
      let t := R^3*y
      |R^2*p t-alpha F/(z B.pair F i y)^2| ≤ ε ∧ |deriv p t| ≤ R^(-5+ε) ∧
      (sourceEnd B.pair i < y →
        |(ev (v t) (E.level+E.ζ)).re-M t| ≤ R^(-1/2+ε) ∧
        |(ev (v t) (E.level+E.η)).re-M t| ≤ R^(-3/4+ε))

end IdleLaw

end BH
end QG.ScalarModel
