import QG.ScalarModel.Causal
import QG.ScalarModel.Canonical

/-! Volume III · The two-scale hypothesis, clocks, weak metric and support comparison. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c}
abbrev Periodic := ℝ → Function3

def physicalS (j : ℕ) := (2:ℝ)^j
def carrier (j : ℕ) := ((j:ℝ) + Real.sqrt 2) ^ (1/500 : ℝ)
def baseMass (j : ℕ) := 4780 * carrier j
def weakScale (S : ℝ) := S ^ (-1/2 : ℝ) * Real.log S ^ (1/10 : ℝ)

def modulationD (Q : ℝ) (f : Periodic) (i : Axis) : Periodic :=
  fun t r => partialD (f t) i r + kr i 2 * Q * deriv (fun a => f a r) t

def harmonic (f : Periodic) (l : ℤ) (k : Space3) :=
  (∫ t in (0 : ℝ)..2*Real.pi, cis (-l*t) * transform (f t) k) / (2*Real.pi : ℝ)

def aNorm (s : ℕ) (f : Periodic) (Q : ℝ := 0) (divide : Bool := false)
    (onlyMean : Bool := false) (one : Bool := false) : ℝ≥0∞ :=
  ∑' l : ℤ, if onlyMean ∧ l ≠ 0 then 0 else
    let F := fun k => ((Real.sqrt (1+(l:ℝ)^2)*bracket k)^s /
      (if divide then bracket (k + (Q*l) • axis 2) else 1) : ℝ) * harmonic f l k
    eLpNorm F 1 volume + if one then 0 else eLpNorm F 2 volume

def zNorm (s : ℕ) (Q : ℝ) (f : Periodic) : ℝ≥0∞ :=
  aNorm s f 0 false false true + ∑ i, aNorm s (modulationD Q f i)

def SmoothPeriodic (f : Periodic) : Prop :=
  Function.Periodic f (2 * Real.pi) ∧ (∀ n : ℕ, ContDiff ℝ n (Function.uncurry f)) ∧
    ∀ t, ∃ u : Test, (u : Function3) = f t

structure CarrierData where
  q : Component → Periodic
  p : Component → Periodic
  regular : ∀ i, SmoothPeriodic (q i) ∧ SmoothPeriodic (p i)

def DTT (Q : ℝ) (F : Component → Periodic) : Prop :=
  (∀ i j, F (tt i j) = F (tt j i)) ∧ (∑ i, F (tt i i)) = 0 ∧
  ∀ j, ∑ i, modulationD Q (F (tt i j)) i = 0

def Oscillatory (S Q B : ℝ) (u : CarrierData) : Prop :=
  let b := weakScale S
  S ≤ Q ∧ Q ≤ S * Real.log S ^ (1/20 : ℝ) ∧ DTT Q u.q ∧ DTT Q u.p ∧
    ∀ i, aNorm 45 (u.q i) + aNorm 45 (u.p i) Q true + aNorm 45 (u.p i) 0 false true ≤
      ENNReal.ofReal (B*b^2) ∧
    aNorm 45 (u.p i) + ∑ j, aNorm 45 (modulationD Q (u.q i) j) ≤ ENNReal.ofReal (B*b)

def LowRestart (S δ : ℝ) (v : CarrierData) : Prop :=
  DTT 0 v.q ∧ DTT 0 v.p ∧ (∀ i t, v.q i t = v.q i 0 ∧ v.p i t = v.p i 0) ∧
    ∀ i, aNorm 25 (v.p i) + aNorm 25 (v.q i) + ∑ j, aNorm 25 (modulationD 0 (v.q i) j) ≤
      ENNReal.ofReal (weakScale S ^ 2 * S ^ δ)

abbrev Development := Metric4 × Function4
def waveGauge (g : Metric4) (p : Four) := ∀ a, ∑ i, ∑ j, (g p)⁻¹ i j * connection g p a i j = 0

def flat4 : Tensor := assemble 1 1 0

def WeakSlab (c : Constants) (z : Development) (I : Set ℝ) (S B ε : ℝ) :=
  ∀ p : Four, p.1 ∈ I → ‖p.2‖ ≤ 100 →
    let g := z.1 p
    let N := lapseOf g
    let h := spatialBlock g
    let b := weakScale S
    fieldEq c z.1 z.2 p = 0 ∧ waveGauge z.1 p ∧ h.PosDef ∧ g.det < 0 ∧
    |N-1| ≤ ε ∧ (∀ i, |shiftOf g i| ≤ ε) ∧
    (∀ i j, |g i j - flat4 i j| ≤ ε ∧ |stress z.1 z.2 p i j| ≤ B*b^2 ∧
      ∀ k, |d4 (fun q => z.1 q i j) k p| ≤ B*b) ∧
    (∀ v : Space3, let q := metricPair g (1,v) (1,v)
                   (‖v‖ ≤ 1-ε → q ≤ 0) ∧ (q ≤ 0 → ‖v‖ ≤ 1+ε))

def developsFrom (z : Development) (t : ℝ) (c : Constants) (y : Amp) (a : Aux) : Prop :=
  ∀ r, let p := (t,r)
       let g := z.1 p
       let h := spatialBlock g
       let V := shiftOf g
       let πs := velocity y sc r
       let P := spatialMomentum c y a r
       let K := (c.gamma / Real.sqrt h.det) • (h * P * h - (dot3 h P / 2) • h)
       g = liftMetric c y a r ∧ z.2 p = position y sc r ∧
       d4 z.2 0 p = lapseOf g * πs / Real.sqrt h.det + ∑ i, V i * d4 z.2 i.succ p ∧
       ∀ i j, d4 (fun q => z.1 q i.succ j.succ) 0 p = 2 * lapseOf g * K i j +
         ∑ k, (V k * d4 (fun q => z.1 q i.succ j.succ) k.succ p +
           h k j * d4 (fun q => shiftOf (z.1 q) k) i.succ p +
           h i k * d4 (fun q => shiftOf (z.1 q) k) j.succ p)

def alongCarrier (Q t : ℝ) (f : Periodic) : Function3 := fun r => f (t + Q * r 2) r

def solvesCarrier (c : Constants) (Q : ℝ) (u : CarrierData) (A : ℝ → Aux)
    (Z : ℝ → Development) : Prop :=
  ∀ t, ∃ y, SmoothEnergy y ∧ (∀ i, position y i = alongCarrier Q t (u.q i) ∧
    velocity y i = alongCarrier Q t (u.p i)) ∧
    Stationary c y 0 (A t) ∧ developsFrom (Z t) (-1) c y (A t)

def Kslice (g : Metric4) (p : Four) : Mat3 :=
  let h := spatialBlock (g p)
  let V := fun z => shiftOf (g z)
  Matrix.of fun i j =>
    (d4 (fun q => g q i.succ j.succ) 0 p -
      ∑ k, (V p k * d4 (fun q => g q i.succ j.succ) k.succ p +
        h k j * d4 (fun q => V q k) i.succ p +
        h i k * d4 (fun q => V q k) j.succ p)) / (2 * lapseOf (g p))

def densitized (c : Constants) (g : Metric4) (p : Four) :=
  let h := spatialBlock (g p)
  let K := Kslice g p
  (Real.sqrt h.det / c.gamma) • (h⁻¹ * K * h⁻¹ - dot3 h⁻¹ K • h⁻¹)

def scalarPi (z : Development) (p : Four) :=
  Real.sqrt (spatialBlock (z.1 p)).det / lapseOf (z.1 p) *
    (d4 z.2 0 p - ∑ i, shiftOf (z.1 p) i * d4 z.2 i.succ p)

def gaugeData (c : Constants) (g : Metric4) (p : Four) : ℝ × Space3 :=
  ((densitized c g p).trace, WithLp.toLp 2 fun j => ∑ i,
    d4 (fun y => g y i.succ j.succ - kr i j * (spatialBlock (g y)).trace/3) i.succ p)

/-- The two solved additions are relative to the old developed data.
The prior trace and divergence rates are carried across the opening. -/
def Reopened (c : Constants) (v : CarrierData) (z z' : Development) (t : ℝ) (a : Aux) : Prop :=
  ∀ r, let w := (t,r)
       let Y := a.1.2
       gaugeData c z'.1 w = gaugeData c z.1 w ∧
       deriv (fun u => gaugeData c z'.1 (u,r)) t = deriv (fun u => gaugeData c z.1 (u,r)) t ∧
       z'.2 w - z.2 w = v.q sc 0 r ∧ scalarPi z' w - scalarPi z w = v.p sc 0 r ∧
       lapseOf (z'.1 w) - lapseOf (z.1 w) = a.2.1 r ∧
       (∀ i, shiftOf (z'.1 w) i - shiftOf (z.1 w) i = a.2.2 i r) ∧
       ∀ i j, z'.1 w i.succ j.succ - z.1 w i.succ j.succ =
         a.1.1 r * kr i j + c.kappa * v.q (tt i j) 0 r ∧
         densitized c z'.1 w i j - densitized c z.1 w i j =
           v.p (tt i j) 0 r / c.kappa + partialD (Y j) i r + partialD (Y i) j r -
             (2/3) * kr i j * ∑ k, partialD (Y k) k r

def auxSize (Q : ℝ) (k : ℕ) (A : ℝ → Aux) (δ : ℝ) : Prop :=
  ∀ j < 8, ∃ f : Periodic, (∀ t, (auxFields (A t))[j]? = some (alongCarrier Q t f)) ∧
    zNorm k Q f ≤ ENNReal.ofReal δ

def CarrierEstimates (c : Constants) (S Q B δ t : ℝ) (u v : CarrierData)
    (Z Z' : ℝ → Development) : Prop :=
  let b := weakScale S
  let ε := S ^ (-1+δ)
  Oscillatory S Q B u ∧ LowRestart S δ v ∧ ∃ A A',
    solvesCarrier c Q u A Z ∧ auxSize Q 12 A (B*b^2) ∧ auxSize Q 20 A' (b^3*S^δ) ∧
    ∀ θ, WeakSlab c (Z θ) (Set.Icc (-1) t) S B ε ∧
      Reopened c v (Z θ) (Z' θ) t (A' θ) ∧ WeakSlab c (Z' θ) (Set.Icc t 4) S B ε

def euclidean4 (v : Four) := Real.sqrt (v.1^2 + ‖v.2‖^2)
def Clearance (g : Metric4) (I : Set ℝ) (A B : Set Four) (d : ℝ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ ∀ p ∈ A, ∀ q ∈ B, ∀ y,
    Reaches g I p y ∨ Reaches g I y p → d ≤ euclidean4 (q-y)

def Contact (g : Metric4) (A B : Set Four) (η : ℝ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ ∀ p ∈ A, ∀ q ∈ B,
    ∃ y : ℝ → Four, y 0 = p ∧ y 1 = q ∧ ContDiff ℝ 1 y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, η ≤ (deriv y t).1 ∧
        metricPair (g (y t)) (deriv y t) (deriv y t) ≤ -η^2

end QG.ScalarModel
