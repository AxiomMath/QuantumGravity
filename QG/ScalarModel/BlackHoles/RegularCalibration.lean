import QG.ScalarModel.BlackHoles.Clock

/-! Volumes IV and V · Energy and fraction fits on the launch graphs, against fresh
displacements of the actual ground. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

variable {f : Factors x} (w : Field x) (d : HighClock x f J)

def fresh (R : ℝ) (y : Amp) := w.W (R • dilate (length c R) (toAmp units y)) x.o
def setEnergy (R : ℝ) (y : Amp) := measuredEnergy x (fresh w R y)/R

/-- Dual tests are in amplitude coordinates. Stationarity removes
the derivative through the solved variables from this first variation. -/
def freshSlope (m : ℕ) (R ε : ℝ) (y : Amp) (a : Aux) :=
  (fresh w R y ∈ x.D.energy.root.domain) ∧
  |setEnergy w R y - action units y 0 a| ≤ ε ∧
    ∀ v, Annular v → xNorm m v ≤ 1 →
      let z := fun t : ℝ => y+t • toEnergy units v
      ∃ b d, HasDerivAt (fun t => setEnergy w R (z t)) b 0 ∧
        HasDerivAt (fun t => action units (z t) 0 a) d 0 ∧ |b-d| ≤ ε

def plateaus (R : ℝ) (y : Amp) (j : ℕ) :=
  let h := d.data.windows
  let v := x.J.symm (fresh w R y)
  let D := h.activeEnergy j
  v ∈ D.root.domain ∧ v ∈ x.F.number.root.domain ∧
    rawMean D v < h.energy.edge j ∧ rawMean x.F.number v < (r j)^2*h.counts.edge j

variable {P : Shape} {δ : ℝ} {g : Geometry P δ}

def exteriorRatio (D : Surface g) := 1-surfaceMass D (sSup (outer D 6))

def fractionFit (R : ℝ) (j : ℕ) (y : Amp) (D : Surface g) (ε : ℝ) :=
  let v := x.J.symm (fresh w R y)
  (∃ q, IsGreatest (outer D 6) q) ∧ |(ev v (d.data.Z j)).re-exteriorRatio D| ≤ ε

/-- Both nominal scales are tested. The energy operator is windowed
on D. The additional six-length measurement is windowed at total mass. -/
def fitsLaunch (A : Continuation g J) :=
  (∃ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ R in atTop,
    ∀ t ∈ Set.Icc (A.launch 8) (A.launch 8+2*activation d.s R/R),
      freshSlope w m R (ε/R^2) (A.y t) (A.a t)) ∧
  ∀ ε > (0:ℝ), ∀ᶠ R in atTop,
    ∀ t ∈ Set.Icc (A.launch 8) (A.launch 8+2*activation d.s R/R),
      let y := A.y t
      (∀ j, d.s.χ j (R*e₀ y) ≠ 0 →
        plateaus w d R y j ∧ ∀ᶠ u in 𝓝 (R/r j), d.data.windows.clip j u = u) ∧
      ∀ j, active R j → plateaus w d R y j ∧ fractionFit w d R j y (A.D t) ε

def launchFits (a : Pair J) :=
  ∀ i, fitsLaunch w d (a.ref i).evolution

def weakMargin (e : Background x) (J : ℝ) :=
  ∃ δ > (0:ℝ), ∀ D, GoodFamily e D → ∀ᶠ L in atTop, ∀ h ∈ D, ∀ k, Mark h k →
    let u := L • dilate L (toAmp c (follow e k))
    let v := x.J.symm (w.W u x.o)
    ∃ z, Amplitude z ∧
      (∀ b, Annular b → v ∈ (w.freeΦ b).operator.domain ∧
        rawMean (w.freeΦ b) v = 2*(pairAmp z b).im) ∧
      Amplitude (weightedAmp z (frequency c)) ∧ normAmp (weightedAmp z (frequency c))^2 ≤ J-δ

end BH

end QG.ScalarModel
