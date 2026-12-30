import QG.ScalarModel.BlackHoles.MassLabels
import QG.Canonical.BlackHoles.Collapse
import QG.Canonical.BlackHoles.HighClock

/-! Volume IV · Fresh displacements, plateaus and fraction fits at launch. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section RegularCalibration
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

variable {f : Factors x} (w : Field x) (d : HighClock x f J)

def freshSlope (m : ℕ) (R ε : ℝ) (y : Amp) (a : Aux) :=
  (fresh w R y ∈ x.D.energy.root.domain) ∧
  |setEnergy w R y - Energy.action units y 0 a| ≤ ε ∧
    ∀ v, Annular v → xNorm m v ≤ 1 →
      let z := fun t : ℝ => y+t • toEnergy units v
      ∃ b d, HasDerivAt (fun t => setEnergy w R (z t)) b 0 ∧
        HasDerivAt (fun t => Energy.action units (z t) 0 a) d 0 ∧ |b-d| ≤ ε

def plateaus (R : ℝ) (y : Amp) (j : ℕ) :=
  let h := d.data.windows
  let v := x.J.symm (fresh w R y)
  let D := h.activeEnergy j
  v ∈ D.root.domain ∧ v ∈ x.F.number.root.domain ∧
    rawMean D v < h.energy.edge j ∧ rawMean x.F.number v < (r j)^2*h.counts.edge j

variable {P : ScalarModel.BH.Shape} {δ : ℝ} {g : Geometry P δ}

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

end RegularCalibration

section MassLabels
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable (d : HighClock x f J)

def analyse (Z : ℝ → Spectrum x.H) (j : ℕ) (b z : ℝ) : Op x.H :=
  let U := d.data.C.bounded (forward 1 (uStar d.s b))
  let W := weight d.s j
  let A := d.data.C.bounded (fun u => ↑(tent ((u-b)/W)))
  U.adjoint * (Z b).bounded (fun u => ↑(folded (d.s.ζ j) u z)) * U * A * bandProject d.data j

def LineFibre (j : ℕ) (v : (d.H j).E) (y : ℝ → x.H.E) : Prop :=
  MemLp y 2 volume ∧ ∀ u a,
    ⟪(d.join j).pair u a,v⟫_ℂ = ∫ t, conj (d.line.Y a t)*⟪u,y t⟫_ℂ

def analysed (Z : ℝ → Spectrum x.H) (j : ℕ) (b z : ℝ) (y : ℝ → x.H.E) (u : ℝ) :=
  let speed := clockSpeed d.s j
  Real.sqrt speed • (analyse d Z j b z
    (d.data.C.bounded (forward 1 (-u)) (y (speed*u))))

def blockVector (j : ℕ) (v : x.H.E) :=
  (d.put j).toContinuousLinearMap.adjoint ((f.regular.trans f.particle).symm v)

def resolves (Z : ℝ → Spectrum x.H) (t : ℝ) (v : x.H.E) (μ : Measure Tag) :=
  IsFiniteMeasure μ ∧ μ.real Set.univ ≤ ‖v‖^2 ∧
  (∀ᵐ l ∂μ, d.s.floor ≤ l.1 ∧ 0 < ScalarModel.BH.total l ∧
    (∃ k : ℤ, ScalarModel.BH.total l = k*weight d.s l.1) ∧
    (∃ n : ℕ, l.2.2.1 = n*d.s.ζ l.1 ∧ l.2.2.1 ≤ 1/8)) ∧
  ∀ j ≥ d.s.floor, ∃ y, LineFibre d j (blockVector d j v) y ∧
    ∀ b > (0:ℝ), (∃ k : ℤ, b = k*weight d.s j) →
      ∀ z, (∃ n : ℕ, z = n*d.s.ζ j ∧ z ≤ 1/8) → ∀ S : Set ℝ, MeasurableSet S →
        μ.real {l | l.1 = j ∧ ScalarModel.BH.total l = b ∧ l.2.2.1 = z ∧ shift l ∈ S} =
          ∫ u in {u | t-u ∈ S ∧ 3*Δ d.s j < clockSpeed d.s j*u}, ‖analysed d Z j b z y u‖^2

def FreePlateau (a : Pair J) :=
  ∀ᶠ R in atTop, ∀ j, active R j → ∀ i, ∀ t ∈ Set.Icc (r j*d.s.h j/4) (14*r j*d.s.h j),
    let A := (a.ref i).evolution
    let y := A.y (A.launch 8+t/R)
    ∀ k, (d.s.χ k R ≠ 0 ∨ active R k) → 2*r k*d.s.Λ k < R*e₀ y

end BH

end MassLabels

end QG.Canonical
