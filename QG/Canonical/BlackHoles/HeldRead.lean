import QG.Canonical.BlackHoles.Capture

/-! Volume IV, `sp:IV:access`, `sp:IV:stress-instrument` and `sp:IV:hold`. Fixed-label
readings in the returned coordinates of the actual incident and passive maps. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace ComplexConjugate Classical

namespace QG.Canonical.HeldRead
open ScalarModel ScalarModel.BH ScalarModel.Null

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
variable {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}

def ordinaryWord (x : Realized c) (word : List Amp) : Op x.H :=
  (word.map fun g => unitaryOp (x.F.D g)).prod

def flatRead (x : Realized c) (word : List Amp) : ℂ := ev x.F.o (ordinaryWord x word)

def incidentWord (a : Canonical.BH.Inputs B) (X : Space3)
    (word : List (Fin 4 → Amp)) : Op x.H :=
  let U := a.conversion X
  let V := U.analyse.toContinuousLinearMap
  V.adjoint.comp ((word.map fun g =>
    (List.ofFn fun j : Fin 4 => (U.output j).pull (unitaryOp (x.F.D (g j)))).prod).prod.comp V)

/-- `onOriginal` is the original-summand and nonempty-complement flag of
the return. The remaining projection is the actual preconversion vacuum. -/
def pressureWord (a : Canonical.BH.Inputs B) (onOriginal : Bool) (X : Space3)
    (word : List (Fin 4 → Amp)) (flat : List Amp) : Op x.H :=
  let P := a.read.vac
  let blank := flatRead x flat
  if onOriginal then P * incidentWord a X word * P + blank • (1-P)
  else blank • 1

/-- The product belongs to the full five-arm extension, with the release
and optical complements in their original slots. Pull it back once, by
the actual prompt and passive maps of the fixed row. -/
def passiveWord (a : Canonical.BH.Inputs B) (R : ℝ) (hR : 0 < R) (l : Tag)
    (hl : Canonical.BH.valid B.clock.s l) (z : Front.Readout) (u : ℝ)
    (word : List (Fin 5 → Amp)) (v₁ v₂ : x.H.E) : ℂ :=
  let A := a.released.row R hR l hl z
  let P := a.read.vac
  let product := (word.map fun g => (List.ofFn fun j : Fin 5 =>
    (A.flight.arms j).pull (unitaryOp (x.F.D (g j)))).prod).prod
  ⟪A.conditional u (P v₁), product (A.conditional u (P v₂))⟫_ℂ

/-- Differentiate the two Weyls in the specified order. The products at
each nonzero pair of parameters are bounded ordinary Weyl products. -/
def mixed (read : List Amp → ℂ) (q r : Amp) : ℂ :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => read [s • q,t • r]) 0) 0

/-- The ordered normal covariance is the ladder combination of the two
real axes. The first argument is the annihilation slot. -/
def normal (read : List Amp → ℂ) (q r : Amp) : ℂ :=
  - (mixed read r q + Complex.I * mixed read r (Complex.I • q) -
    Complex.I * mixed read (Complex.I • r) q + mixed read (Complex.I • r) (Complex.I • q))/4

def heldRead (a : Canonical.BH.Inputs B) (R : ℝ) (hR : 0 < R) (l : Tag)
    (hl : Canonical.BH.valid B.clock.s l) (z : Front.Readout) (u : ℝ) (word : List Amp) : ℂ :=
  passiveWord a R hR l hl z u (word.map fun g j => if j = (4 : Fin 5) then g else 0) x.o x.o
    - flatRead x word

def heldProbe (H : Harmonics) (i : ModeIndex) (mollifier : ℝ → ℝ) (δ v : ℝ) : Amp :=
  mode H i (ReleasedColumn.auxiliaryWave fun t => ↑(δ⁻¹*mollifier ((t-v)/δ)))

/-- The finite-setting kernel on the cosine output of the same release
angle. The derivative is signed and taken at fixed label and age. -/
def heldKernel {E : Aperture.Family F} {l : Tag} (L : Canonical.BH.Labelled E l)
    (u : ℝ) (i : Multiplet) (v v' : ℝ) : ℂ :=
  let h := fun t => Real.cos (Canonical.BH.releaseAngle L.A L.law.p (u/M l) t)
  (h v*h v' : ℝ) • Canonical.BH.timeKernel L.A 1 i v v'

def signedStore {E : Aperture.Family F} {l : Tag} (L : Canonical.BH.Labelled E l) (u : ℝ) : ℝ :=
  (∫ v in 0..u/M l, ∑ i ∈ (E.design (total l)).list, (multiplicity i : ℝ) *
    (Complex.I * deriv (fun y => heldKernel L u i y v) v).re)/M l

def endpointWindow (mollifier : ℝ → ℝ) (δ U v : ℝ) : ℝ :=
  ∫ t in 0..U, δ⁻¹*mollifier ((v-t)/δ)

def measuredStore (a : Canonical.BH.Inputs B) (R : ℝ) (hR : 0 < R) (l : Tag)
    (hl : Canonical.BH.valid B.clock.s l) (z : Front.Readout) (u : ℝ)
    (mollifier : ℝ → ℝ) (modes : Finset ModeIndex) (δ : ℝ) : ℝ :=
  let read := heldRead a R hR l hl z u
  (∫ v, endpointWindow mollifier δ (u/M l) v *
    ∑ i ∈ modes, (Complex.I * deriv (fun y =>
      normal read (heldProbe B.H i mollifier δ y) (heldProbe B.H i mollifier δ v)) v).re)/M l

def toPort (g : Amp) (j : Fin 4) : Amp := if j = 0 then g else 0

/-- In the unloaded cut the radial primitive includes the reflected line.
Its two endpoints are the same dimensionless coordinates as the smears. -/
def flatPrimitive (k : ℝ) (p : Plane) : ℂ :=
  (jin k (-1+p.1) - jin k (1+p.2)) / (Complex.I*k)

def smear (H : Harmonics) (i : ModeIndex) (wave : ℝ → Plane → ℂ) (g : Plane → ℝ) : Amp :=
  mode H i fun k => if 0 < k then ∫ p, (g p : ℂ) * conj (wave k p) else 0

def geometricProduct {g : Base} {r E : Radial} {U : Set Plane}
    (P : PointSplit.Patch g r E U) (g₁ g₂ : Plane → ℝ) : ℝ :=
  ∫ p : Plane × Plane, g₁ p.1 * g₂ p.2 *
    (-P.R p.1 p.2/(4*Real.pi) *
      Real.log (|2*PointSplit.signed P.b p.1 p.2|/(r (P.f p.1)*r (P.f p.2))))

/-- The same flat word is used as the failure outcome and on the true
unloaded cut. The subtraction is performed after reading the bounded word. -/
def pressureDifference (a : Canonical.BH.Inputs B) (X : Space3) (q r q₀ r₀ : Amp) (s t : ℝ) : ℂ :=
  let word := [s • q,t • r].map toPort
  let flat := [s • q₀,t • r₀]
  ev x.o (pressureWord a true X word flat) - flatRead x flat

def pressureCovariance (a : Canonical.BH.Inputs B) (X : Space3) (q r q₀ r₀ : Amp) : ℝ :=
  -(deriv (fun s => deriv (pressureDifference a X
    (Complex.I • q) (Complex.I • r) (Complex.I • q₀) (Complex.I • r₀) s) 0) 0).re

def correctedRead (a : Canonical.BH.Inputs B) (X : Space3) (q r q₀ r₀ : Amp) (H : ℝ) : ℝ :=
  pressureCovariance a X q r q₀ r₀ - (H - (pairAmp q₀ r₀).re)

theorem correctedRead_eq (a : Canonical.BH.Inputs B) (X : Space3) (q r q₀ r₀ : Amp) (H : ℝ)
    (h : pressureCovariance a X q r q₀ r₀ = (pairAmp q r).re - (pairAmp q₀ r₀).re) :
    correctedRead a X q r q₀ r₀ H = (pairAmp q r).re - H := by
  rw [correctedRead, h]
  ring

/-! The fixed-label comparisons are suppliers. The first uses the actual
cosine observable. The second identifies its signed integrated reading.
The pressure comparison is before geometric subtraction, which uses the
same moving `Ψ` and flat primitive here at the level of smeared words. -/
structure OnInputs (a : Canonical.BH.Inputs B) : Prop where
  unloaded : ∀ R > (0:ℝ), ∀ t ∈ Set.Icc (Canonical.BH.startTime B R) (120*R^3),
    ∀ word : List Amp, (∀ g ∈ word, Amplitude g) →
      ev (f.stopped.symm (elapsed x t x.o)) (ordinaryWord x word) = flatRead x word
  held : ∃ mollifier : ℝ → ℝ, ContDiff ℝ ∞ mollifier ∧ Function.Even mollifier ∧
    (∀ v, 0 ≤ mollifier v) ∧ tsupport mollifier ⊆ Set.Icc (-1:ℝ) 1 ∧ (∫ v, mollifier v) = 1 ∧
    ∀ R hR l hl z u, ReleasedColumn.workingAge l u →
      let L := B.wave.value l hl
      let read := heldRead a R hR l hl z u
      (∀ i, spin i ∈ (B.designs.design (total l)).list → ∀ v v',
        Tendsto (fun δ => normal read (heldProbe B.H i mollifier δ v)
          (heldProbe B.H i mollifier δ v')) (𝓝[>] (0:ℝ)) (𝓝 (heldKernel L u (spin i) v v'))) ∧
      (∃ modes : Finset ModeIndex,
        (∀ i, i ∈ modes ↔ spin i ∈ (B.designs.design (total l)).list) ∧
        Tendsto (measuredStore a R hR l hl z u mollifier modes) (𝓝[>] (0:ℝ)) (𝓝 (signedStore L u))) ∧
      signedStore L u = Canonical.BH.stored L (u/M l) 0 (u/M l)
  pressure : ∀ l (hl : Canonical.BH.valid B.clock.s l) i,
    spin i ∈ (B.designs.design (total l)).list →
    let L := B.wave.value l hl
    let d := B.designs.design (total l)
    let G := background (B.designs.static (total l)) L.h.m
    ∀ P : PointSplit.Patch G Prod.snd (potential d.ζ i.type i.degree G Prod.snd)
        (PressureRegion.postRest l d L.h.m), ∀ g h : Plane → ℝ,
      ContDiff ℝ ∞ g → ContDiff ℝ ∞ h → HasCompactSupport g → HasCompactSupport h →
      tsupport g ∪ tsupport h ⊆ P.N →
      let wave := fun k p => L.A.Ψ (spin i) k (P.f p)
      let q := smear B.H i wave g
      let r := smear B.H i wave h
      let q₀ := smear B.H i flatPrimitive g
      let r₀ := smear B.H i flatPrimitive h
      Amplitude q ∧ Amplitude r ∧ Amplitude q₀ ∧ Amplitude r₀ ∧
      a.read.vac x.o = x.o ∧
      -(mixed (flatRead x)
        (Complex.I • q₀) (Complex.I • r₀)).re = (pairAmp q₀ r₀).re ∧
      pressureCovariance a (centre l) q r q₀ r₀ = (pairAmp q r).re - (pairAmp q₀ r₀).re

end QG.Canonical.HeldRead
