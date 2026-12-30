import QG.ScalarModel.BlackHoles.EnergyRead

/-! Volume V · Inward shell current, vacuum subtraction by normal ordering and the Bose
exchange contribution. -/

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

def crossAngular (H : Harmonics) (i j : ModeIndex) (d : Axis) :=
  ∫ n : Angle, n.val d * ∑ k, angularFiber H i n.val k * angularFiber H j n.val k ∂solid

def beta (F : Barrier) := integrated fun i k => k^2 * occupation F i k
def betaW (H : Harmonics) (F : Barrier) :=
  beta F + ∑' i, ∑' j, if i = j then 0 else
    ∫⁻ k in Set.Ioi (0:ℝ), ENNReal.ofReal
      (k^2*occupation F i k*occupation F j k*(∑ d, crossAngular H i j d ^ 2)/(2*Real.pi))

def exchange (H : Harmonics) (F : Barrier) :=
  0 < beta F ∧ beta F < betaW H F ∧ betaW H F < ⊤

def readClock (_x : Realized c) (R : ℝ) :=
  fun f : Amp => fun k j => if clockGroup R j (frequency c k) then f k j else 0

def clockAccess (V : Iso Letters x.H) (R δ : ℝ) :=
  ∃ M W : Channel x.H x.H,
    (∀ f, Amplitude f →
      M.pull (unitaryOp (x.F.D f)) = Real.exp (-(normAmp (f-readClock x R f))^2/2) •
        unitaryOp (x.F.D (readClock x R f))) ∧
    Accessible (inside x (R^(3/4:ℝ))) W.pull ∧
    ErrorLE (isometry V ∘ W.pull) (isometry V ∘ pullOp x.J.symm ∘ M.pull) δ

def clockSquare (x : Realized c) (R : ℝ) (v : x.H.E) :=
  ∑' n, ∫ k : Shell n, ∑ j, if goodClock c R k j then
    ‖carrierP c R k j‖^2*‖x.F.wave n v k j‖^2 else 0

def momentumChange (A : Occupation B) (i : Bool) (h : R ≥ A.first) (d ε : ℝ) :=
  ∀ y ∈ interior B.pair F i d, ∀ u ∈ interior B.pair F i d, y < u →
  ∀ v, ‖v‖ = 1 →
    let m := fun y => clockSquare x R (ordinary x (actualAt A i h (R^3*y) v))
    |m u-m y-(betaW B.H F).toReal/alpha F*Real.log
      (z B.pair F i y/z B.pair F i u)| ≤ ε

def highScalars (x : Realized c) (R M : ℝ) (u : x.H.E) :=
  ∑' n, ∫⁻ k : Shell n, ∑ j, ENNReal.ofReal
    ((sectorCharge c R (R^(4/5:ℝ)) true n k j-M)^2 * ‖x.F.wave n u k j‖^2)

def shellCut (x : Realized c) (m : ℝ) (u y : x.H.E) :=
  ∀ n, ∀ᵐ k ∂volume, ∀ j,
    let count := Finset.univ.filter (fun i => j i = sc ∧ frequency c (k i) ∈ Body.hardBand m)
    x.F.wave n y k j = if count.card = 8 then x.F.wave n u k j else 0

def annPart (x : Realized c) (v : x.H.E) (m : ℝ) (y : Space3)
    (f : Space3 → ℂ) (n : ℕ) (l : Shell n) (a : Spins n) :=
  Real.sqrt (n+1:ℝ) * ((c.length/(2*Real.pi))^(3/2:ℝ):ℝ) *
    ∫ k in {k | frequency c k ∈ Body.hardBand m},
      f (c.length • k) * cis (c.length*⟪y,k⟫_ℝ) *
        x.F.wave (n+1) v (Fin.cons k l) (Fin.cons sc a)

/-- Symmetrization and removal of the same vacuum cancel the commutator.
The average over six phases retains precisely terms of degree (1,1). -/
def shellRow (x : Realized c) (v : x.H.E) (m : ℝ) (y : Space3) (j : Fin 4) :=
  ∑' n, ∫ l : Shell n, ∑ a : Spins n,
    let read := fun f => annPart x v m y f n l a
    let p := read (fun k => -Complex.I*Real.sqrt (‖k‖/2))
    let q := fun i => read (fun k => Complex.I*k i/Real.sqrt (2*‖k‖))
    let r := ∑ i, (y i/‖y‖:ℝ)*q i
    let total := ∑ i, ‖q i‖^2
    ![‖p‖^2,total,total-‖r‖^2,2*(conj p*r).re] j

def shellReading (A : Occupation B) (b : Radius) (i : Bool) (h : R ≥ A.first)
    (y δ ε : ℝ) (f : ℝ → ℝ) :=
  let M := R*z B.pair F i y
  let V := actualAt A i h (R^3*y)
  clockAccess V R δ ∧ ∀ v, ‖v‖ = 1 →
    let u := ordinary x (V v)
    highScalars x R M u ≤ ENNReal.ofReal ((ε*R)^2) ∧
    ∃ z, shellCut x M u z ∧ 1-ε ≤ ‖z‖^2 ∧ ∀ j,
      let g := fun r : Space3 => f (‖r‖/M)*shellRow x z M r j
      Integrable g ∧ |(∫ r, g r)/M - ![(1/2:ℝ),1/2,0,1] j * f b.b| ≤ ε

end IdleLaw

end BH
end QG.ScalarModel
