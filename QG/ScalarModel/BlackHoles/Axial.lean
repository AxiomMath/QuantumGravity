import QG.ScalarModel.BlackHoles.MassLoss

/-! Volume IV · Five magnetic components, odd master pairs, the finite symplectic exchange
and the three occupied columns. -/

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

abbrev Letters := Dits 3
def angularIndex (m : Fin 5) : ModeIndex := ⟨.odd,2,m,fun _ => le_rfl⟩
def trappedTime (B : BH.System w f J F) (i : Bool) (R : ℝ) :=
  let y := (B.pair.ref i).evolution.launch
  R*(y (3/2)-y 8)
def graph (B : BH.System w f J F) (i late : Bool) :=
  let y := (B.pair.ref i).evolution
  y.D (y.launch (if late then 3/2 else 8))

structure Strip (B : BH.System w f J F) where
  a : ℝ
  b : ℝ
  β : ℝ → ℝ
  profile : B.pair.width < a ∧ a < b ∧ (∀ n : ℕ, ContDiff ℝ n β) ∧
    tsupport β ⊆ Set.Ioo a b ∧ (∫ v, β v^2) = 1
  collar : ∃ d > (0:ℝ), ∀ i t, ∀ v ∈ Set.Icc a b,
    let y := graph B i t
    ∃ ρ > (0:ℝ), (y.vr ρ).1 = v ∧ (if t then
      (y.vr ρ).2 + d ≤ 2*(B.pair.ref i).g.m (y.vr ρ) else 8+d ≤ (y.vr ρ).2)

def master (L : Strip B) (i t : Bool) (κ : ℝ) (p : Bool) (ρ : ℝ) :=
  let u := ((graph B i t).vr ρ).1
  L.β u / Real.sqrt κ * if p then Real.sin (κ*u) else Real.cos (κ*u)

def oddRaw (L : Strip B) (i t : Bool) (κ : ℝ) (m : Fin 5) (p : Bool) : Amp :=
  let d := graph B i t
  let C := polarA units 6
  let γ := units.gamma
  let u := master L i t κ p
  let v := fun ρ => (d.vr ρ).1
  let a := fun ρ => (d.vr ρ).2
  let h := fun (f : ℝ → ℝ) (x : Space3) => angularTensor B.H (angularIndex m) x
    (0,f ‖x‖/‖x‖^2,0,deriv f ‖x‖/2)
  let F := fun ρ => -4*a ρ*deriv u ρ/(C*κ^2*deriv v ρ^2)
  let G := fun ρ => 4*a ρ*u ρ/(2*C*γ*(a ρ/ρ)^2)
  fun k => Sum.elim (fun j =>
    (‖k‖*ttTransform (h F) k j.1 j.2/Real.sqrt (2*γ) +
      Complex.I*Real.sqrt (2*γ)*ttTransform (h G) k j.1 j.2)/Real.sqrt (2*‖k‖)) (fun _ => 0)

abbrev Frame5 := Fin 5 → Bool → Amp
def skew (u v : Amp) := 2*(pairAmp u v).im
def oddAxes (L : Strip B) (i t : Bool) (κ : ℝ) : Frame5 :=
  fun j p =>
    let a := oddRaw L i t κ j
    (Real.sqrt (skew (a false) (a true)))⁻¹ • a p
def canonical (a : Frame5) := Shift (fun i => a i false) (fun i => a i true)
def crossProjection (a b : Frame5) (u : Amp) :=
  ∑ i, (skew u (b i true) • a i false + skew (b i false) u • a i true)

def symplecticSwap (a b : Frame5) (u : Amp) :=
  u + crossProjection b a u - crossProjection a b u -
    crossProjection a a u - crossProjection b b u

def chosenBandwidth (B : BH.System w f J F) (R : ℝ) :=
  sInf (B.clock.s.band '' {j | active R j})
def carrier (B : BH.System w f J F) (R : ℝ) := Real.sqrt (chosenBandwidth B R)

structure Columns (L : Strip B) (i : Bool) (R κ : ℝ) where
  positive : 0 < R ∧ 0 < κ
  rails : Fin 2 ↪ Fin 5
  standard : Frame5
  orthogonal : canonical standard ∧ ∀ j p, standard j true = Complex.I • standard j false ∧
    ∀ m q, pairAmp (standard j p) (oddAxes L i false κ m q) = 0
  physical : OscFrame w (Fin 5)
  terminal : ∀ j, physical.q j = dilate (length c R) (oddAxes L i true κ j false) ∧
    physical.p j = dilate (length c R) (oddAxes L i true κ j true)
  initial : canonical (oddAxes L i false κ)
  change : Unitary x.H x.H
  exchange : ∀ u, Amplitude u → ∀ v, change (x.F.D u v) =
    x.F.D (symplecticSwap standard (oddAxes L i false κ) u) (change v)
  one : Fin 2 → x.H.E
  wave : ∀ j, (∀ n, n ≠ 1 → x.F.wave n (one j) =ᵐ[volume] 0) ∧
    ∀ᵐ k ∂volume, ∀ a, x.F.wave 1 (one j) k a =
      Real.sqrt 2 * standard (rails j) false (k 0) (a 0)
  enter : Iso Letters x.H
  bare : enter (ket 0) = input B i R
  axial : ∀ j, enter (ket j.succ) = load (B.pair.ref i) w R 8
    (x.J (x.F.scaling (length c R) (change (one j))))
  lift : Iso Qubit Letters
  pair : ∀ j, lift (ket j) = ket j.succ

variable {L : Strip B} (A : Columns L i R κ)
def Columns.atTime (t : ℝ) := (elapsed x t).toLinearIsometry.comp A.enter
def Columns.bit (t : ℝ) := (A.atTime t).comp A.lift
def Columns.trapped := A.bit (trappedTime B i R)
def Columns.algebra := A.physical.axes (Set.range A.rails)

def opDistance {A H : Hilbert} (U V : Iso A H) (δ : ℝ) :=
  ∀ v, ‖v‖ ≤ 1 → ‖U v - V v‖ ≤ δ

def factorsThrough {A H : Hilbert} (U : Iso A H) (M : Algebra H) (δ : ℝ) :=
  ∃ (L K : Hilbert) (J : Split L K H) (V : Iso A L) (o : K.E),
    Set.range J.left.pull ⊆ M ∧ ‖o‖ = 1 ∧
    ∀ v, ‖v‖ ≤ 1 → ‖U v - J.pair (V v) o‖ ≤ δ

def Capture (δ dE : ℝ) :=
  (∀ v, ‖v‖ = 1 → |measuredEnergy x (A.bit 0 v) - measuredEnergy x (input B i R)| ≤ dE) ∧
  factorsThrough A.trapped A.algebra δ ∧
  RestrictedPrivacy (isometry A.trapped) (commutant A.algebra) (2*δ)

structure Occupation (B : BH.System w f J F) where
  strip : Strip B
  first : ℝ
  floor : 1 < first
  cols : ∀ i, ∀ R ≥ first, Columns strip i R (carrier B R)
  fixed : ∀ᶠ k in atTop, ∀ᶠ R in atTop, ∀ i, Nonempty (Columns strip i R k)
  bandwidth : big atTop (fun R => 1+Real.log R) (chosenBandwidth B) ∧
    subpower atTop id (chosenBandwidth B) 0

def CaptureTests (A : Occupation B) :=
  ∃ C > (0:ℝ), ∀ ε > (0:ℝ),
    (∀ᶠ R in atTop, ∀ h i, Capture (A.cols i R h)
      (C*(carrier B R)^(-1/2:ℝ)+R^(-1+ε)) (R^(-1+ε))) ∧
    ∀ᶠ k in atTop, ∀ η > (0:ℝ), ∀ᶠ R in atTop, ∀ i,
      ∃ z : Columns A.strip i R k, Capture z (C*k^(-1/4:ℝ)+η) (R^(-1+ε))

end BH
end QG.ScalarModel
