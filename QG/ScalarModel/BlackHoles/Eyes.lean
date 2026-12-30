import QG.ScalarModel.BlackHoles.Listen

/-! Volume V · Spectral receiver, ceiling, fixed default and repeated fresh trials with a
common aperture. -/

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

structure BankMode (x : Realized c) where
  n : ℕ
  f : Fin n → Amp
  orth : (∀ i, Amplitude (f i)) ∧ ∀ i j, pairAmp (f i) (f j) = if i=j then 1 else 0

def BankMode.P (D : BankMode x) (g : Amp) := ∑ i, pairAmp (D.f i) g • D.f i
def BankMode.extract (D : BankMode x) (L : ℕ) (Φ : Pull x.H x.H) :=
  let Q := x.F.number.P (Set.Icc 0 (L:ℝ))
  IsChannel Φ ∧ ∃ V : Channel x.H x.H,
    (∀ f, Amplitude f → V.pull (unitaryOp (x.F.D f)) =
      Real.exp (-(normAmp (f-D.P f))^2/2) • unitaryOp (x.F.D (D.P f))) ∧
    ∀ B, Φ B = pullOp x.J.symm (V.pull (Q*B*Q + ev x.o B • (1-Q)))

def edge (R : ℝ) (τ : Option ℝ) :=
  match τ with | none => R^(13/8:ℝ) | some u => R^(1+u/4)
def angularLimit (R : ℝ) (τ : Option ℝ) := R^(τ.getD 1/16)
def lagCost (τ : Option ℝ) := match τ with | none => (3:ℝ)/4 | some u => 3*u/8

def fills (x : Realized c) (H : Harmonics) (K : ℝ) (Q : Wave → Wave) (D : BankMode x) :=
  (∀ i, ∃ (j : ModeIndex) (f : Wave), (j.degree:ℝ) ≤ K ∧ MemLp f 2 volume ∧
    D.f i =ᵐ[volume] dilate c.length (mode H j (Q f))) ∧
  ∀ j : ModeIndex, (j.degree:ℝ) ≤ K → ∀ f, MemLp f 2 volume → (∀ᵐ h ∂volume, h ≤ 0 → f h = 0) →
    let v := dilate c.length (mode H j (Q f))
    D.P v =ᵐ[volume] v

structure Eye (T : Table B) (R C C' : ℝ) (τ : Option ℝ) where
  χ : ℝ → ℝ
  Q : Wave → Wave
  band : positiveBand (fun k => ↑(χ k)) ∧ (∀ k, χ k ∈ Set.Icc 0 1)
  wide : ∀ s : Live B, active R s.val.1 →
    let P := T.atKey s
    (∀ h ∈ tsupport P.join.χ, χ h = 1) ∧
    ∀ j ∈ P.gates.slots.I P.initial, ∀ h ∈ tsupport (port P.d j.2 0), χ h = 1
  mask : speedCut χ (Set.Icc (2*edge R τ) ((C+4)*R^3)) Q
  modes : BankMode x
  covers : fills x B.H (angularLimit R τ) Q modes
  trueRead : Channel x.H x.H
  limit : modes.extract ⌈R^5⌉₊ trueRead.pull
  lab : Channel x.H x.H
  access : Accessible (shell x (edge R τ) (C'*R^3)) lab.pull
  short : Wave → Wave
  localQ : speedCut χ (Set.Icc (-2*edge R τ) (6*edge R τ)) short
  rest : BankMode x
  missed : ∀ j : ModeIndex, (j.degree:ℝ) ≤ angularLimit R τ →
    ∀ f, MemLp f 2 volume → (∀ᵐ h ∂volume, h ≤ 0 → f h = 0) →
    let v := dilate c.length (mode B.H j (short f-Q (short f)))
    rest.P v =ᵐ[volume] v

variable {C C' : ℝ} {τ : Option ℝ} (E : Eye T R C C' τ)
def rankCost (n N : ℕ) := Real.log ((n+N).choose n : ℝ)
def Eye.small (ε : ℝ) (j : ℕ) :=
  rankCost E.rest.n ⌈R^5⌉₊ ≤ R^(lagCost τ+ε) ∧
  tsupport E.χ ⊆ Set.Icc (R^(-1-ε)) (R^(-1+ε)) ∧
  ∀ k, ‖iteratedDeriv j E.χ k‖ ≤ R^((j:ℝ)+ε)

def received {K H : Hilbert} (Φ : Pull K H) (ρ : State K) (s : ℝ) :=
  ∃ σ, Reduced Φ ρ σ ∧ EntropyRead σ s

def onSurface (E : Eye T R C C' τ) (A : Occupation B) (i : Bool) (h : R ≥ A.first) (t : ℝ) :=
  isometry (actualAt A i h t) ∘ E.lab.pull

def now (A : Occupation B) (i : Bool) (h : R ≥ A.first) (ε q : ℝ) :=
  (∃ σ s, VectorInput E.lab.pull x.o σ ∧ EntropyRead σ s ∧ s ≤ R^(-q)) ∧
  ∀ t ∈ Set.Icc (startTime B R) (C*R^3),
    ErrorLE (onSurface E A i h t)
      (isometry (actualAt A i h t) ∘ E.trueRead.pull) (R^(-q)) ∧
    ∀ ρ, ∃ s, received (onSurface E A i h t) ρ s ∧
      |s/R^2-curve B.pair F i (t/R^3)| ≤ ε

end IdleLaw

end BH
end QG.ScalarModel
