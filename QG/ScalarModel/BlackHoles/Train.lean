import QG.ScalarModel.BlackHoles.RecordTape

/-! Volume IV · A finite packet train, compact physical axes, flags, inside memory,
distillation and both spectral ranks. -/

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

open RecordTape
structure BandPackets where
  g : ℝ → ℝ
  sep : ℝ
  positive : 0 < sep ∧ positiveBand (fun t => ↑(g t))
  spacing : ∀ n : ℤ, (∫ k, (g k)^2*cis (k*n*sep)) = if n = 0 then 1 else 0

def bandWave (G : BandPackets) (j : ℕ) : Wave :=
  fun k => cis (-k*j*G.sep)*G.g k

variable {T : ℝ}
structure Train (B : BH.System w f J F) (i : Bool) (r : Radius) (T R C : ℝ) where
  tape : Tape
  cuts : Marginals tape
  n : ℕ
  bands : Fin n → BandPackets
  apart : Pairwise fun a b => Disjoint (tsupport (bands a).g) (tsupport (bands b).g)
  address : Fin tape.n ↪ ModeIndex × Fin n × ℕ
  dated : ∀ j, tape.time j ∈ Set.Icc 0 T ∧
    tape.time j = T-(address j).2.2*(bands (address j).2.1).sep/R^2
  external : Channel x.H tape.H
  outerAccess : Accessible (supportedLabels x {p | 3*R*c.length < ‖p‖ ∧
    ‖p‖ < C*R^3*c.length}) external.pull
  interior : ℕ
  body : Channel x.H (Dits interior)
  internal : Accessible (inside x (within B r i R (T*R^3))) body.pull
  joint : Hilbert
  bank : Split tape.H (Dits interior) joint
  channel : Channel x.H joint
  jointRead : ∀ P Q, channel.pull (bank.left.pull P * bank.right.pull Q) =
    external.pull P * body.pull Q

variable {b : Radius} {C : ℝ} (D : Train B i b T R C)
def Train.wave (j : Fin D.tape.n) :=
  let a := D.address j
  dilate (length c R) (mode B.H a.1 (bandWave (D.bands a.2.1) a.2.2))

def Train.transfers (U : Iso Letters x.H) (ε : ℝ) :=
  ∃ (A : OscFrame w (Fin D.tape.n)) (Φ : Channel x.H D.tape.H),
    (∀ i, normAmp (A.q i - (Real.sqrt 2)⁻¹ • D.wave i) +
      normAmp (A.p i - (Complex.I/Real.sqrt 2) • D.wave i) ≤ ε) ∧
    (∀ y z : D.tape.String, (∀ i, (y i).val+1 < D.tape.digits i ∧
        (z i).val+1 < D.tape.digits i) →
      Φ.pull (mu y z) = (A.V (fun i => (y i).val)).toContinuousLinearMap.comp
        (A.V (fun i => (z i).val)).toContinuousLinearMap.adjoint) ∧
    (∃ Q : Op D.tape.H, Q = (∑ y : D.tape.String, if ∃ i, (y i).val+1 = D.tape.digits i then diag y else 0) ∧
      ∀ v, ‖v‖ = 1 → (ev (U v) (Φ.pull Q)).re ≤ ε) ∧
    ErrorLE (isometry U ∘ D.external.pull) (isometry U ∘ Φ.pull) ε

def Train.occupied (U : Iso Letters x.H) (n : ℕ) (ε : ℝ) :=
  D.transfers U ε ∧
  (∀ ρ : State Letters, ∃ τ, Reduced (isometry U ∘ D.channel.pull) ρ τ ∧
    prefixSizes D.cuts D.bank τ (oldEntropy B.pair F i) T R ε n ∧
    (Pure ρ → distill D.bank τ (oldEntropy B.pair F i T * R^2) ε (ε*R^2))) ∧
  ∃ τ, VacuumRestriction x D.channel.pull τ ∧ prefixSizes D.cuts D.bank τ 0 T R ε n

def subspaces (B : BH.System w f J F) (i : Bool) (T ε δ : ℝ) (U : Iso Letters x.H)
    (R : ℝ) :=
  ∃ D : Sides x R, typical D U (oldEntropy B.pair F i T) ε δ

def ReceiverTests (A : Occupation B) (b : Radius) :=
  ∀ i, ∀ T ∈ Set.Ioo 0 (sourceEnd B.pair i), ∃ C > 2*T+2,
    ∃ (D : ∀ R ≥ A.first, Train B i b T R C),
      (∀ j, ∀ᶠ R in atTop, ∀ h, j ∈ Set.range (fun k => ((D R h).address k).1)) ∧
      (∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ h, ∀ y ∈ Set.Icc 0 T,
        ∃ j, |(D R h).tape.time j-y| ≤ ε) ∧
      ∀ n, ∀ ε > (0:ℝ), ∀ q > (0:ℝ), ∀ᶠ R in atTop, ∀ h,
        let V := (A.cols i R h).atTime (T*R^3)
        (D R h).occupied V n ε ∧ subspaces B i T ε (R^(-q)) V R

end BH
end QG.ScalarModel
