import QG.ScalarModel.BlackHoles.Kinetic

/-! Volume V · One code on the entire launch space, classical communication cost,
conditional entropy and converse with a third marginal. -/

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

variable {I H K W : Hilbert}
def smallRank (ρ : State H) (s ε δ : ℝ) :=
  (∃ n, ∃ V : Iso (Dits n) H, Real.log n ≤ s+ε ∧ 1-δ ≤ (ρ.read (projector V)).re) ∧
    ∀ n, ∀ V : Iso (Dits n) H, Real.log n ≤ s-ε → (ρ.read (projector V)).re ≤ δ

def partnerSizes (J : Split H K W) (ρ : State W) (s v ε δ : ℝ) :=
  ∃ a b w u q m, Reduced J.left.pull ρ a ∧ Reduced J.right.pull ρ b ∧
    EntropyRead a w ∧ EntropyRead b u ∧ EntropyRead ρ q ∧ InformationRead J ρ m ∧
    |w-v*s| ≤ ε ∧ |u-s| ≤ ε ∧ |q-(1-v)*s| ≤ ε ∧ |q-u+v*s| ≤ ε ∧ |m-2*v*s| ≤ ε ∧
    smallRank a (v*s) ε δ ∧ smallRank b s ε δ ∧ smallRank ρ ((1-v)*s) ε δ

def code (J : Split H K W) (read : Pull I W) (s ε δ : ℝ) :=
  ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ |Real.log n-s| ≤ ε ∧ Real.log k ≤ ε ∧
    ∃ (Y : Hilbert) (T : Split (Dits n) (Dits n) Y)
      (send : Fin k → Operation H (Dits n)) (get : Fin k → Channel K (Dits n))
      (Φ : Channel W Y) (r : State Y),
      (∑ j, (send j).pull 1) = 1 ∧
      (∀ X Z, Φ.pull (T.left.pull X * T.right.pull Z) =
        ∑ j, J.left.pull ((send j).pull X) * J.right.pull ((get j).pull Z)) ∧
      BellState T r ∧ ErrorLE (read ∘ Φ.pull) (constantMap I r) δ

/-- Each branch can append and discard arbitrary private ancillas. Summing
the leaves retains the probability of success in the Bell test. -/
abbrev Reply (n : ℕ) (H K : Hilbert) :=
  Op (Dits n) → Op (Dits n) → List (Op H × Op K)

inductive Dialogue (n : ℕ) : (H K : Hilbert) → Reply n H K → Prop where
  | leaf {A B : Hilbert} (F : Channel A (Dits n)) (G : Channel B (Dits n)) :
      Dialogue n A B (fun U V => [(F.pull U,G.pull V)])
  | reject {A B : Hilbert} : Dialogue n A B (fun _ _ => [])
  | left {A B : Hilbert} {m : ℕ} (L : Fin m → Hilbert) (p : ∀ j, Operation A (L j))
      (cont : ∀ j, Reply n (L j) B) (all : ∀ j, Dialogue n (L j) B (cont j))
      (norm : (∑ j, (p j).pull 1) = 1) :
      Dialogue n A B (fun U V => (List.ofFn fun j =>
        (cont j U V).map (fun z => ((p j).pull z.1,z.2))).flatten)
  | right {A B : Hilbert} {m : ℕ} (L : Fin m → Hilbert) (p : ∀ j, Operation B (L j))
      (cont : ∀ j, Reply n A (L j)) (all : ∀ j, Dialogue n A (L j) (cont j))
      (norm : (∑ j, (p j).pull 1) = 1) :
      Dialogue n A B (fun U V => (List.ofFn fun j =>
        (cont j U V).map (fun z => (z.1,(p j).pull z.2))).flatten)

def converse (J : Split H K W) (ρ : State W) (s ε : ℝ) :=
  ∀ (A B C : Hilbert) (P : Split A W B) (S : Split A K C)
    (σ : State B) (τ : State C), Reduced P.right.pull σ ρ →
    (∀ U V, τ.read (S.left.pull U*S.right.pull V) =
      σ.read (P.left.pull U*P.right.pull (J.right.pull V))) →
    ∀ n : ℕ, s ≤ Real.log n → ∀ F, Dialogue n A K F →
      ((∑ i : Fin n, ∑ j : Fin n, ((F (mu i j) (mu i j)).map
        (fun z => τ.read (S.left.pull z.1 * S.right.pull z.2))).sum).re/n) ≤ ε

variable {C C' : ℝ} (E : Eye T R C C' none)
def bandStock (I : Finset Band) (d : ℝ) :=
  (∀ j ∈ I, ∀ k ∈ I, j ≠ k → Disjoint (closure j.range) (closure k.range)) ∧
    ∫⁻ k in (Set.Ioi (0:ℝ) \ ⋃ j ∈ I, j.range), ENNReal.ofReal
      (k^2*boson (Body.occupation (1/2) k)) ≤ ENNReal.ofReal d

def partnersAt (A : Occupation B) (p : Body.Calibration b) (i : Bool)
    (h : R ≥ A.first) (y ε δ : ℝ) (Z : Zone b) :=
  let V := actualAt A i h (R^3*y)
  let M := R*z B.pair F i y
  let s := volumeEntropy M
  ∃ (d : ℝ) (I : Finset Band), 0 < d ∧ d ≤ ε ∧ bandStock I d ∧
    ∃ (X : InteriorRead (x := x) p Z M R d I) (W : Hilbert)
      (J : Split x.H x.H W) (Φ Ψ : Channel x.H W),
      (∀ U V, Φ.pull (J.left.pull U*J.right.pull V) = X.real.pull U * E.lab.pull V) ∧
      (∀ U V, Ψ.pull (J.left.pull U*J.right.pull V) = X.read.pull U * E.trueRead.pull V) ∧
      ErrorLE (isometry V ∘ Φ.pull) (isometry V ∘ Ψ.pull) δ ∧
      code J (isometry V ∘ Φ.pull) (Z.share*s) (ε*R^2) δ ∧
      ∀ ρ, ∃ σ, Reduced (isometry V ∘ Φ.pull) ρ σ ∧
        partnerSizes J σ s Z.share (ε*R^2) δ ∧
        (Z.high = dagger b.b → converse J σ ((1-Z.share)*s + ε*R^2) ε)

def shellFraction (b : Radius) := 1-(b.b/dagger b.b)^3

theorem ballShare (Z : Zone b) (h : Z.low = 0) : Z.share = (Z.high/dagger b.b)^3 := by
  simp [Zone.share, h, div_pow]

end IdleLaw

end BH
end QG.ScalarModel
