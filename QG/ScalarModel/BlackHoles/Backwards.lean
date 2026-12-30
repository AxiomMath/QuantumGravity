import QG.ScalarModel.BlackHoles.Watt

/-! Volume V · Return the full stationary array to a visit. The total level in the passive
matrix changes when a quantum is raised or lowered. -/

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

variable {s : Setting} (P : Opening B s)
structure Configuration where
  residual : ℕ
  mark : ℕ
  returning : Word
  escaping : Word

def Configuration.total (r : Configuration) :=
  r.residual + index r.returning + index r.escaping

def Configuration.accepted (r : Configuration) (l : Finset Bin) (C : ℕ) :=
  r.total ≤ C ∧ part r.escaping l ∧ part r.returning l ∧
    r.mark < IdleLaw.residual P.d l r.residual

def Configuration.lower (r : Configuration) (outside : Bool) (j : Bin) :=
  if outside then {r with escaping := r.escaping-Finsupp.single j 1}
  else {r with returning := r.returning-Finsupp.single j 1}

def passiveEntry {s : Setting} {F : Barrier} (l : Finset Bin) (r t : Configuration) :=
  if (r.residual,r.mark,r.returning+r.escaping) = (t.residual,t.mark,t.returning+t.escaping) then
    ∏ j ∈ l, Driven.passive (scattering F j.1 (mass s t.total*mass s j.2))
      (t.returning j) (t.escaping j) (r.escaping j)
  else 0

def post (l : Finset Bin) (r : Configuration)
    (v : P.walk.slot.rem.E) :=
  let m := r.residual+index r.returning
  let k := P.gates.slots.label l m r.returning r.mark
  if h : k < dimension P.d m ∧ ∀ j ∈ r.escaping.support, 0 < j.2 then
    P.walk.body m ⟨k,h.1⟩ (P.walk.S (P.walk.slot.V ⟨r.escaping,h.2⟩ v))
  else 0

structure Inversion (P : Opening B s) where
  bins : Finset Bin
  upper : bins = P.gates.slots.I P.initial
  ceiling : ℕ
  room : 3*P.initial < ceiling ∧ (ceiling:ℝ) ≤ r s.1^4
  S : Op P.walk.K
  mix : ∀ t, t.accepted P bins ceiling → ∀ v,
    HasSum (fun r : Configuration => if r.accepted P bins ceiling then
      passiveEntry (F := F) (s := s) bins r t • post P bins r v else 0) (S (post P bins t v))
  lower : Bool → Bin → Op P.walk.K
  action : ∀ t, t.accepted P bins ceiling → ∀ j ∈ bins, ∀ a v,
    lower a j (post P bins t v) =
      Real.sqrt ((if a then t.escaping else t.returning) j) • post P bins (t.lower a j) v
  failure : ∀ v, (∀ r, r.accepted P bins ceiling → ∀ u, ⟪post P bins r u,v⟫_ℂ = 0) →
    S v = 0 ∧ ∀ a j, lower a j v = 0

inductive Arm where | A | B | C | D
  deriving DecidableEq
abbrev Act := Option (Arm × Bool)
abbrev Site := ℕ × Bin
variable {P} (G : Inversion P)
def axisOp (j : Bin) (a : Arm) :=
  match a with
  | .A => G.S*G.lower false j*G.S.adjoint
  | .B => G.S*G.lower true j*G.S.adjoint
  | .C => G.lower false j
  | .D => G.lower true j

def rewound (a : ℕ) :=
  (unitaryOp P.walk.U^(a+1)).comp
    P.walk.out.symm.toLinearIsometry.toContinuousLinearMap

def back (j : Site) (b : Act) : Op x.H :=
  match b with
  | none => 1
  | some (a,up) =>
      let U := rewound (P := P) j.1
      let O := axisOp G j.2 a
      U.adjoint.comp ((if up then O.adjoint else O).comp U)

def responseRow (F : Barrier) (i : ModeIndex) (z : ℝ) : Arm → Fin 2 → ℂ
  | .A => ![1,0]
  | .B => ![0,1]
  | .C => scattering F i z 0
  | .D => scattering F i z 1

def correlation (F : Barrier) (i : ModeIndex) (z : ℝ) : Act → Act → ℂ
  | none,none => 1
  | some (a,false),some (b,false) =>
    let f := responseRow F i z
    conj (f a 0)*f b 0*thermal z
  | some (a,true),some (b,true) =>
    let f := responseRow F i z
    f a 0*conj (f b 0)*(1+thermal z)+f a 1*conj (f b 1)
  | _,_ => 0

theorem complexPhase (i : ModeIndex) (z : ℝ) :
    correlation F i z (some (.C,false)) (some (.D,false)) =
      conj (scattering F i z 0 0)*scattering F i z 1 0*thermal z := rfl

end IdleLaw

end BH
end QG.ScalarModel
