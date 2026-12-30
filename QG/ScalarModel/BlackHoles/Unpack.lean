import QG.ScalarModel.BlackHoles.Snapshot

/-! Volume V · Inverse radial assignment and calibration of the travel and grid arms by
their quadratic forms. -/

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

variable (N : Link D L) (s : Live B)
def residualWave (z : Slot) (g h : Mat3) (k : Space3) (ζ : ℝ) (a : Shape41)
    (v : x.H.E) :=
  ((N.source s).pack z).adjoint ((N.image s).view z g h k ζ a v)

def unpack (z : Slot) (g h : Mat3) (k : Space3) (η : ℝ) (v : x.H.E) :=
  let P := T.atKey s
  let w := fun ζ a => residualWave N s z g h k ζ a v
  match z with
  | .resident _ _ _ =>
    ∑ j, ∑ l, P.packed.v j l η • (∫ ζ, ∫ a, conj (P.packed.pulse j ζ*P.packed.digit j l a) • w ζ a)
  | .departed _ t =>
    ∫ a, conj (clockLeave P.d t η*(N.source s).emptyShape t a) • w η a

def restPrice (z : Slot) (g h : Mat3) (k : Space3) (η : ℝ) (v : x.H.E)
    (F : ℝ → ℝ → ℝ) :=
  let u := unpack N s z g h k η v
  ∫ E, F η (E/c.mass) ∂x.F.energy.law u

def inPosition (z : Slot) (g h : Mat3) (k : Space3) (u : ℝ) (v : x.H.E) :=
  let P := T.atKey s
  let w := ((2*Real.pi)^2)⁻¹ •
    ∫ l, ∫ η, cis (u*η + ⟪k,l⟫_ℝ) • unpack N s z g h l η v
  (P.join.mix (u-opens s.val)).adjoint (restore x 0 (-k) w)

def gridPrice {R : ℝ} (g : Mat3) (_u : ℝ) (v : (T.atKey s).join.total.E) :=
  let P := T.atKey s
  let Q := x.F.energy.bounded fun e => ↑(min (R^5) (max 0 (e/c.mass)))
  let U := (N.source s).rotate g
  let D := P.walk.energy.bounded (fun e => ↑(min (R^5) (max 0 e)))
  let A := isometry P.walk.empty D
  (ev v (P.join.joint.left.pull Q + P.join.joint.right.pull (pullOp U.symm A))).re

variable {N} (E : Balance N R)
def unpackCalibration :=
  ∀ s : Live B, BH.active R s.val.1 → ∀ v, (N.image s).focus v = v →
    ∀ m, let w := E.atom s m (E.V v)
         let J := fun f : ℝ → ℝ → ℝ =>
           ∑' z : Slot, if z.amount = m then
             ∫ g, ∫ h, ∫ k, ∫ η, restPrice N s z g h k η v f
               ∂volume ∂volume ∂(T.atKey s).frame.μ ∂(T.atKey s).frame.μ else 0
         (ev w E.η).re = J (fun e _ => min (R^5) (max 0 e)) ∧
         (ev w E.waves).re = J (fun _ e => min (R^5) (max 0 e)) ∧
         (0 < m → (ev w E.grid).re =
            ∑' z : Slot, if z.amount = m then
              ∫ g, ∫ h, ∫ k, ∫ u, gridPrice (R := R) N s g u (inPosition N s z g h k u v)
                ∂volume ∂volume ∂(T.atKey s).frame.μ ∂(T.atKey s).frame.μ else 0)

end IdleLaw

end BH
end QG.ScalarModel
