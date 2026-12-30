import QG.ScalarModel.BlackHoles.Clock
import QG.Canonical.BlackHoles.RegularEnergy

/-! Use the smooth count cutoff at scale r² on each side of the fraction measurement. Keep
both active-energy compressions. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section BinnedClock
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

variable {H : ℕ → Hilbert} (B : ∀ j, Spectrum (H j)) (f : Factors x)
variable (V : ∀ j, Iso (H j) x.H) (u v : ∀ j, (H j).E)

/-- Partial placements are required to be isometric on the occupied
ranges only. The inactive and remaining number components are orthogonal
to each other and to the entire active clock. -/
def splitEntry (d : Compression x J s) (enter : ℕ → x.H.E → x.H.E) :=
  let first := d.guard.rows 0
  let low := d.C.bounded (fun t => ↑(s.lowχ t))
  ∃ U : ℕ → Op x.H,
    let row := fun i v => match i with
      | 0 => low (first v)
      | i+1 => d.guard.rows (i+1) v
    (∀ i v, d.guard.Pg v = v → ‖U i (row i v)‖ = ‖row i v‖) ∧
    (∀ i j, i ≠ j → ∀ a b, ⟪U i a,U j b⟫_ℂ = 0) ∧
    (∀ i j, s.floor ≤ j → ∀ a b, ⟪U i a,V j b⟫_ℂ = 0) ∧
    ∀ v, d.guard.Pg v = v →
      ∃ a b, HasSum (fun j => enter j (first v)) a ∧ HasSum (fun i => U i (row i v)) b ∧
        f.placement v = a+b

end BH

end BinnedClock

section Clock
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable {s : Schedule} (d : Compression x J s)
def bandProject (j : ℕ) := d.C.P (Set.Icc (r j/2) (2*r j)) * d.P
def window (j : ℕ) := d.C.bounded (fun a => ↑(s.χ j a))
def triggerOp (j i : ℕ) :=
  let E := bandProject d j
  let A := x.F.energy.bounded fun v => ↑(s.q (v/(c.mass*r i*s.Λ i)))
  E * window d i * d.P * A * d.P * window d i * E

def highGenerator {H : Hilbert} (j : ℕ) (L : Line) (A : Split x.H L.H H)
    (Q : Op x.H) (B : Spectrum H) :=
  let E := bandProject d j
  let Ce := d.C.bounded (fun u => ↑(min (2*r j) (max (r j/2) u))) * E + r j • (1-E)
  let clock := A.right.pull (L.P.bounded fun p => ↑(s.B p))
  let pos := fun f : ℝ → ℝ => A.right.pull (L.X.bounded fun u => ↑(f (|u|/Δ s j)))
  let q := pos s.q
  let T := A.left.pull Q
  let H₀ := A.left.pull Ce + clockSpeed s j •
    (T*clock+(1-T)*((2:ℝ)⁻¹ • (q*clock+clock*q)))
  let a := pos fun t => Real.cos (Real.pi*s.b t/2)
  let b := pos fun t => Real.sin (Real.pi*s.b t/2)
  (∀ v, HasSum (fun i => triggerOp d j i v) (Q v)) ∧
    ∃ D : Spectrum H,
      (∀ t v w, D.bounded (forward 1 t) (A.pair v w) =
        A.pair (E (d.C.bounded (forward 1 t) v) + forward 1 t (r j) • ((1-E) v))
          (L.P.bounded (forward 1 (clockSpeed s j*t)) w)) ∧
      B.operator = everywhere (a*H₀*a +
        b * D.bounded (fun t => ↑(r j*s.clip (t/r j))) * b) ∧
      B.P (Set.Icc (r j/3) (3*r j)) = 1

/-- Entry follows the number isometry. The clock comparison acts on
the whole extended graph, including the outgoing multiplicities. -/
structure HighClock (x : Realized c) (f : Factors x) (J : ℝ) where
  s : Schedule
  scales : mesh s
  data : Compression x J s
  line : Line
  w : Wave
  y : ℕ → line.H.E
  initial : truncations line s w y
  H : ℕ → Hilbert
  join : ∀ j, Split x.H line.H (H j)
  block : ∀ j, Spectrum (H j)
  clock : ∀ j ≥ s.floor, ∃ Q, highGenerator data j line (join j) Q (block j)
  put : ∀ j, Iso (H j) x.H
  separate : ∀ i j, i ≠ j → ∀ u v, ⟪put i u,put j v⟫_ℂ = 0
  entry : splitEntry f put data (fun j v => put j ((join j).pair (window data j v) (y j)))
  reflection : ∀ j ≥ s.floor, ∀ a, ∃ b, (line.Y b =ᵐ[volume] fun u => conj (line.Y a (-u))) ∧
    ∀ v, data.P v = v → bandProject data j v = v →
      x.θ.boundary.symmetry.mate (put j ((join j).pair v a)) =
        put j ((join j).pair (x.θ.boundary.symmetry.mate v) b)
  moves : wholeClock block f put s.floor

end BH

end Clock

end QG.Canonical
