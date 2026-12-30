import QG.ScalarModel.BlackHoles.BinnedClock

/-! Volumes IV and V · Joined high clock. The regular energy and the trigger are distinct
self-adjoint operators. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable {s : Schedule} (d : Compression x J s)
def bandProject (j : ℕ) := d.C.P (Set.Icc (r j/2) (2*r j)) * d.P
def window (j : ℕ) := d.C.bounded (fun a => ↑(s.χ j a))
def triggerOp (j i : ℕ) :=
  let E := bandProject d j
  let A := x.F.energy.bounded fun v => ↑(s.q (v/(c.mass*r i*s.Λ i)))
  E * window d i * d.P * A * d.P * window d i * E

structure Line where
  H : Hilbert
  Y : H.E → Wave
  inner : ∀ v w, MemLp (Y v) 2 volume ∧ ⟪v,w⟫_ℂ = ∫ u, conj (Y v u)*Y w u
  complete : ∀ f : Wave, MemLp f 2 volume → ∃ v, Y v =ᵐ[volume] f
  X : Spectrum H
  P : Spectrum H
  position : ∀ A, MeasurableSet A → ∀ v, Y (X.P A v) =ᵐ[volume] A.indicator (Y v)
  momentum : ∀ t v, Y (P.bounded (forward 1 t) v) =ᵐ[volume] fun y => Y v (y-t)

def truncations (L : Line) (s : Schedule) (w : Wave) (y : ℕ → L.H.E) :=
  let ℱ := fun k => ∫ u, cis (-k*u)*w u
  (∀ n : ℕ, ContDiff ℝ n w) ∧ Function.Even w ∧ (∀ u, (w u).im = 0) ∧
    (∫ u, ‖w u‖^2) = 1 ∧ Integrable w ∧
    (∀ n : ℕ, ContDiff ℝ n ℱ) ∧ tsupport ℱ ⊆ Set.Ioo (-1/2) (1/2) ∧
    ∀ j, ‖y j‖ = 1 ∧ ∃ (p : ℝ → ℝ) (C : ℝ), 0 < C ∧ step p (1/8) (1/4) ∧
      L.Y (y j) =ᵐ[volume] fun u => (C*(1-p (|u|/Δ s j))) • w u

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
end QG.ScalarModel
