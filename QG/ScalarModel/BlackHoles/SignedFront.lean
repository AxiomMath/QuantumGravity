import QG.ScalarModel.BlackHoles.FrontLaw

/-! Recovered prompt before modulation, signed phase and both approximation norms. See
Volume IV (5.21), `sp:IV:eq:signed-front-current`, and `sp:IV:eq:frontlimit`. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

variable {w : Field x} {f : Factors x} {F : Barrier} {B : BH.System w f J F}
namespace Front

def current (f : Wave) (v : ℝ) :=
  ∫ k in Set.Ioi (0:ℝ), 2*Real.sqrt (k/(4*Real.pi))*(cis (-k*v)*f k).re

def front (l : Tag) (g : Wave) (R a : ℝ) :=
  Real.sqrt (total l * prompt l / M l) * current g ((R*a-shift l)/M l)

def frontError (b : Pair J) (i : Bool) (R : ℝ) (l : Tag) (g : Wave) :=
  let a := b.ref i
  let d := fun t => front l g R t - deriv a.escape.out (t+a.evolution.launch 8)
  (∫⁻ t, ENNReal.ofReal (d t^2)) +
    ∫⁻ t, ∫⁻ u, ENNReal.ofReal (((d t - d u)/(t-u))^2)

variable {e : ℝ} {μ : Measure Mat3} {C : Centre}
structure Profile (a : Read B e μ C) where
  pick : ℕ → ℝ → Readout → Wave
  signed : ∀ j u z, z ≠ 0 → pick j u (-z) = -pick j u z
  unit : ∀ j u z, promptShape (pick j u z)
  finite : ∀ j, Set.Finite {g | ∃ u z, g = pick j u z}
  measurable : ∀ j k, Measurable (fun z : ℝ × Readout => pick j z.1 z.2 k)
  typical : ∀ i, rapid atTop id fun R => (distribution a i R).real {q | ¬q.2.1 ∨ q.2.2 = 0}
  approximates : ∀ i, Tendsto (fun R =>
    ∫⁻ q, frontError B.pair i R q.1
      (pick q.1.1 (M q.1/r q.1.1) ((Real.sqrt 2/r q.1.1) • q.2.2)) ∂distribution a i R)
    atTop (𝓝 0)

variable {a : Read B e μ C} (P : Profile a)
def pulse (l : Tag) (z : Readout) :=
  P.pick l.1 (M l/r l.1) ((Real.sqrt 2/r l.1) • z)

def displacement (l : Tag) (z : Readout) :=
  dilate (length c (M l)) (promptWave l (pulse P l z) B.H)

/-- At startup the optical delay is off. Specify the coherent
component relative to the centred outgoing scalar before free flight. -/
def atStart {R : ℝ} {l : Tag} (b : Recoil x R l) (z : Readout) :=
  ∃ v, b.Φ 0 = x.F.D (displacement P l z) v ∧
    ∀ g, Annular g → ScalarOnly g → v ∈ (w.freeΦ g).operator.domain ∧ rawMean (w.freeΦ g) v = 0

theorem opposite (l : Tag) (z : Readout) (h : (Real.sqrt 2/r l.1) • z ≠ 0) :
    pulse P l (-z) = -pulse P l z := by
  unfold pulse
  rw [smul_neg, P.signed _ _ _ h]

end Front

end BH

end QG.ScalarModel
