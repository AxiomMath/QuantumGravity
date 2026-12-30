import QG.ScalarModel.BlackHoles.Backwards

/-! Volume V · Interference on the recovered array, including adjoints, different sites and
both stationary pressure subtractions. -/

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

variable {s : Live B} {Z : Sorted N A i h}
def window (Z : Sorted N A i h) (s : Live B) (y : ℝ)
    (I : Band) (p : Site) :=
  p.2 ∈ (T.atKey s).gates.slots.I (T.atKey s).initial ∧
    |openingDate Z s p.1-R^3*y| ≤ R^(3/2:ℝ) ∧ R*mass s.val p.2.2 ∈ I.range

def annihilates (x : Realized c) (g : Amp) (n : ℕ) (U : Op x.H) :=
  ∀ f h, Amplitude f → Amplitude h →
    ⟪x.F.expVec f,U (x.F.expVec h)⟫_ℂ =
      pairAmp g h * ∑ j ∈ Finset.range n, pairAmp f h ^ j / j.factorial

def interference (Z : Sorted N A i h) (s : Live B)
    (Y : Inversion (T.atKey s)) (p r : Site) (a b : Act) (u v : Letters.E) :=
  ⟪Z.branch s u, (Z.leg s true).pull ((back Y p a).adjoint * back Y r b) (Z.branch s v)⟫_ℂ

def reflected (Z : Sorted N A i h) (d ε δ : ℝ) (I : Band) :=
  ∃ Y : ∀ s : Live B, Inversion (T.atKey s),
    ∀ v, ‖v‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → ∀ y ∈ interior B.pair F i d, ∀ a b,
    ∀ p r : Live B → Site, ∀ S ⊆ Z.settings,
    (∀ s ∈ S, window Z s y I (p s) ∧ window Z s y I (r s)) →
    (∑ s ∈ S,
      let k := R*mass s.val (p s).2.2
      let Q := correlation F (p s).2.1 (z B.pair F i y*k)
      let target := if (p s = r s ∨ a = none ∨ b = none) then Q a b else 0
      ‖interference Z s (Y s) (p s) (r s) a b u v -
        target * ⟪Z.branch s u,Z.branch s v⟫_ℂ‖) ≤
          (if (a = none) ≠ (b = none) ∨ (∀ s ∈ S, p s ≠ r s) then δ else ε) ∧
    ∃ D : Live B → Op x.H, (∀ s ∈ S,
      annihilates x (wave c B.H (T.atKey s).d (p s).2 (-((p s).1:ℤ))) ⌈R^5⌉₊ (D s)) ∧
      (∑ s ∈ S,
        let T := back (Y s) (p s) (some (.D,false))-D s
        Z.mean s v true (T.adjoint*T)) ≤ δ^2

def relativeStress (F : Barrier) (b : ℝ → ℝ) (m : ℝ) (i : ModeIndex)
    (χ : ℝ → ℝ) (cold : Bool) (P : Plane → Stress) :=
  let g := Late.vacMetric m b
  ∃ (Y : ℝ → Plane → ℂ) (S : ℝ → Plane → Stress),
    (∀ k > (0:ℝ), Late.comparison F i (m*k) m b cold (Y k) ∧
      Late.variation g i (Y k) (S k) {p | 2*m < p.2}) ∧
    (∀ p, 2*m < p.2 → P p = ∫ k in Set.Ioi (0:ℝ),
      ((if cold then 1 else -1)*χ k^2*thermal (m*k)/(2*Real.pi*k)) • S k p) ∧
    (¬cold → ∀ v, ContinuousWithinAt P {p | 2*m ≤ p.2} (v,2*m)) ∧
    ∀ u r, 2*m < r → -4*Real.pi*r^2*(P (u,r)).1 1 0 =
      ∫ k in Set.Ioi (0:ℝ), χ k^2*k*occupation F i (m*k)/(2*Real.pi)

def bothPressures (B : BH.System w f J F) :=
  ∀ m > (0:ℝ), ∀ n i, ∀ χ, positiveBand (fun t => ↑(χ t : ℝ)) →
    ∀ cold : Bool, ∃ P, relativeStress F (B.designs.static n).b m i χ cold P ∧
      (integrated fun j k => k*occupation F j (m*k)).toReal = alpha F/m^2

end IdleLaw

end BH
end QG.ScalarModel
