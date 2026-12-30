import QG.ScalarModel.BlackHoles.Shrink

/-! Volume V · In-flight energy from the actual joint counts, signed join debit, and the
further bare stress rule. -/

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
namespace Driven
variable {d : Mesh} {s₀ : ℕ} {b : Radius} {p : Body.Calibration b}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape} {D : Receiver t L P}
variable {E : Base x d R} {Y : Engine E} {z : Draw t} {M : Body.Assignment f p}
variable {A : Occupation B} {h : R ≥ A.first} {ε δ C : ℝ} {a : Load A i h d s₀ ε δ}
variable {G : Housing M d R s₀ C δ}

variable {Q : Plan M A i h d ε C δ} {r : Q.Settings}
variable (V : Run Q r)
def oldMass := startLevel d B i R * gap d R
def rounding (B : BH.System w f J F) (d : Mesh) (i : Bool) (R : ℝ) :=
  startLevel d B i R * gap d R - means B i R (loadTime R)
def debit₀ (B : BH.System w f J F) (d : Mesh) (i : Bool) (R : ℝ) :=
  S_hold B.wave (labels B i R) (loadTime R)+rounding B d i R

def guideKernel (L : Route t) (u : t.Port) (v : ℝ) :=
  let W := guideWidth d R
  let f := fun k => ((Real.sqrt (k/price t u) * Real.sqrt W * L.g (W*(k-price t u))) : ℂ)
  ‖Bplus f (-v)‖^2

structure Smooth (L : Route t) where
  χ : ℝ → ℝ
  edges : Function.Even χ ∧ positivePlateau χ (-1) (-1/2) (1/2) 1

variable (a : Smooth Q.route)
def K (l : Q.timing.Port) (v : ℝ) :=
  let f := fun s => guideKernel Q.route l s * a.χ (s/Lw d R)
  f v/(∫ s, f s)
def fraction (l : Q.timing.Port) (v : ℝ) :=
  ∫ s in Set.Iic (v-retTime Q.timing l), K a l s
def payment (Q : Plan M A i h d ε C δ) (l : Q.timing.Port) (s : Q.tape.String) :=
  price Q.timing l * units Q.radiation s l

def barePay (l : Q.timing.Port) :=
  ∑ s : Q.tape.String, payment Q l s * ((stateAt 0).read (V.read.record.pull (diag s))).re
def powerAt (l : Q.timing.Port) (u : ℝ) :=
  barePay V l * K a l (u-retTime Q.timing l)
def storedMass (u : ℝ) :=
  massLevel d R Q.start - ∑ l, barePay V l * fraction a l u
def latePower (u : ℝ) := ∑ l, powerAt V a l u
def line (k : Fin Q.timing.slots) : Late.Line where
  i := Q.timing.line k
  j := Q.timing.j k
  scale := R
  gap := Driven.gap d R
  mass := 1
  positive := by
    have hR : 0 < R := lt_of_lt_of_le (lt_trans zero_lt_one A.floor) h
    exact ⟨(Q.timing.whole.1 (Set.mem_univ k)).2.1, hR, div_pos d.positive.2.1 hR, by norm_num⟩
  flux u := ∑ l : Q.timing.Port, if Q.timing.index l = k then powerAt V a l u else 0

structure Debit {d : Mesh} (U : GeometryRead B i R) where
  ψ : ℝ → ℝ
  φ : ℝ → ℝ
  ramps : step (fun s => 1-ψ s) 5 6 ∧ smoothDensity φ (1/3) (2/3)
  initial : U.ret (loadTime R) = oldMass (B := B) (i := i) (d := d) (R := R) - debit₀ B d i R

variable {U : GeometryRead B i R}
def debit (d : Mesh) (k : Debit (d := d) U) (s : ℝ) :=
  let L := Lw d R
  let p := -deriv U.ret (loadTime R)
  let b := debit₀ B d i R
  b + p*L*(∫ v in (0:ℝ)..s/L, k.ψ v) -
    (b+p*L*(∫ v in Set.Ioi (0:ℝ), k.ψ v))*(∫ v in (0:ℝ)..s/R^2, k.φ v)

def extra (ε γ : ℝ) :=
  ∃ (U : GeometryRead B i R) (k : Debit (d := d) U) (D : Late.Data F)
    (j : Late.Shell b) (a : Smooth Q.route) (H : Late.Mean j D U) (r : ℝ → ℝ),
    j.floor = loan d.ζ R ∧ Late.innerCalibration j D U ε ∧
      D.lines = (List.finRange Q.timing.slots).map (line V a) ∧
      (∃ θ ∈ Set.Ioo (0:ℝ) ε, 1/ε ≤ θ*(Real.log R)^2 ∧
        ∃ χ, step χ 1 2 ∧ ∀ u, D.on u = χ (D.M u/(θ*R))) ∧
      (∀ u ≥ loadTime R,
        D.M u = storedMass V a u - debit d k (u-loadTime R) ∧
        D.power u = latePower V a u + deriv (debit d k) (u-loadTime R) ∧
        HasDerivAt D.M (-D.power u) u) ∧
      |rounding B d i R| ≤ d.δ/(2*R) ∧
      Late.shrink H r false (latePower V a) ε γ

def simultaneous (Q : JointPlans M A h d ε C δ) (ε ξ γ : ℝ) :=
  oneRequest Q ε ∧
    ∃ run : ∀ i, ∀ z : (Q i).Settings, Run (Q i) z,
      1-ε ≤ probabilityOf (fun z : Settings Q => ∀ i,
        let V := run i (z i)
        V.success ε ξ γ ∧ extra V ε γ)

def powered (M : Body.Assignment f p) (A : Occupation B) :=
  ∃ s : ℕ → Mesh, refines s ∧
    ∀ ε ∈ Set.Ioo (0:ℝ) 1, ∀ γ > (0:ℝ), ∃ ξ > (0:ℝ),
      ∀ᶠ n in atTop, ∃ C > (1:ℝ), ∀ᶠ R in atTop, ∃ h : R ≥ A.first,
        ∃ Q : JointPlans M A h (s n) ε C (R^(-(n:ℝ))), simultaneous Q ε ξ γ
end Driven

end BH
end QG.ScalarModel
