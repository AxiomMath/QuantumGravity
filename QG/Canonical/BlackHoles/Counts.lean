import QG.ScalarModel.BlackHoles.Receipt
import QG.Canonical.BlackHoles.Capture
import QG.Canonical.BlackHoles.IncidentCalibration
import QG.Canonical.BlackHoles.Exchange
import QG.Canonical.Faces
import QG.Canonical.BlackHoles.ReferenceShell
import QG.Canonical.BlackHoles.BareSource
import QG.Canonical.BlackHoles.BindingRanges
import QG.Canonical.BlackHoles.MovingProduct
import QG.Canonical.BlackHoles.ExchangeAdmission
import QG.Canonical.CommonAdmission
import QG.Canonical.BlackHoles.NativeExchange

/-! Volume V · Mass, radius, prescribed exterior and counts of admissible states. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Cells
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

namespace Body
open QG.ScalarModel.BH.Body

variable (B : BH.System w f J F) (b : Radius) (t : ScalarModel.BH.Body.Trial)
def totalMass (R : ℝ) := match t with
  | .bare j l => means B j R (BareCut.date l R)
  | _ => R

def sphere (R : ℝ) := (if t.falling then dagger b.b else 1/2)*totalMass B t R

def exterior (R C : ℝ) (v : x.H.E) :=
  match t with
  | .fixed u q => lowState u x R q v
  | .fall none => v = x.o
  | .fall (some z) => ∃ g, ReferenceShell.Packet x b z R C v g
  | .bare j l => v = actual B.pair w j R (BareCut.date l R)

def hardChance (R δ : ℝ) (v : x.H.E) : ℝ≥0∞ :=
  let m := totalMass B t R
  let width := if t.narrow.isSome then δ*R else R^(1/32:ℝ)
  BareCut.movingChance x v m width

def accepted (R δ : ℝ) (v : x.H.E) :=
  singlet x v ∧ x.C.charge.P (priceCell (c := c) t R) v = v ∧
    (t.falling → ENNReal.ofReal (1-δ) ≤ hardChance B t R δ v)

def success (R ε : ℝ) (v : x.H.E) :=
  match t with
  | .bare j l =>
    (B.Y.μ (mark l*R^3) v).real {u | selected u ∧ active R u.1 ∧
      |shift u-origin B.Y j R| + |total u-B.Y.center j R| + ‖centre u‖ +
      R*|prompt u-Zstar B.Y j R| + |M u-Mstar B.Y j R| ≤ R^ε}
  | _ => 1

def sizeCost (R : ℝ) := match t with
  | .bare j l => R^2*oldEntropy B.pair F j (mark l)
  | _ => 0

end Body
end BH

end Cells

section PrivateWrite
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

namespace Body
open QG.ScalarModel.BH.Body

variable {n d : ℕ} {H K L : Hilbert}

def equator (w : Field x) (e : Background x) (S : History → Tangent)
    (r : ℝ) (M : Algebra x.H) :=
  ∃ b > (0:ℝ), ∃ (H : Harmonics) (D : Null.Diamond e b 0) (C : ℝ) (V : Null.Inverse H D false C),
    M = Null.atMark w V S (r*c.length/b) 0 {F | completed D.B F} ∧
      inside x r ⊆ M ∧ M ⊆ commutant (outside x r)

def jointRegister (w : Field x) (e : Background x) (S : History → Tangent)
    (V : Iso (Dits d) x.H) (R r s ε δ : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ Real.log n ≤ s+ε ∧
  ∃ (p : Fin n → ℝ) (P : Sides x R) (a : Iso (Dits n) P.O)
    (b : Iso (Register (Fin n × Fin d)) P.Z) (U : Iso (Dits d) x.H),
    (∑ k, p k) = 1 ∧ (∀ k, p k ∈ Set.Icc 0 (Real.exp (-s+ε))) ∧
    (∀ j, U (ket j) = x.J (∑ k, Real.sqrt (p k) •
        P.divide.pair (a (ket k)) (b (ket (k,j))))) ∧
    opDistance V U δ ∧ ∃ M, equator w e S r M ∧
      Exchange.readsBoth (inside x r) P a b p δ ∧ Exchange.readsBoth M P a b p δ

end Body
end BH

end PrivateWrite

section ReservedPairs
open scoped Matrix.Norms.Frobenius
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

namespace Body
open QG.ScalarModel.BH.Body

variable {w : Field x} {f : Factors x} {F : Barrier} {B : BH.System w f J F}

def missed (j : ℕ) (Q : Op x.H) (y : ℝ → x.H.E) :=
  MovingProduct.slotMissed B.clock B.Y.Z j Q y

def saved (A : Occupation B) (a : Reserve B.H) :=
  ∃ T : RegisterMap x a, ∀ q > (0:ℝ), ∀ᶠ R in atTop,
    ∀ h : R ≥ A.first, ∀ i v, ‖v‖ ≤ 1 →
      ∀ t ∈ ({startTime B R, mark false*R^3, mark true*R^3} : Set ℝ),
        ∀ j, active R j →
          let u := (A.cols i R h).atTime t v
          ∃ y, LineFibre B.clock j (blockVector B.clock j u) y ∧
            missed (B := B) j (T.Q j) y ≤ ENNReal.ofReal (R^(-q))

end Body

end BH

end ReservedPairs

section Microstates
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

namespace Body
open QG.ScalarModel.BH.Body

variable {b : Radius} {d : ℕ}
variable (B : BH.System w f J F) (b : Radius) (t : ScalarModel.BH.Body.Trial)

def basisTest (R : ℝ) (v : x.H.E) (V : Iso (Dits d) x.H) (δ : ℝ) :=
  (∑ j : Fin d, halfDist (outside x (sphere B b t R)) (V (ket j)) v) ≤ d*δ

def b₁ (R ε : ℝ) (V : Iso (Dits d) x.H) :=
  (∑ j : Fin d, success B t R ε (V (ket j)))/d

def target (R : ℝ) (q : Count) (test : Bool) :=
  let s := sizeCost B t R
  exponent (totalMass B t R) + if q = .basis ∧ ¬test then s else -s

def passes (R : ℝ) (v : x.H.E) (V : Iso (Dits d) x.H) (q : Count)
    (test : Bool) (ε δ : ℝ) :=
  0 < d ∧ (∀ ψ, ‖ψ‖ = 1 → accepted B t R δ (V ψ)) ∧ basisTest B b t R v V δ ∧
    (test → 1-δ ≤ b₁ B t R ε V) ∧
    match q with
    | .basis => True
    | .hidden => specifiedPrivacy (isometry V) (outside x (sphere B b t R)) v δ
    | .readable => RecoverOn (isometry V) (inside x (sphere B b t R)) δ

def countBounds (v : ℝ → x.H.E) :=
  ∀ q test, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ξ > (0:ℝ),
    ∃ δ > (0:ℝ), ∀ᶠ R in atTop, ∀ (d : ℕ) (V : Iso (Dits d) x.H),
      passes B b t R (v R) V q test ε δ → Real.log d ≤ target B t R q test + ξ*R^2

def pressureBound (v : ℝ → x.H.E) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ξ > (0:ℝ), ∀ η > (0:ℝ),
    ∃ δ > (0:ℝ), ∀ᶠ R in atTop, ∀ (d : ℕ) (V : Iso (Dits d) x.H),
      passes B b t R (v R) V .basis false ε δ →
      target B t R .hidden true + ξ*R^2 ≤ Real.log d → b₁ B t R ε V ≤ 1/4 + η

def references (v : ℝ → x.H.E) :=
  match t with
  | .fall (some z) => ReferenceShell.Family x b z v
  | _ => ∃ C > (0:ℝ), ∀ᶠ R in atTop, exterior B b t R C (v R)

def attains (e : Background x) (S : History → Tangent) (v : ℝ → x.H.E) :=
  ∀ q test, ∃ (d : ℝ → ℕ) (V : ∀ R, Iso (Dits (d R)) x.H) (C : ℝ) (δ η : ℝ → ℝ),
    0 < C ∧ rapid atTop id δ ∧ Tendsto η atTop (𝓝 0) ∧
    (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ R in atTop,
      passes B b t R (v R) (V R) q test ε (η R)) ∧
    ∀ᶠ R in atTop,
      |Real.log (d R) - target B t R q test| ≤ η R*R^2 ∧
      (t.emitting → q = .hidden →
        let r := sphere B b t R
        jointRegister w e S (V R) R r (sizeCost B t R) (η R*R^2) (δ R) ∧
          RecoverOn (isometry (V R)) (inside x r) (δ R) ∧
          Exchange.controlled (V R) (inside x r) (v R) (δ R) C)

def tests (e : Background x) (S : History → Tangent) :=
  (∃ v, references B b t v) ∧ ∀ v, references B b t v →
    countBounds B b t v ∧ attains B b t e S v ∧ (t.emitting → pressureBound B b t v)

theorem basisPlus (R : ℝ) (i l : Bool) :
    target B (.bare i l) R .basis false =
      exponent (means B i R (mark l*R^3)) + R^2*oldEntropy B.pair F i (mark l) := by
  cases l <;> simp [target, totalMass, sizeCost, BareCut.date, mark]

theorem basisMinus (R : ℝ) (i l : Bool) :
    target B (.bare i l) R .basis true = target B (.bare i l) R .hidden false := by
  simp [target]

end Body
end BH

open QG.ScalarModel.BH in
def Microstates {c : Constants} {x : Realized c} {w : Field x}
    {J : ℝ} {f : Factors x} {F : Barrier} {B : BH.System w f J F}
    (A : BH.Occupation B) (b : Radius) (p : Body.Calibration b)
    (e : Background x) (S : History → Tangent) (r : Body.Reserve B.H) : Prop :=
  Nonempty (Σ M : Body.Assignment f p, BindingRanges.Binding M × MovingProduct.Product M) ∧ (Body.calibrationTest p ∧ Body.twoPrices p ∧ BareSource.Calibration B b) ∧
    (∀ m > (0:ℝ), Body.exponent m = Body.area c m / (4*c.G*c.hbar)) ∧
    MassLoss B ∧ Purification A b ∧ BH.Body.saved A r ∧
      ∀ t, BH.Body.tests B b t e S

end Microstates

section Receipt
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

namespace Body
open QG.ScalarModel.BH.Body

variable {T a₁ a₂ : ℝ} {s : Span F} {l : Catch s R T a₁ a₂}
variable (B : BH.System w f J F) {H : Harmonics} (W : Swap x H l)

def pressureEffect (i late : Bool) (R ε : ℝ) (P : Op x.H) :=
  0 ≤ P ∧ P ≤ 1 ∧ ∀ v, (ev v P).re = success B (.bare i late) R ε v

variable {b : Radius} (p : Calibration b)
def prices (D : Admission.Rule x) (i late : Bool) (ε C δ : ℝ) (physical powered : Bool) :=
  let t := mark late*R^3
  let u := actual B.pair w i R t
  let y := W.finish physical u
  let r := within B b i R t
  let atT := muLaw B.pair F i (mark late)
  let Δ := muLaw B.pair F i a₁ - muLaw B.pair F i a₂
  let J := R^(5/3:ℝ)
  (∃ A, pressureEffect B i late R ε A ∧ (ev y (W.kit.split.left.pull A)).re ≤ δ ∧
      NativeExchange.Installed W physical D (.exchange F s R a₁ a₂ ε i late physical powered)
        u (NativeBare.actual B i R t) A) ∧
    ScalarModel.BH.Body.early W r C δ physical powered u ∧
    if physical ∧ hasTensor s then
      (∃ ρ, VectorInput W.kit.split.left.pull y ρ ∧ MeanBound ρ x.D.energy (c.mass*C*R) ∧
        c.mass*R/C ≤ stateMean ρ x.D.energy) ∧
      (powered → W.balance y (R*(1-Δ)) (R*Δ) (δ*R) ∧ shortPulse W r C δ false u y)
    else
      vectorRms W.kit.split.left.pull x.D.energy y
        (c.mass*J*kappa p true ^ (-8/3:ℝ)*atT^(5/3:ℝ)) (c.mass*J*δ)

def collections (D : Admission.Rule x) (i late : Bool) (a₁ a₂ : ℝ) (s : ℝ → Span F) (powered : Bool) :=
  ∃ (C : ℝ) (δ : ℝ → ℝ), 1 ≤ C ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ R in atTop,
    ∃ (l : Catch (s R) R (mark late) a₁ a₂) (W : Swap x B.H l),
      ∀ ph, prices B W p D i late ε C (δ R) ph powered

/-- Fixed finite spectral designs followed by one slow diagonal.
Both the relative bandwidth and the mesh in observed dates vanish
uniformly, including tiles outside any fixed compact frequency range. -/
def datedExhaustion (T a b : ℝ) (s : ℝ → Span F) : Prop :=
  exhausts s ∧
  (∃ (menu : ℕ → Span F) (stage : ℝ → ℕ),
    Monotone stage ∧ Tendsto stage atTop atTop ∧
    ∀ᶠ R in atTop, s R = menu (stage R)) ∧
  (∀ δ > (0 : ℝ), ∀ᶠ R in atTop, ∀ j : Fin (s R).n,
    let band := (s R).edges j
    (band.B - band.A) / band.A < δ ∧ ((s R).g j).sep / R^2 < δ) ∧
  ∀ u v, a < u → u < v → v < b → ∀ᶠ R in atTop,
    ∀ l : Catch (s R) R T a b, ∀ j : Fin (s R).n, ∃ z : Fin l.count,
      (l.address z).1 = j ∧ T - (l.address z).2 * ((s R).g j).sep / R^2 ∈ Set.Ioo u v

def Receipt (D : Admission.Rule x) :=
  ∀ i late, ∀ a₁ a₂, 0 < a₁ → a₁ < a₂ → a₂ < mark late →
    (∃ s : Span F, ¬hasTensor s) ∧
    (∀ s, collections B p D i late a₁ a₂ (fun _ => s) false) ∧
    ∃ s, datedExhaustion (mark late) a₁ a₂ s ∧ (∀ᶠ R in atTop, hasTensor (s R)) ∧ collections B p D i late a₁ a₂ s true

theorem pressureMixture {i late : Bool} {ε : ℝ} {P : Op x.H}
    (h : pressureEffect B i late R ε P) {d : ℕ} (V : Iso (Dits d) x.H) :
    b₁ B (.bare i late) R ε V = (∑ j : Fin d, (ev (V (ket j)) P).re)/d := by
  simp only [b₁, h.2.2]

end Body
end BH

end Receipt

end QG.Canonical
