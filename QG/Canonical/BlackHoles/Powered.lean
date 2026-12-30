import QG.ScalarModel.BlackHoles.Debit
import QG.Canonical.BlackHoles.Driven
import QG.Canonical.BlackHoles.Relative
import QG.Canonical.BlackHoles.PoweredAdmission

/-! Volume V · The powered trial and the stress of the measured metric at the junction. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Polarization
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Late
open QG.ScalarModel.BH.Late

structure Data (F : Barrier) extends Profile F where
  M : ℝ → ℝ
  power : ℝ → ℝ
  lines : List ScalarModel.BH.Late.Line
  on : ℝ → ℝ

variable (D : Data F)
def correction (p : Plane) :=
  let m := D.M p.1
  let x := p.2/m
  (D.lines.map fun l =>
    let h := freq l
    (D.mask l.i (l.scale*h)^2*coeff F l m p.1) • D.Q l.i (m*h) x).sum

def response (p : Plane) :=
  let m := D.M p.1
  let x := p.2/m
  ((1-D.taper (x/D.X))/m^4) •
    (entries (vacMetric 1 D.S.b (0,x)) (D.S.S x) + D.on p.1 • correction D p)

end Late

end BH

end Polarization

section Material
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Late
open QG.ScalarModel.BH.Late

variable {b : Radius} (j : Shell b)

variable (D : Data F) (U : GeometryRead B i R)

def initialFlux (r : ℝ) :=
  let T := stressRead B.wave (labels B i R)
  (deriv U.ret (t₀ R) + ∫ a in Set.Ioi r,
    4*Real.pi*a^2*dv (T .density) (t₀ R,a))/(4*Real.pi*r^2)

def initial (p : Plane) : Plane :=
  let T := stressRead B.wave (labels B i R)
  let q := (t₀ R,p.2)
  let F := pressureF B.wave (labels B i R) U.ret q
  let b := U.B q
  let old := (U.T q).1
  let flux := ((U.g q)⁻¹*old) 1 0
  (T .density q+(p.1-t₀ R)*dv (T .density) q,
   old 1 1+b*(1-b^2)/(U.N q*F^2)*(flux-initialFlux U p.2))

def noncurrent (p : Plane) :=
  let z := j.β ((p.1-t₀ R)/R^2)
  let m := D.M p.1
  if 0 < m then
    (j.keep (p.2/smoothMass j m)*D.taper (m*Driven.bandwidth R)) •
      ((1-z) • initial U p + z • response D p)
  else 0

def Hpol (p : Plane) :=
  ∫ r in Set.Ioi p.2, 4*Real.pi*r^2*(noncurrent j D U (p.1,r)).1

def Msharp (p : Plane) :=
  let m := D.M p.1
  m + Hpol j D U p + (m+Hpol j D U (p.1,0))*(Φ j (p.2/smoothMass j m)-1)

def tilt (p : Plane) := D.S.b (p.2/smoothMass j (D.M p.1))
def sign (p : Plane) := 1-2*Msharp j D U p/p.2

def complete (N : Radial) (p : Plane) : Stress :=
  let g := baseMetric N (sign j D U) (tilt j D)
  let M := Msharp j D U
  let a := fun p : Plane => 4*Real.pi*p.2^2
  let T := fun q => covariantBase (g q) (-dr M q/a q) (dv M q/a q) (noncurrent j D U q).2
  (T p, transverse g N T p)

def lapse (N : Radial) (p : Plane) :=
  let b := tilt j D p
  let f := sign j D U p
  let A := 4*Real.pi*p.2
  let M := Msharp j D U
  dr N p = A*N p*((noncurrent j D U p).2+(1-b^2)*dr M p/(A*p.2*f)) +
    b*(1-b^2)*dv M p/(p.2*f^2) - dv (tilt j D) p/f

def frozen (u : ℝ) (power : ℝ) (r : ℝ) :=
  let g := vacMetric (D.M u) D.S.b
  let T := fun p : Plane => let A := noncurrent j D U (u,p.2)
                            covariantBase (g p) A.1 (-power/(4*Real.pi*p.2^2)) A.2
  (T (0,r),transverse g (fun _ => 1) T (0,r))

/-- Geometric stress of the old measured metric, used for the junction. -/
def measuredBranch : MaterialDomain.Branch where
  mass := massAt B.wave (labels B i R) U.ret
  sign := pressureF B.wave (labels B i R) U.ret
  tilt := U.B
  lapse := U.N
  stress := einstein U.g Prod.snd

def materialBranch (N : Radial) : MaterialDomain.Branch where
  mass := Msharp j D U
  sign := sign j D U
  tilt := tilt j D
  lapse := N
  stress := complete j D U N

def bridgeRadii : Set ℝ :=
  PressureRegion.bridgeRadii (j.x₁*U.ret (t₀ R)) fun q =>
    if t₀ R ≤ q.1 ∧ 0 < D.M q.1 then
      j.keep (q.2/smoothMass j (D.M q.1)) * D.taper (D.M q.1*Driven.bandwidth R) *
        (1-j.β ((q.1-t₀ R)/R^2))
    else 0

structure Mean (j : Shell b) (D : Data F) (U : GeometryRead B i R) where
  N : Radial
  solution : ∀ t ≥ t₀ R,
    Tendsto (fun a => N (t,a)) atTop (𝓝 1) ∧
    (∀ᶠ a in 𝓝[>] (0:ℝ), Msharp j D U (t,a) = 0 ∧ N (t,a) = N (t,0)) ∧
    ∀ a > (0:ℝ), let p := (t,a)
                 0 < N p ∧ (t₀ R < t → lapse j D U N p ∧
                   einstein (materialBranch j D U N).metric Prod.snd p = (materialBranch j D U N).stress p)
  shellControls : D.material.shellMatches j
  regular : MaterialDomain.Regular (t₀ R) (materialBranch j D U N) (noncurrent j D U)
  tail : MaterialDomain.TailJet (t₀ R) (fun p => (noncurrent j D U p).1) (Hpol j D U)
  activeScale : ∀ p ∈ MaterialDomain.lateDomain (t₀ R), noncurrent j D U p ≠ 0 →
    smoothMass j (D.M p.1) = D.M p.1 ∧ 1 < D.M p.1*Driven.bandwidth R
  junction : MaterialDomain.Junction (t₀ R) (max j.x₁ U.collar*U.ret (t₀ R))
    (measuredBranch U) (materialBranch j D U N)
  oldBridge : ∀ a ∈ bridgeRadii j D U,
    MaterialDomain.OldJet (t₀ R) a (stressRead B.wave (labels B i R) .density)
      (measuredBranch U).mass U.ret ∧
    ((measuredBranch U).sign (t₀ R,a) = 0 →
      (fun r => U.B (t₀ R,r)) =ᶠ[𝓝 a] (1 : ℝ → ℝ))
  join : D.M (t₀ R) = U.ret (t₀ R) ∧
    HasDerivWithinAt U.ret (deriv U.ret (t₀ R)) (Set.Iic (t₀ R)) (t₀ R) ∧
    HasDerivWithinAt D.M (deriv U.ret (t₀ R)) (Set.Ici (t₀ R)) (t₀ R) ∧
    ∀ a ≥ j.x₁*U.ret (t₀ R),
      let p := (t₀ R,a)
      let old := massAt B.wave (labels B i R) U.ret
      N p = U.N p ∧ tilt j D p = U.B p ∧ Msharp j D U p = old p
  pressureCoverage : ∀ l ∈ B.core i R, ∀ v : valid B.clock.s l,
    let L := B.wave.value l v
    ∀ a ∈ bridgeRadii j D U,
      L.law.margins.untapered L.h.m (t₀ R - shift l, a)
end Late

end BH

end Material

section Shrink
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Late
open QG.ScalarModel.BH.Late

variable {b : Radius} {j : Shell b} {D : Data F} {U : GeometryRead B i R}

def horizon (H : Mean j D U) (r : ℝ → ℝ) (t : ℝ) :=
  let p := (t,r t)
  0 < r t ∧ sign j D U p = 0 ∧ 0 < dr (sign j D U) p ∧
    (∀ a > r t, 0 < sign j D U (t,a)) ∧
    (∀ᶠ a in 𝓝[<] (r t), sign j D U (t,a) < 0) ∧
    (complete j D U H.N p).1 0 0 < 0 ∧ DifferentiableAt ℝ r t ∧ deriv r t < 0 ∧
    sqLength (baseMetric H.N (sign j D U) (tilt j D) p) (1,deriv r t) < 0

def rate (H : Mean j D U) (r : ℝ → ℝ) (y ε : ℝ) :=
  let t := R^3*y
  horizon H r t ∧ |area r t/(4*R^2)-capacity B.pair F i y| ≤ ε ∧
    |R*deriv (area r) t/4+8*Real.pi*alpha F/z B.pair F i y| ≤ ε

def correctionRate (j : Shell b) (D : Data F) (U : GeometryRead B i R)
    (r : ℝ → ℝ) (t c₀ ε : ℝ) :=
  let p := (t,r t)
  deriv r t/2 = (-D.power t+dv (Hpol j D U) p)/(1-2*dr (Msharp j D U) p) ∧
    |D.M t*(r t/2-D.M t)-c₀| ≤ ε

def errors (H : Mean j D U) (t current δ : ℝ) :=
  ∀ a > (0:ℝ), D.M t*j.x₁ ≤ a →
    4*Real.pi*a^2*‖complete j D U H.N (t,a)-frozen j D U t current a‖ ≤ δ

def merger (j : Shell b) (D : Data F) (U : GeometryRead B i R)
    (r : ℝ → ℝ) (ε : ℝ) :=
  (∃ m > t₀ R, D.M m = threshold j) ∧
  ∃ k : ℝ → ℝ,
    let live := {t | t₀ R ≤ t ∧ threshold j ≤ D.M t}
    ContinuousOn k live ∧ ContinuousOn r live ∧
    ∀ t ≥ t₀ R,
      let s := fun a => sign j D U (t,a)
      (threshold j < D.M t →
        0 < k t ∧ k t < r t ∧ deriv s (k t) < 0 ∧ 0 < deriv s (r t) ∧
          ∀ a > (0:ℝ), s a = 0 ↔ a = k t ∨ a = r t) ∧
      (D.M t = threshold j →
        |t/R^3-extinction B.pair F i| ≤ ε ∧
        k t = r t ∧ 0 < r t ∧ (∀ a > (0:ℝ), s a = 0 ↔ a = r t) ∧
        ContDiffAt ℝ 2 s (r t) ∧ deriv s (r t) = 0 ∧ 0 < deriv (deriv s) (r t)) ∧
      (D.M t < threshold j → r t = 0 ∧ ∀ a > (0:ℝ), 0 < s a)

def interior (a : Pair J) (F : Barrier) (i : Bool) (idle : Bool) (γ y : ℝ) :=
  y ∈ Set.Icc (120+γ) (extinction a F i-γ) ∧ (idle → γ ≤ |y-sourceEnd a i|)

def shrink (H : Mean j D U) (r : ℝ → ℝ) (idle : Bool) (early : ℝ → ℝ) (ε γ : ℝ) :=
  merger j D U r ε ∧
    (∀ t ∈ Set.Icc (t₀ R) (t₀ R+R^2), errors H t (D.power t) (ε*R^(-2:ℤ))) ∧
    ∀ y, interior B.pair F i idle γ y →
      rate H r y ε ∧
      errors H (R^3*y) (early (R^3*y)) (R^((if idle then -4 else -13/4 : ℝ)+ε))

def innerCalibration (j : Shell b) (D : Data F) (U : GeometryRead B i R) (ε : ℝ) :=
  D.S.b = U.β ∧ D.β = B.designs.pressureSteps.inner ∧
    j.η ≤ ε ∧ D.collar ≤ j.x₀ ∧ 1/ε ≤ (D.stage:ℝ) ∧
    ∃ e : D.design = B.designs.reference.design D.stage, e ▸ D.S = B.designs.reference.static D.stage
end Late

end BH

end Shrink

section Debit
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace Driven
open QG.ScalarModel.BH.Driven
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

def extra (profile : ℝ → Late.Profile F) (a : Smooth Q.route) (ε γ : ℝ) :=
  ∃ (U : GeometryRead B i R) (k : Debit (d := d) U) (D : Late.Data F)
    (j : Late.Shell b) (H : Late.Mean j D U) (r : ℝ → ℝ),
    D.toProfile = profile R ∧ j.floor = loan d.ζ R ∧ Late.innerCalibration j D U ε ∧
      k.ψ = D.material.debitFall ∧ k.φ = D.material.debitReturn ∧
      D.lines = (List.finRange Q.timing.slots).map (line V a) ∧
      D.material.poweredScale < ε ∧ 1/ε ≤ D.material.poweredScale*(Real.log R)^2 ∧
      (∀ u, D.on u = D.material.poweredOn R (D.M u)) ∧
      (∀ u ≥ loadTime R,
        D.M u = storedMass V a u - debit d k (u-loadTime R) ∧
        D.power u = latePower V a u + deriv (debit d k) (u-loadTime R) ∧
        HasDerivAt D.M (-D.power u) u) ∧
      |rounding B d i R| ≤ d.δ/(2*R) ∧
      Late.shrink H r false (latePower V a) ε γ

def simultaneous (rule : Admission.Rule x) (n : ℕ) (profile : ℝ → Late.Profile F) (product : MovingProduct.Product M) (Q : JointPlans M A h d ε C δ)
    (ε ξ γ : ℝ) (U : Refinement) (k : ℕ) :=
  oneRequest Q ε U ∧
    ∃ smooth : ∀ i, Smooth (Q i).route,
    ∃ run : ∀ i, ∀ z : (Q i).Settings, Run (Q i) z,
      (∀ i z, grantedRun (run i z) rule k n γ) ∧
      1-ε ≤ probabilityOf (fun z : Settings Q => ∀ i,
        let V := run i (z i)
        V.peaks U k ∧ V.success ε ξ γ ∧ extra V profile (smooth i) ε γ ∧ V.productAdmission product)

def powered (rule : Admission.Rule x) (profile : ℝ → Late.Profile F) (M : Body.Assignment f p) (A : Occupation B)
    (product : MovingProduct.Product M) (I : Inputs B) :=
  I.onOccupation A b ∧
  ∃ s : ℕ → Mesh, refines s ∧ ∃ U : Refinement, ∀ k : ℕ,
    ∀ ε ∈ Set.Ioo (0:ℝ) 1, ∀ γ > (0:ℝ), ∃ ξ > (0:ℝ),
      ∀ᶠ n in atTop, ∃ C > (1:ℝ), ∀ᶠ R in atTop, ∃ h : R ≥ A.first,
        ∃ Q : JointPlans M A h (s n) ε C (R^(-(n:ℝ))),
          retains I Q ∧ simultaneous rule n profile product Q ε ξ γ U k
end Driven

end BH

end Debit

end QG.Canonical
