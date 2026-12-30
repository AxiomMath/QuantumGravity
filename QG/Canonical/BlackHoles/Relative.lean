import QG.ScalarModel.BlackHoles.Polarization
import QG.Canonical.BlackHoles.Pressure
import QG.Canonical.BlackHoles.MaterialDomain

/-! The expression `sp:IV:exterior:eq:Qwexplicit` fixes the two lowered metric terms at
each point. `sp:V:stress` uses this relative variation with no absolute subtraction. The
incident comparison is regular through two. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate Matrix.Norms.Frobenius Classical
namespace QG.Canonical.BH.Late
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Late QG.ScalarModel.Null

def product (Y : Plane → ℂ) : BH.Kernel := fun p q => (Y p * conj (Y q)).re

/-- The untapered potential has H = 1/r for the scalar and zero otherwise,
so its partial derivative H_F vanishes. Here r is the second coordinate. -/
def lowerPotential (g : Base) (i : ModeIndex) (h : Radial) (p : Plane) : Block2 :=
  let r : Radial := Prod.snd
  let F := F₂ g r p
  let U := fun f => eTerm i.type i.degree f / (r p)^2
  let Hh := fun q => if i.type = .scalar then h q / r q else 0
  let radial := ∑ a, part a Hh p * raised g r p a
  Matrix.of fun a b =>
    (g p a b * (radial - U F * h p) -
      part a Hh p * part b r p - part b Hh p * part a r p) / 2 +
    h p * deriv U F * part a r p * part b r p

def baseResponse (g : Base) (i : ModeIndex) (Y : Plane → ℂ) (p : Plane) :=
  let D := product Y
  let T := mixed D p
  let q := T - (BH.contraction (g p)⁻¹ T/2) • g p +
    lowerPotential g i (fun u => D u u) p
  (4*Real.pi*p.2^2)⁻¹ • ((g p)⁻¹ * q)

def variation (g : Base) (i : ModeIndex) (Y : Plane → ℂ) (S : Plane → Stress)
    (U : Set Plane) : Prop :=
  let E := potential (fun _ => 1) i.type i.degree g Prod.snd
  let D := product Y
  ∃ A B, jacobi (fun _ => 1) i.type i.degree g Prod.snd (fun p => D p p) U A B ∧
    PointSplit.SymmetricAdjoint A U ∧
    (∀ n : ℕ, ContDiffOn ℝ n A U ∧ ContDiffOn ℝ n B U ∧ ContDiffOn ℝ n Y U) ∧
    ∀ p ∈ U, let h := (g p)⁻¹
             let q := h*mixed D p*h - ((BH.contraction h (mixed D p)+E p*D p p)/2) • h - A p
             S p = (4*Real.pi*p.2^2)⁻¹ • (q*g p,-p.2*B p/4) ∧
             (S p).1 = baseResponse g i Y p

theorem uniqueBase {g : Base} {i : ModeIndex} {Y : Plane → ℂ}
    {S T : Plane → Stress} {U : Set Plane}
    (hs : variation g i Y S U) (ht : variation g i Y T U) {p : Plane} (hp : p ∈ U) :
    (S p).1 = (T p).1 := by
  obtain ⟨_, _, _, _, _, a⟩ := hs
  obtain ⟨_, _, _, _, _, b⟩ := ht
  exact (a p hp).2.trans (b p hp).2.symm

/-- Smooth incoming solution in advanced time on the collar. The sign of the
mixed derivative follows from gᵛʳ = 1. It is the same Y used outside two. -/
def advanced (i : ModeIndex) (k a : ℝ) (b : ℝ → ℝ) (Y : Plane → ℂ) :=
  let g := vacMetric 1 b
  let E := potential (fun _ => 1) i.type i.degree g Prod.snd
  let radial := fun p => fderiv ℝ Y p (0,1)
  ∀ p : Plane, p.2 ∈ Set.Ioo a 3 →
    Y p = cis (-k*p.1)*Y (0,p.2) ∧
    2 • fderiv ℝ radial p (1,0) +
      fderiv ℝ (fun q => (1-2/q.2) • radial q) p (0,1) = E p • Y p

def calibrated (F : Barrier) (i : ModeIndex) (k a : ℝ) (b β : ℝ → ℝ)
    (Q : ℝ → Plane) : Prop :=
  let g := vacMetric 1 b
  ∃ (A : Bool → Plane → ℂ) (U : Bool → Plane → Stress),
    (∀ h, comparison F i k 1 b h (A h) ∧
      variation g i (A h) (U h) {p | (if h then 2 else a) < p.2}) ∧
    advanced i k a b (A false) ∧
    (∀ n : ℕ, ContDiffOn ℝ n Q (Set.Ioi 1.98)) ∧
    ∀ t : ℝ, ∀ x > a,
      let S := β x • U true (t,x) - (1-β x) • U false (t,x)
      let D := k^2*Γ F i.type i.degree k
      Q x = D⁻¹ • entries (g (t,x)) S ∧ 4*Real.pi*x^2*S.1 1 0 = -D

/-- Chosen before either setting's measured lines or random phase draws. -/
structure Profile (F : Barrier) where
  material : MaterialDomain.Controls
  stage : ℕ
  design : Taper
  S : Static design
  collar : ℝ
  range : max 1.98 design.collar < collar ∧ collar < 2
  X : ℝ
  edge : 2*design.D < X
  taper : ℝ → ℝ
  outer : BH.step taper 1 2
  β : ℝ → ℝ
  interpolation : BH.step β 3 5
  mask : ModeIndex → ℝ → ℝ
  list : Finset ModeIndex
  complete : Driven.completeLines list
  smooth : ∀ i, positiveBand (fun k => ↑(mask i k)) ∧ (i ∉ list → mask i = 0) ∧
    ∀ k, mask i k ∈ Set.Icc 0 1
  Q : ModeIndex → ℝ → ℝ → Plane
  relative : ∀ i ∈ list, ∀ k > 0, calibrated F i k collar S.b β (Q i k)

/-- One sequence of static stages tending to infinity. Every fixed mode passes on
each compact positive band, before choosing either set of measured rows. -/
def exhausts {F : Barrier} (E : Exhaustion F) (p : ℝ → Profile F) : Prop :=
  Filter.Tendsto (fun R => (p R).stage) Filter.atTop Filter.atTop ∧
  (∀ᶠ R in Filter.atTop, let D := p R
    ∃ h : D.design = E.design D.stage, h ▸ D.S = E.static D.stage) ∧
  ∀ i a b, 0 < a → a ≤ b → ∀ᶠ R in Filter.atTop,
    i ∈ (p R).list ∧ ∀ k ∈ Set.Icc a b, (p R).mask i k = 1

theorem exhausts.passes {F : Barrier} {E : Exhaustion F} {p : ℝ → Profile F}
    (h : exhausts E p) (i : ModeIndex) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ R in Filter.atTop, (p R).mask i k = 1 := by
  filter_upwards [h.2.2 i k k hk le_rfl] with R ok using ok.2 k ⟨le_rfl,le_rfl⟩

end QG.Canonical.BH.Late
