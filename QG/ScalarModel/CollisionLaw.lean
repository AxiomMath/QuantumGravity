import QG.ScalarModel.CollisionInput

/-! Matrix elements against arbitrary finite sectors and mixed calibration. See `eq:lift`
and `eq:deflection` in the exposition. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c} {r s n : ℕ}
abbrev BlockLaw := ∀ r s, KernelRS r s

def Realized.K (x : Realized c) := x.θ.comparison.generator

def collision (x : Realized c) (t : ℝ) :=
  x.K.bounded fun a => cis (t*a)

def spectator (x : Realized c) (v : x.H.E) (k : Shell n) (a : Spins n) : Sector r :=
  invariant c fun p i => x.F.wave (r+n) v (Fin.append p k) (Fin.append i a)

def lifted (p : Packets x) (M : BlockLaw) (r s n : ℕ) (u v : x.H.E) : ℂ :=
  if 2 ≤ r ∧ 2 ≤ s then
    let a := Real.sqrt ((r+n).factorial * (s+n).factorial : ℝ) /
      (n.factorial * Real.sqrt (r.factorial * s.factorial : ℝ))
    a * ∑ i : Spins n, ∫ k, ∫ z, contraction (M r s)
      (spectator x u k i) (spectator x v k i) z ∂p.measure r s
  else 0

def liftElement (p : Packets x) (M : BlockLaw) (N : ℕ) (u v : x.H.E) : ℂ :=
  ∑ a ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1), ∑ n ∈ Finset.range (min a b + 1),
    lifted p M (a-n) (b-n) n u v

def boundedEnergy (x : Realized c) (D : ℝ) (v : x.H.E) := x.F.energy.P (Set.Iic D) v = v
def finiteCount (x : Realized c) (n : ℕ) (v : x.H.E) :=
  x.F.number.P (Set.Iic (n : ℝ)) v = v

def collisionCore (x : Realized c) : Set x.H.E :=
  {v | ∃ n D, boundedEnergy x D v ∧ finiteCount x n v}

def GeneratorLaw (p : Packets x) (A : CollisionData) (full : Bool) : Prop :=
  collisionCore x ⊆ x.K.operator.domain ∧
  (∀ N D u v y, boundedEnergy x D u → boundedEnergy x D v →
    finiteCount x N u → finiteCount x N v → Graph x.K.operator u y →
    ⟪v,y⟫_ℂ = liftElement p (prescribedBlock A c full) N u v) ∧
  (∀ v w, Graph x.K.operator v w ↔ (v,w) ∈ closure
    {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧ Graph x.K.operator z.1 z.2}) ∧
  ∀ v, finiteCount x 1 v → Graph x.K.operator v 0

def ordinaryScale (c : Constants) (A : CollisionData) (d : ℕ) (t : ℝ) : BlockLaw :=
  fun r s k l i j => if r+s = d then
    Real.exp (((d : ℝ)-4)*t) * ordinaryBlock A c (Real.exp t • k) (Real.exp t • l) i j else 0

def Ceilings (p : Packets x) (A : CollisionData) : Prop :=
  (∀ k l i j, total k = total l → marked A c true k l i j ≠ 0 →
    ordinaryWindow A c k l = 0) ∧
  ∀ d ≥ 5, ∀ k ≤ d, ∀ D > (0 : ℝ), ∀ N u v,
    boundedEnergy x D u → boundedEnergy x D v → finiteCount x N u → finiteCount x N v →
    let f := fun t => liftElement p (ordinaryScale c A d t) N u v
    ContDiffAt ℝ k f 0 ∧ ‖iteratedDeriv k f 0‖ ≤
      Real.exp (-(d : ℝ)^3) * (c.vertex * D) ^ ((d : ℝ)-2-1/4) * ‖v‖ * ‖u‖

abbrev Hel := Axis × Axis
abbrev Angular := Angle → Hel → ℂ
abbrev AngularKernel := Angle → Angle → Hel → Hel → ℂ

def angularMul (B C : AngularKernel) : AngularKernel :=
  fun v u i j => ∫ n, ∑ a, B v n i a * C n u a j ∂phaseTwo

def angularPower (B : AngularKernel) : ℕ → AngularKernel
  | 0 => B
  | n+1 => angularMul B (angularPower B n)

def angularExp (B : AngularKernel) (T : AngularKernel) : Prop :=
  ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo, ∀ i j,
    HasSum (fun n => Complex.I ^ (n+1) * angularPower B n v u i j / (n+1).factorial)
      (T v u i j)

def orderedSG (c : Constants) (A : CollisionData) (t : ℝ) : AngularKernel :=
  let m := c.mass * Real.sqrt t
  fun v u i j => 2 * pairKernel A c false (opposite m u.val) (opposite m v.val)
    ![sc,.inl j] ![sc,.inl i]

def angularHS (T : AngularKernel) : Prop :=
  Integrable (fun z : Angle × Angle => ∑ i, ∑ j, ‖T z.1 z.2 i j‖^2)
    (phaseTwo.prod phaseTwo)

def deflection (T : AngularKernel) (t : ℝ) :=
  (t^2)⁻¹ * ∫ v, ∫ u, (1-⟪v.val,u.val⟫_ℝ)^2 * ∑ i, ∑ j, ‖T v u i j‖^2 ∂phaseTwo ∂phaseTwo

def angularPair (T : AngularKernel) (u v : Angular) : ℂ :=
  ∫ b, ∫ a, ∑ i, ∑ j, conj (v b i) * T b a i j * u a j ∂phaseTwo ∂phaseTwo

def AngularTest (u : Angular) : Prop :=
  Continuous u ∧ ∀ n, Screen n.val (Sum.elim (u n) 0)

def angleOf (k : Space3) : Angle :=
  if h : unitDirection k ∈ Metric.sphere (0 : Space3) 1 then ⟨unitDirection k,h⟩
  else ⟨axis 0, by simp [axis]⟩

def restWeight (m δ : ℝ) (P : Four) : ℝ :=
  if ‖P - (m,0)‖ < δ then (2*Real.pi)^2 /
    Real.sqrt (volume.real (Metric.ball (0 : Four) δ)) else 0

def mixedTest (m δ : ℝ) (u : Angular) : Sector 2 :=
  fun p i => match i 0, i 1 with
    | .inr _, .inl a =>
      let n := angleOf (rest (total p) (nullVec (p 0))).2
      let T := TTproject (p 1) (Matrix.of fun b d =>
        (kr a.1 b * kr a.2 d + kr a.1 d * kr a.2 b) / 2)
      (Real.sqrt 2 * restWeight m δ (total p) : ℝ) * ∑ i, ∑ j, T i j * u n (i,j)
    | _, _ => 0

/-- Determine the mixed compression by narrowing a common four-total packet
around each rest fibre. The exponential acts on the whole Fock space. -/
def MeasuredSG (p : Packets x) (t : ℝ) (T : AngularKernel) : Prop :=
  ∀ u v, AngularTest u → AngularTest v →
    let m := c.mass * Real.sqrt t
    let ψ := fun z δ => p.inject 2 (mixedTest m δ z)
    Tendsto (fun δ => ⟪ψ v δ, (collision x 1 - 1) (ψ u δ)⟫_ℂ)
      (𝓝[>] 0) (𝓝 (angularPair T u v)) ∧
    (∀ a b, ∀ᵐ v ∂phaseTwo, ∀ᵐ u ∂phaseTwo,
      Screen v.val (Sum.elim (fun i => T v u i b) 0) ∧
      Screen u.val (Sum.elim (T v u a) 0))

def DeflectionLaw (p : Packets x) (A : CollisionData) : Prop :=
  ∃ B T : ℝ → AngularKernel,
    (∀ t > (0 : ℝ), angularExp (orderedSG c A t) (B t) ∧ MeasuredSG p t (T t) ∧
      angularHS (T t) ∧ angularHS (B t) ∧
      deflection (T t) t = deflection (B t) t) ∧
    ∀ z > (0 : ℝ),
      let f := fun t => deflection (B t) t / (t+z/hStar)
      IntegrableOn f (Set.Ioi 0) ∧
      (A.u z)⁻¹ = z⁻¹ + A.fixedPoint⁻¹ + A.strength * ∫ t in Set.Ioi 0, f t

end QG.ScalarModel
