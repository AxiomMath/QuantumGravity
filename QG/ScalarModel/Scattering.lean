import QG.ScalarModel.Waves

/-! Theorem 5 · Soft times, compression and the separate quantization with only the pair
input. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
variable {p : Packets x} {z : Residues p f w}

def profile (v : ℝ) := if |v| < 1/2 then Real.exp (-1/(1-4*v^2)) else 0
def shiftChar (u : ℝ) := (∫ v, cis (-u*v) * profile v) / (∫ v, profile v)

def formation (c : Constants) (a : ℝ) (t : Option ℝ) (k l : Space3) : ℂ :=
  match t with
  | none => 1
  | some s =>
    let w := a^6 * s * ‖l‖ / c.hbar
    1 - cis (w * (1-⟪unitDirection k, unitDirection l⟫_ℝ)) * shiftChar (w/(1+|Real.log a|))

def softTrace (c : Constants) (a : ℝ) (t : Option ℝ) (p : Shell 2)
    (l : Space3) : Component → ℂ
  | .inr _ => 0
  | .inl (i,j) => ∑ k, Tsoft (nullVec (p k)) (unitDirection l) i j * formation c a t (p k) l

def firstTwo {α : Type} (v : Fin 3 → α) : Fin 2 → α := ![v 0,v 1]

def formed (c : Constants) (a : ℝ) (t : Option Dates) (u : Sector 2) : Sector 3 :=
  fun k i =>
    let q := firstTwo k
    let P := total q
    let l := k 2
    let B := fun n : Angle =>
      let b := fun j => (boostTo P (nullVec (opposite (invariantMass P) n.val j))).2
      let mark := softTrace c a (t.map Dates.incoming) b l (i 2) -
        softTrace c a (t.map Dates.outgoing) q l (i 2)
      ∑ s, treeEntry c b q s (firstTwo i) / 2 * symmetrize u b s * mark
    (c.vertex / (2 * ‖l‖) : ℝ) * ∫ n, B n ∂phaseTwo

def softPacket (a : ℝ) (v : Sector 3) : Sector 3 :=
  fun p i => (Real.sqrt 3 * a^(-8 : ℤ) : ℝ) *
    v ![a⁻¹ • p 0, a⁻¹ • p 1, (a^6)⁻¹ • p 2] i

def SoftColumns (m : Ends z) : Prop :=
  ∀ U V : Set (Shell 2), Hard U V → ∀ F, SmoothPackets c F U →
    ∀ r R : ℝ, 0 < r → r < R → ∀ a t, fastDates a t →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ F, ∀ dates ∈ [none,some (t n)],
      (∀ y, supported V y → normSector (cartesian c y) ≤ 1 →
        ∀ i j, hardError m i j u y (a n) dates < ε * a n ^ 2) ∧
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Set.Icc r R} v →
        (∀ᵐ k ∂volume, ∀ j, j 2 = sc → v k j = 0) → normSector (cartesian c v) ≤ 1 →
        ∀ i j,
          let value := transition m i j (rescalePacket (a n) u) (softPacket (a n) v) dates
          let predicted := ∫ k, (onShell k : ℂ) *
            (∑ l, conj (v k l) * formed c (a n) dates u k l)
          ‖value / (a n ^ 3 : ℝ) - predicted‖ < ε

def MixedEscape (p : Packets x) : Prop :=
  ∃ u : Sector 2, Ordered (cartesian c u) ∧ (∀ᵐ k ∂volume, ∀ i, ¬ mixedPair i → u k i = 0) ∧
    ‖p.inject 2 u‖ = 1 ∧ ∃ b > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      b * a ^ 6 ≤ ‖(1 - x.F.number.P {2}) (collision x 1 (p.trial a u))‖ ^ 2

def angularSS (c : Constants) (A : CollisionData) (ξ r : ℝ) :=
  let n := (1-2*r) • axis 2 + Real.sqrt (4*r*(1-r)) • axis 0
  let m := c.mass * Real.sqrt ξ
  (pairKernel A c true (opposite m (axis 2)) (opposite m n) (fun _ => sc) (fun _ => sc)).re

def commonPhase (c : Constants) (A : CollisionData) (ξ : ℝ) :=
  (∫ r in (0 : ℝ)..1, angularSS c A ξ r / (4*Real.pi*ξ) - (r*(1-r)-2)) / 2

def scalarTest (m δ : ℝ) (u : Angle → ℂ) : Sector 2 :=
  fun p i => if allScalar i then restWeight m δ (total p) *
    u (angleOf (rest (total p) (nullVec (p 0))).2) else 0

def symmetricAngle (u : Angle → ℂ) :=
  Continuous u ∧ ∀ n : Angle, u (angleOf (-n.val)) = u n

def Subleading (p : Packets x) (A : CollisionData) : Prop :=
  ∃ F : ℝ → ℝ → ℂ,
    (∀ ξ > 0, ∀ u v, symmetricAngle u → symmetricAngle v →
      Disjoint (tsupport u) (tsupport v) →
      let ψ := fun z δ => p.inject 2 (scalarTest (c.mass * Real.sqrt ξ) δ z)
      let T := cis (-ξ*commonPhase c A ξ) • collision x 1 - 1
      Tendsto (fun δ => ⟪ψ v δ,T (ψ u δ)⟫_ℂ / Complex.I) (𝓝[>] 0)
        (𝓝 (∫ b : Angle, ∫ a : Angle, conj (v b) *
          F ξ ((1-⟪a.val,b.val⟫_ℝ)/2) * u a ∂phaseTwo ∂phaseTwo))) ∧
    (∀ ξ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1, F ξ r = F ξ (1-r)) ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioo 0 1 → ∀ ε > (0 : ℝ), ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      ∀ r ∈ K, let d := r*(1-r)
               ‖F ξ r - (4*Real.pi*ξ*(d⁻¹-2+d) : ℝ) -
                 loopInput ξ r A.μ A.contact‖ < ε * ξ^2

/-- Separate continuum for eq:pairkernel with just the original mark. -/
def PairComparison (A : CollisionData) : Prop :=
  ∃ y : Realized c, FullFit y.Q.cutoff y.C y.Q.embed ∧ IdentityInjections y ∧
    ∃ (q : Packets y) (g : Factors y), GeneratorLaw q A false ∧ CompleteWaves q g ∧
    DeflectionLaw q A ∧
    (∀ U V : Set (Shell 2), Hard U V →
      ∃ B b : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
        ‖⟪q.trial a v, (collision y 1 - 1) (q.trial a u)⟫_ℂ / Complex.I -
          a^2 * bracketTree q u v‖ ≤ B * a^4 * (1+|Real.log a|)^b *
          normSector (cartesian c u) * normSector (cartesian c v)) ∧
    ∀ d > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v, aroundFive d (199/10000) δ u v →
      ∃ B b : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
        let Y := y.F.wave 3 (collision y 1 (q.trial a u))
        (∫ k, ∑ i : Spins 3, if ∀ j, i j ≠ sc then ‖Y k i‖^2 else 0) ≤
          B * a^8 * (1+|Real.log a|)^b

def Scattering (w : Field x) (f : Factors x) : Prop :=
  Recoil c ∧ PoleCorrelation w ∧ Cluster x ∧
  ∃ (A : CollisionData) (p : Packets x) (z : Residues p f w) (m : Ends z),
    GeneratorLaw p A true ∧ Ceilings p A ∧ DeflectionLaw p A ∧
    MixedEscape p ∧ Subleading p A ∧ CompleteWaves p f ∧ FieldWaves m ∧
    HardEstimates m ∧ FiveLegs m ∧ FiveProbability m ∧ SoftColumns m ∧ PairComparison (c := c) A

end QG.ScalarModel
