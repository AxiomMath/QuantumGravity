import QG.ScalarModel.CollisionLaw

/-! Theorem 5(ii)–(v). Strong and weak waves, two-ended readings, hard errors and the
recoil test. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
variable {p : Packets x} {z : Residues p f w} {r s n : ℕ}

def freeTranslation (x : Realized c) (y : Four) := x.F.charge.bounded (character c.hbar y)

def waveMap (x : Realized c) (out : Bool) (v : x.H.E) :=
  x.energyMap.symm (collision x (if out then -1/2 else 1/2) v)

def times (out : Bool) : Filter ℝ := if out then atTop else atBot

def CompleteWaves (p : Packets x) (f : Factors x) : Prop :=
  ∃ Ω : Bool → Unitary x.H x.H,
    (∀ out v, Ω out v = waveMap x out v ∧
      Tendsto (fun t => x.wait (-t) (x.F.free t v)) (times out) (𝓝 (Ω out v)) ∧
      (∀ y, Ω out (freeTranslation x y v) = x.C.V y (Ω out v)) ∧
      (∀ A, Ω out (x.F.boost A v) = x.Q.boosts A (Ω out v))) ∧
    (∀ out g, Amplitude g → Ω out (p.single g) = f.particle (p.single g)) ∧
    ∀ v, (Ω true).symm (Ω false v) = collision x 1 v

def ExpDomain (x : Realized c) (u : x.H.E) :=
  (∃ D, boundedEnergy x D u) ∧
    ∀ θ > (0 : ℝ), u ∈ (x.F.number.mult fun z => ↑(Real.exp (θ*z))).domain

def Cluster (x : Realized c) : Prop :=
  ∀ k (u : Fin k → x.H.E), (∀ j, ExpDomain x (u j)) →
    ∀ y : ℕ → Fin k → Four, (∀ i j, i ≠ j → Tendsto (fun m =>
      let p := y m i - y m j
      minkowski p p) atTop atTop) →
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ m in atTop,
      ∃ v, BosonProduct x (List.ofFn fun i => freeTranslation x (y m i) (u i)) v ∧
        |‖v‖ - ∏ i, ‖u i‖| < ε ∧ ∀ t, |t| ≤ R → ∃ a,
          BosonProduct x (List.ofFn fun i => freeTranslation x (y m i) (collision x t (u i))) a ∧
          ‖collision x t v - a‖ < ε

variable (m : Ends z)

/-- Operators on a fixed finite matrix with a separable idle can be tested
entrywise uniformly. Both ends are independently quantified here. -/
def FieldWaves : Prop :=
  (∀ n (j : EndKind n) U, PacketCompact c U → ∀ out v (ε : ℝ), 0 < ε →
    ∀ᶠ t in times out, ∀ u ∈ U,
      ‖⟪v, x.wait (-t) (m.column j t u) - waveMap x out (p.inject n u)⟫_ℂ‖ < ε) ∧
  ∀ r s (i : EndKind r) (j : EndKind s) U V, PacketCompact c U → PacketCompact c V →
    ∀ A : Four → ℂ, IsBoundedBorel A → ∀ ε > (0 : ℝ), ∃ M : ℝ, ∀ t ≤ -M, ∀ t' ≥ M,
    ∀ u ∈ U, ∀ v ∈ V,
      ‖⟪m.column j t' v, x.C.charge.bounded A (x.wait (t'-t) (m.column i t u))⟫_ℂ -
        ⟪p.inject s v, x.F.charge.bounded A (collision x 1 (p.inject r u))⟫_ℂ‖ < ε

structure Dates where
  incoming : ℝ
  outgoing : ℝ
  order : incoming < 0 ∧ 0 < outgoing

def Dates.length (t : Dates) := min (-t.incoming) t.outgoing

def tested (i : EndKind r) (j : EndKind s) (u : Sector r) (v : Sector s) :
    Option Dates → ℂ
  | none => ⟪p.inject s v, collision x 1 (p.inject r u)⟫_ℂ
  | some t => ⟪m.column j t.outgoing v,
      x.wait (t.outgoing - t.incoming) (m.column i t.incoming u)⟫_ℂ

def transition (i : EndKind r) (j : EndKind s) (u : Sector r) (v : Sector s)
    (t : Option Dates) :=
  (tested m i j u v t - ⟪p.inject s v,p.inject r u⟫_ℂ) / Complex.I

def testedNorm (i : EndKind n) (u : Sector n) (out : Bool) : Option Dates → ℝ
  | none => ‖p.inject n u‖
  | some t => ‖m.column i (if out then t.outgoing else t.incoming) u‖

def observedProbability (i : EndKind r) (j : EndKind s) (u : Sector r) (v : Sector s)
    (t : Option Dates) :=
  (‖tested m i j u v t‖ / (testedNorm m i u false t * testedNorm m j v true t))^2

def hardError (i : EndKind r) (j : EndKind s) (u : Sector r) (v : Sector s)
    (a : ℝ) (t : Option Dates) : ℝ :=
  ‖transition m i j (rescalePacket a u) (rescalePacket a v) t -
    (a ^ (r+s-2) : ℝ) * bracketTree p u v‖

def HardEstimates : Prop :=
  ∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d →
    ∀ U : Set (Shell r), ∀ V : Set (Shell s), Hard U V →
    (∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ u v, supported U u → supported V v →
      Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v)) (p.measure r s) ∧
      hardError m none none u v a none ≤ B * a ^ d * (1+|Real.log a|)^b *
        normSector (cartesian c u) * normSector (cartesian c v)) ∧
    ∀ F G, SmoothPackets c F U → SmoothPackets c G V →
      ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t : Dates, a ^ (-P) ≤ t.length →
        ∀ u ∈ F, ∀ v ∈ G, ∀ i j, hardError m i j u v a (some t) ≤ B * a ^ d * (1+|Real.log a|)^b

def fastDates (a : ℕ → ℝ) (t : ℕ → Dates) : Prop :=
  Tendsto a atTop (𝓝[>] 0) ∧ Tendsto (fun n => a n * (t n).length) atTop atTop

def FiveLegs : Prop :=
  ∀ U : Set (Shell 2), ∀ V : Set (Shell 3), Hard U V →
    ∀ F G, SmoothPackets c F U → SmoothPackets c G V →
    ∀ a t, fastDates a t → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v ∈ G, ∀ i j,
      hardError m i j u v (a n) (some (t n)) < ε * a n ^ 3 ∧
      hardError m j i v u (a n) (some (t n)) < ε * a n ^ 3 ∧
      bracketTree p v u = conj (bracketTree p u v)

def aroundFive (d η δ : ℝ) (u : Sector 2) (v : Sector 3) : Prop :=
  let k := fiveShape d η
  let a := fun i => (k (.inl i)).2
  let b := fun j => -(k (.inr j)).2
  supported (Metric.closedBall a δ) u ∧ supported (Metric.closedBall b δ) v ∧
    (∀ i (n : ℕ), ContDiff ℝ n fun p => u p i) ∧
    (∀ i (n : ℕ), ContDiff ℝ n fun p => v p i) ∧
    ∃ (A : Shell 2 → ℝ) (B : Shell 3 → ℝ), (∀ p i, u p i = if allScalar i then ↑(A p : ℝ) else 0) ∧
      (∀ q j, v q j = (B q : ℝ) * ∏ l, traceWith (basisMode (q l) (j l)).1
        (fiveScreen η (.inr l)).1) ∧
      (∀ p, 0 ≤ A p) ∧ (∀ q, 0 ≤ B q) ∧ 0 < A a ∧ 0 < B b

def FiveProbability : Prop :=
  ∀ d > (0 : ℝ), ∃ δ > (0 : ℝ),
    let Good := fun u v => aroundFive d (199/10000) δ u v ∧
      ‖p.inject 2 u‖ = 1 ∧ ‖p.inject 3 v‖ = 1
    (∃ u v, Good u v) ∧ ∀ u v, Good u v →
      let C₅ := bracketTree p u v
      0 < C₅ ∧ ∀ a t, fastDates a t → ∀ i j (out : Bool),
        Tendsto (fun n =>
          observedProbability m i j (rescalePacket (a n) u) (rescalePacket (a n) v)
            (if out then some (t n) else none) / (a n)^6) atTop (𝓝 (‖C₅‖^2))

end QG.ScalarModel
