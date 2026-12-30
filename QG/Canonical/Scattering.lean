import QG.Canonical.PairFit

/-! Theorem 5 · The exchanged Gram-normalized probability is the refinement in
`sp:II:probability`. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexOrder ComplexConjugate Classical
namespace QG.Canonical
open ScalarModel

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
variable {p : Packets x} {z : Residues p f w}

def ScalarPair (u : Sector 2) : Prop :=
  ∀ k i, ¬allScalar i → u k i = 0

def TensorTriple (v : Sector 3) : Prop :=
  ∀ k i, (∃ a, i a = sc) → v k i = 0

def FiveLegs (m : Ends z) : Prop :=
  ∀ U : Set (Shell 2), ∀ V : Set (Shell 3), Hard U V →
    ∀ F G, SmoothPackets c F U → SmoothPackets c G V →
    (∀ u ∈ F, ScalarPair u) → (∀ v ∈ G, TensorTriple v) →
    ∀ a t, fastDates a t → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v ∈ G, ∀ i j,
      hardError m i j u v (a n) (some (t n)) < ε * a n ^ 3 ∧
      hardError m j i v u (a n) (some (t n)) < ε * a n ^ 3 ∧
      bracketTree p v u = conj (bracketTree p u v)

theorem restrictFast {m : Ends z} (h : ScalarModel.FiveLegs m) : FiveLegs m :=
  fun U V hard F G hf hg _ _ => h U V hard F G hf hg

/-- Use the same radii, packets, independent dates and positive coefficient
in both directions. The first argument always uses the incoming date. -/
def BothProbabilities (m : Ends z) : Prop :=
  ∀ d > (0 : ℝ), ∃ δ > (0 : ℝ),
    let Good := fun u v => aroundFive d (199/10000) δ u v ∧
      ‖p.inject 2 u‖ = 1 ∧ ‖p.inject 3 v‖ = 1
    (∃ u v, Good u v) ∧ ∀ u v, Good u v →
      let C₅ := bracketTree p u v
      0 < C₅ ∧ ∀ a t, fastDates a t → ∀ i j (dated : Bool),
        let date := fun n => if dated then some (t n) else none
        Tendsto (fun n =>
          observedProbability m i j (rescalePacket (a n) u) (rescalePacket (a n) v)
            (date n) / (a n)^6) atTop (𝓝 (‖C₅‖^2)) ∧
        Tendsto (fun n =>
          observedProbability m j i (rescalePacket (a n) v) (rescalePacket (a n) u)
            (date n) / (a n)^6) atTop (𝓝 (‖C₅‖^2))

theorem forwardProbability {m : Ends z} (h : BothProbabilities m) : FiveProbability m := by
  intro d hd
  obtain ⟨δ, hδ, existsGood, both⟩ := h d hd
  refine ⟨δ, hδ, existsGood, ?_⟩
  intro u v hgood
  exact ⟨(both u v hgood).1, fun a t ht i j dated => ((both u v hgood).2 a t ht i j dated).1⟩

/-- Window of originalMark before multiplication by the tree or the soft difference. -/
def originalWindow (A : CollisionData) (c : Constants) (k : Shell 2) (l : Shell 3)
    (a : Fin 3) : ℝ :=
  let P := total k
  let m := invariantMass P
  let t := m / c.mass
  let n := unitDirection (rest P (nullVec (k 0))).2
  let B := rest P (P - nullVec (l a))
  let n' := unitDirection (rest B (rest P (nullVec (l (a+1))))).2
  let ρ := -minkowski P (nullVec (l a)) / m^2
  A.ceiling t * A.χ ((1-⟪n,n'⟫_ℝ^2)*(1+|Real.log t|)) * A.ratio t ρ

abbrev FiveShell := {u : Shell 2 × Shell 3 //
  total u.1 = total u.2 ∧ 0 < invariantMass (total u.1)}

def marks (A : CollisionData) (c : Constants) (a : Fin 3) : Set FiveShell :=
  tsupport (fun u : FiveShell => originalWindow A c u.val.1 u.val.2 a) ∪
  tsupport (fun u : FiveShell => markedWindow A c u.val.1 u.val.2 a)

def WindowSeparation (A : CollisionData) (c : Constants) : Prop :=
  (∀ a, Disjoint (marks A c a)
    (tsupport (fun u : FiveShell => ordinaryWindow A c u.val.1 u.val.2))) ∧
  Pairwise (fun a b => Disjoint (marks A c a) (marks A c b)) ∧
  ∃ t ∈ Set.Ioo (0 : ℝ) 1, (∀ s ≥ t, A.adjust s = 0) ∧
    ∀ m > (0 : ℝ), c.vertex * m ≤ max (A.R 5) A.Rs → c.G * m^2 / c.hbar < t

/-- Both formulations use the pole, waves and uniform loss on the very
same auxiliary fit. The book also tests the exchanged probability. -/
def ScatteringWith (book : Bool) (w : Field x) (f : Factors x) : Prop :=
  Recoil c ∧ PoleCorrelation w ∧ Cluster x ∧
  ∃ (A : CollisionData) (p : Packets x) (z : Residues p f w) (m : Ends z),
    GeneratorLaw p A true ∧ Ceilings p A ∧ WindowSeparation A c ∧ DeflectionLaw p A ∧
    MixedEscape p ∧ Subleading p A ∧ CompleteWaves p f ∧ FieldWaves m ∧
    HardEstimates m ∧ FiveLegs m ∧ (if book then BothProbabilities m else FiveProbability m) ∧
    SoftColumns m ∧ BookPair c A

abbrev Scattering (w : Field x) (f : Factors x) := ScatteringWith false w f

theorem bookScattering {w : Field x} {f : Factors x}
    (h : ScatteringWith true w f) : Scattering w f := by
  obtain ⟨r, pole, cl, A, p, z, m, gen, ceil, sep, defl, escape, sub, complete,
    field, hard, fast, both, soft, pair⟩ := h
  exact ⟨r, pole, cl, A, p, z, m, gen, ceil, sep, defl, escape, sub, complete,
    field, hard, fast, forwardProbability both, soft, pair⟩

end QG.Canonical
