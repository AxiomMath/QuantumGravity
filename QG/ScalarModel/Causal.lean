import QG.ScalarModel.StressSource

/-! Volume II · Full-lift Ward tests, finite dependence and the signed Peierls bracket. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Matrix.Norms.Frobenius
variable {c : Constants} {x : Realized c}

def metricPair (g : Tensor) (v w : Four) : ℝ :=
  ∑ i, ∑ j, g i j * at4 v i * at4 w j

/-- Transitive closure of future causal pieces, within the given strip. -/
def causalPiece (g : Metric4) (I : Set ℝ) (p q : Four) : Prop :=
  ∃ f : ℝ → Four, f 0 = p ∧ f 1 = q ∧ ContDiff ℝ 1 f ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (f t).1 ∈ I ∧ 0 ≤ (deriv f t).1 ∧
      metricPair (g (f t)) (deriv f t) (deriv f t) ≤ 0

def Reaches (g : Metric4) (I : Set ℝ) := Relation.ReflTransGen (causalPiece g I)

def development (g : Metric4) (I : Set ℝ) (t : ℝ) (O : Set Space3) : Set Four :=
  {p | p.1 ∈ I ∧ ∀ r, Reaches g I (t,r) p ∨ Reaches g I p (t,r) → r ∈ O}

def Cauchy (c : Constants) (a : Aux) (y : Amp) (r : Space3) :=
  (spatialMetric c y a r, spatialMomentum c y a r, position y sc r, velocity y sc r)

def Identified (g h : Metric4) (φ ψ : Function4) (A B : Set Four)
    (t : ℝ) (O : Set Space3) : Prop :=
  ∃ F G : Four → Four, Set.MapsTo F A B ∧ Set.MapsTo G B A ∧ Set.LeftInvOn G F A ∧
    Set.LeftInvOn F G B ∧ (∀ r ∈ O, F (t,r) = (t,r)) ∧
    (∀ n : ℕ, ContDiffOn ℝ n F A ∧ ContDiffOn ℝ n G B) ∧ ∀ p ∈ A,
      φ p = ψ (F p) ∧ ∀ u v, metricPair (g p) u v =
        metricPair (h (F p)) (fderiv ℝ F p u) (fderiv ℝ F p v)

def FiniteDependence (e : Background x) : Prop :=
  ∀ d d' i j, Regular e d → Regular e d' → i < d.length → j < d'.length →
    ∀ t ∈ interior d i ∩ interior d' j, ∀ O, IsOpen O →
    (∀ r ∈ O, let A := fun y => Cauchy c (e.lift y) y r
              A (segment e d i t) = A (segment e d' j t)) →
    let I := interior d i ∩ interior d' j
    let g := waitMetric e d i
    let h := waitMetric e d' j
    Identified g h (waitScalar e d i) (waitScalar e d' j)
      (development g I t O) (development h I t O) t O

abbrev Source := Metric4 × Function4
def locus (J : Source) := tsupport J.1 ∪ tsupport J.2

def CompleteSource (g : Metric4) (φ : Function4) (I : Set ℝ) (J : Source) : Prop :=
  MetricSource J.1 ∧ HasCompactSupport J.2 ∧ (∀ n : ℕ, ContDiff ℝ n J.2) ∧
    Prod.fst '' locus J ⊆ I ∧ ∀ p, p.1 ∈ I → ∀ j,
      2 * (∑ i, (d4 (fun z => J.1 z i j) i p + ∑ r,
        (connection g p i i r * J.1 p r j + connection g p j i r * J.1 p i r))) =
      J.2 p * ∑ i, (g p)⁻¹ j i * d4 φ i p

def sourcePair (g : Metric4) (J v : Source) :=
  ∫ p, (contract (J.1 p) (v.1 p) + J.2 p * v.2 p) * massElement (g p)

def Green (c : Constants) (g : Metric4) (φ : Function4) (I : Set ℝ)
    (K v : Source) (retarded : Bool) : Prop :=
  (∀ n : ℕ, ContDiffOn ℝ n v.1 (Prod.fst ⁻¹' I) ∧ ContDiffOn ℝ n v.2 (Prod.fst ⁻¹' I)) ∧
  ∀ p : Four, p.1 ∈ I →
    (v.1 p).IsSymm ∧
    HasDerivAt (fun t : ℝ => fieldEq c (g + t • v.1) (φ + t • v.2) p) (K.1 p,K.2 p) 0 ∧
    ((v.1 p,v.2 p) ≠ 0 → ∃ q ∈ locus K, if retarded then Reaches g I q p else Reaches g I p q)

def SliceDual (e : Background x) (d : History) (i : ℕ) (J : Source) (f : ℝ → Amp) : Prop :=
  ∀ t ∈ interior d i, Amplitude (f t) ∧
    ∀ z, let y := segment e d i t
         let g := fun u => liftMetric c u (e.lift u)
         HasDerivAt (fun a : ℝ => ∫ r,
           let v := y + a • energyData c z
           (contract (J.1 (t,r)) (g v r) + J.2 (t,r) * position v sc r) *
             massElement (g y r))
           (2 * c.hbar * (pairAmp (amplitude c.hbar z) (f t)).im) 0

structure Partition (I : Set ℝ) where
  n : ℕ
  edge : ℕ → ℝ
  node : Fin n → ℝ
  ends : edge 0 = sInf I ∧ edge n = sSup I
  ordered : ∀ j : Fin n, node j ∈ Set.Ioo (edge j) (edge (j.val+1))

def Partition.width {I : Set ℝ} (P : Partition I) (j : Fin P.n) := P.edge (j.val+1) - P.edge j

def Partition.mesh {I : Set ℝ} (P : Partition I) := ⨆ j, P.width j

def Approximates {I : Set ℝ} (P : Partition I) (f : ℝ → Amp) (a : ℕ → Fin P.n → Amp) :=
  ∀ j, (∀ n, Annular (a n j)) ∧ L2Limit atTop (fun n => a n j) (f (P.node j))

variable (w : Field x) (e : Background x)

def palindrome (d : History) (i : ℕ) (L : ℝ) (P : Partition (interior d i))
    (a : Fin P.n → Amp) : Op x.H :=
  let l := List.ofFn fun j =>
    returned w L (atDate d i (P.node j)) (dilate L ((P.width j / 2) • a j))
  l.prod * l.reverse.prod

def bracketError (d : History) (i : ℕ) (L : ℝ) (P : Partition (interior d i))
    (a b : Fin P.n → Amp) (p : ℝ) : Op x.H :=
  let B := palindrome w d i L P
  B a * B b * B (-a) * B (-b) - cis (-p / c.hbar) • (1 : Op x.H)

def incidentWord (L : ℝ) (s : List (History × Amp)) : x.H.E :=
  (s.map (fluctuation w L)).prod x.o

def ReachableTest {R : Type} (d : History) (L M : ℝ)
    (W : List (List (History × Amp))) (v : Idle x.H R) : Prop :=
  ‖v‖ = 1 ∧ (∀ s ∈ W, ∀ a ∈ s, Mark d a.1 ∧ Probe c a.2) ∧
    ∃ u : Fin W.length → ↥(lp (fun _ : R => ℂ) 2), (∑ i, ‖u i‖) ≤ M ∧
      ∀ j, v j = ∑ i, (u i j) • incidentWord w L W[i]

def PhaseTest (d : History) (i : ℕ) (f g : ℝ → Amp) (p : ℝ) : Prop :=
  ∀ (M : ℝ) W (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ P : Partition (interior d i), P.mesh < δ →
    ∀ a b, Approximates P f a → Approximates P g b →
    ∀ᶠ n in atTop, ∀ᶠ L in atTop,
      let T := bracketError w d i L P (a n) (b n) p
      ‖T x.o‖ < ε ∧ ∀ (R : Type) [Countable R] (v : Idle x.H R),
        ReachableTest w d L M W v →
        (∑' j, ENNReal.ofReal (‖T (v j)‖ ^ 2)) < ENNReal.ofReal (ε ^ 2)

def CausalPhase : Prop :=
  FiniteDependence e ∧ ∀ d, Regular e d → ∀ i, i < d.length →
    let g := waitMetric e d i
    let φ := waitScalar e d i
    let I := interior d i
    ∀ J K, CompleteSource g φ I J → CompleteSource g φ I K →
      ∃ f h r a, SliceDual e d i J f ∧ SliceDual e d i K h ∧
        Green c g φ I K r true ∧ Green c g φ I K a false ∧
        PhaseTest w d i f h (sourcePair g J (r - a)) ∧
        ((∀ p ∈ locus J, ∀ q ∈ locus K, ¬ Reaches g I p q ∧ ¬ Reaches g I q p) →
          sourcePair g J (r - a) = 0)

def EinsteinLimit (S : History → Tangent) : Prop :=
  Trajectories w e S ∧ RelativeEnergy w ∧ Response w e ∧
    (∃ b, XBasis b) ∧ (∀ b, Reconstruction w e b ∧ StressTest w e b) ∧ CausalPhase w e

end QG.ScalarModel
