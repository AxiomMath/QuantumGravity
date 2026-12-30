import QG.ScalarModel.BlackHoles.FreshWrite

/-! Volumes IV and V · Recentring, four conversions with their complement and the phase in
the hard energy measurement. -/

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

def spinFrame (Q : Mat3) := Q.transpose*Q = 1 ∧ Q.det = 1
def uniformFrames (μ : Measure Mat3) :=
  IsProbabilityMeasure μ ∧ (∀ᵐ Q ∂μ, spinFrame Q) ∧ ∀ Q, spinFrame Q →
    μ.map (fun A => Q*A) = μ

def median {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℝ) (m : ℝ) :=
  2*(I.filter fun i => v i ≤ m).card ≥ I.card ∧
  2*(I.filter fun i => m ≤ v i).card ≥ I.card

def centreSample {n : ℕ} (a : Spins n) (heads : Fin n → Bool) (p : Shell n)
    (Q : Mat3) (X : Space3) :=
  let I := Finset.univ.filter fun i => a i = sc ∧ heads i
  let T := if I = ∅ then Finset.univ else I
  ∀ j, median T (fun i => Q.mulVec (p i) j) (Q.mulVec X j)

def inputBand (e : ℝ) (j : Fin 4) : Set ℝ :=
  Set.Ioo (e+e/4*j.val) (e+e/4*(j.val+1:ℝ))

def annulusEmpty (x : Realized c) (e : ℝ) (v : x.H.E) :=
  ∀ n, ∀ᵐ k ∂volume, (∃ j : Fin n, frequency c (k j) ∈ Set.Ioo e (2*e)) →
    x.F.wave n v k = 0

def convert (c : Constants) (e : ℝ) (X : Space3) (j : Fin 4) (f : Amp) : Amp :=
  fun k i =>
    let n := ‖k‖⁻¹ • k
    let g := fun h : ℝ => h / c.length^(3/2:ℝ) * f ((h/c.length) • n) i
    conversion e j X n g ‖k‖ / ‖k‖

structure FourCurrents (x : Realized c) (e : ℝ) (X : Space3) where
  ports : Hilbert
  output : Fin 4 → Channel ports x.H
  unused : Channel ports x.H
  analyse : Iso x.H ports
  complete : generated ((⋃ j, Set.range (output j).pull) ∪ Set.range unused.pull) = Set.univ
  retain : ∀ j, commutes (Set.range (output j).pull) (Set.range unused.pull) ∧
    ∀ k, j ≠ k → commutes (Set.range (output j).pull) (Set.range (output k).pull)
  vacuum : ∀ j A, ev (analyse x.o) ((output j).pull A) = ev x.o A
  labelled : ∀ f, Amplitude f → ∀ v,
    let keep := fun k => if frequency c k ∈ Set.Ioo e (2*e) then 0 else f k
    analyse (x.F.D f v) =
      (List.ofFn (fun j => (output j).pull (unitaryOp (x.F.D (convert c e X j f))))).prod
        (unused.pull (unitaryOp (x.F.D keep)) (analyse v))

def momentumBand (c : Constants) (R : ℝ) {n : ℕ} (k : Shell n) :=
  ∑ i, if outerBand R (frequency c (k i)) then c.length • k i else 0

def freePhase (x : Realized c) (R u : ℝ) (X : Space3) (v y : x.H.E) :=
  ∀ n, ∀ᵐ k ∂volume, ∀ j, x.F.wave n y k j =
    cis (-(⟪X,momentumBand c R k⟫_ℝ+u*sectorCharge c R 0 false n k j)) * x.F.wave n v k j

def hardTransform {H : Hilbert} (g : ℝ → ℝ) (u : ℝ → H.E) (v D : ℝ) :=
  (Real.sqrt (2*Real.pi))⁻¹ • ∫ t, (g (t-v)*cis (-D*(t-v))) • u t

def packetWidth (g : ℝ → ℝ) (j : ℕ) :=
  (∀ n : ℕ, ContDiff ℝ n g) ∧ tsupport g ⊆ Metric.ball 0 (Real.sqrt (r j)) ∧
    (∫ v, g v^2) = 1

def parallelPhase {H : Hilbert} (Φ : ℝ → H.E) :=
  ∀ u, ‖Φ u‖ = 1 ∧ DifferentiableAt ℝ Φ u ∧ ⟪Φ u,deriv Φ u⟫_ℂ = 0

structure Recoil (x : Realized c) (R : ℝ) (l : Tag) where
  Φ : ℝ → x.H.E
  gauge : parallelPhase Φ
  Y : ℝ → x.H.E
  free : ∀ u, freePhase x R u (centre l) (Φ u) (Y u)
  g : ℝ → ℝ
  width : packetWidth g l.1
  launch : (ℝ → ℂ) → ℝ → ℝ → x.H.E
  fourier : ∀ p, MemLp p 2 volume → ∀ a q, launch p a q =
    hardTransform (H := x.H) g (fun u => p u • Y u) a q

def promptShape (f : Wave) := positiveBand f ∧ ∫ k, k*‖f k‖^2 = (1:ℝ)

def promptWave (l : Tag) (f : Wave) (H : Harmonics) :=
  (Real.sqrt (M l*total l*prompt l)) • mode H monopole f

end BH
end QG.ScalarModel
