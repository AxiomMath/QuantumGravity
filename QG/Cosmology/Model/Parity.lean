import QG.Cosmology.Model.Locators

/-! Volume VI · Joint occupation eigenspaces and coherent parity recording including
overflow. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

variable {L : ℝ} {H : Hilbert}

def sharp (P : Op H) := IsSelfAdjoint P ∧ P * P = P

structure Partition (H : Hilbert) (ι : Type) where
  proj : ι → Op H
  sharp : ∀ i, DS.sharp (proj i)
  disjoint : ∀ i j, i ≠ j → proj i * proj j = 0
  total : ∀ v, HasSum (fun i => proj i v) v

variable (F : Fock H 1)

/-- The joint Fourier characters determine the complete distribution of each count. -/
def counts (P : Partition H Pattern) (mode : Site → Amp → Amp) : Prop :=
  ∀ j r f, Amplitude f →
    HasSum (fun n => cis (r * n j) • P.proj n (F.expVec f))
      (F.expVec (f + (cis r - 1) • mode j f))

def rotates (R : Unitary H H) (I : Set ℝ) (h : Amp) (r : ℝ) : Prop :=
  ∀ f g, Amplitude f → Amplitude g →
    let u := pairAmp f h
    let v := pairAmp h g
    ⟪F.expVec f, R (F.expVec g)⟫_ℂ =
      Complex.exp (pairAmp f g) + Complex.exp (pairAmp f (g - scalarBand I g)) *
        ((Real.cos r - 1) * (1 + u*v) + Real.sin r * (u-v))

structure Locator (L : ℝ) where
  s : Search
  slots : Slots L
  cubes : Cubes slots
  cells : Partition H Pattern
  flags : Partition H Pattern
  laws : counts F cells cubes.project ∧ counts F flags (fun j => scalarBand (slots.flag j))
  compatible : ∀ i j, Commute (cells.proj i) (flags.proj j)
  mark : Site → Amp
  unit : ∀ j, retained j → Amplitude (mark j) ∧ normAmp (mark j) = 1 ∧
    scalarBand (slots.flag j) (mark j) =ᵐ[volume] mark j
  turn : Site → ℝ → Unitary H H
  rotation : ∀ j, retained j → ∀ r, rotates F (turn j r) (slots.flag j) (mark j) r
  product : ℝ → Unitary H H
  record : ∀ t n v, product t (cells.proj n v) =
    (marks n).toList.foldl (fun w j => turn j (s.angle L t n j) w) (cells.proj n v)

def highBand (w : ℝ) (f : Amp) : Prop :=
  Amplitude f ∧ ∀ᵐ k ∂volume, ‖k‖ < w → f k = 0

def labelUnitary (U : Amp → Amp) :=
  (∀ f, Amplitude f → Amplitude (U f)) ∧
  (∀ f g, Amplitude f → Amplitude g → pairAmp (U f) (U g) = pairAmp f g) ∧
  ∀ g, Amplitude g → ∃ f, Amplitude f ∧ U f =ᵐ[volume] g

def second (U : Amp → Amp) (R : Unitary H H) :=
  ∀ f, Amplitude f → R (F.expVec f) = F.expVec (U f)

def translate (y : Space3) (f : Amp) : Amp := fun k => cis (-⟪k,y⟫_ℝ) • f k

def additive (w : Space3 → Component → ℝ) (D : Spectrum H) :=
  ∀ B, MeasurableSet B → ∀ n v, ∀ᵐ k ∂volume, ∀ i,
    F.wave n (D.P B v) k i =
      if (∑ j, w (k j) (i j)) ∈ B then F.wave n v k i else 0

def bottom (A : Spectrum H) (b : ℝ) :=
  A.P (Set.Iio b) = 0 ∧ ∀ r > 0, A.P (Set.Iio (b+r)) ≠ 0

end DS

end QG.ScalarModel
