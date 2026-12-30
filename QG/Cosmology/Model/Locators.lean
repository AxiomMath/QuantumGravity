import QG.Cosmology.Model.PlanarFlow

/-! Volume VI · Cubes and location. Coherent two-threshold search in the transported frame.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

abbrev Site := (Axis → ℤ) × Bool
abbrev Pattern := Site →₀ ℕ
def retained (j : Site) : Prop := 3 < ‖j.1‖
def centre (L : ℝ) (j : Site) : Space3 :=
  WithLp.toLp 2 fun i => K L ^ (1.25 : ℝ) * (j.1 i : ℝ)

def cube (L : ℝ) (j : Site) (y : Space3) : Prop :=
  ∀ i, (y - centre L j) i / K L ^ (1.25 : ℝ) ∈ Set.Ico (-1/2) (1/2)
def species (b : Component) : Bool := decide (b = sc)
def count (n : Pattern) (b : Bool) := ∑ i ∈ n.support, if i.2 = b then n i else 0
def marks (n : Pattern) := n.support.filter retained
def sites (L : ℝ) (n : Pattern) : Finset Space3 :=
  let odd := (marks n).filter fun i => Odd (n i)
  if odd.card > 10000 ∨ (∑ i ∈ n.support, n i) > 1000000 then {0}
  else insert 0 (odd.image (centre L))

structure Search where
  c : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  cutoff : ℝ → ℝ
  steps : Step 1 2 c ∧ Step 10000 20000 (1-u) ∧ Step 3 4 (1-v) ∧
    (∀ j : ℕ, ContDiff ℝ j cutoff) ∧ (∀ᶠ r in 𝓝 0, cutoff r = 1) ∧
    ∀ r, 1 ≤ |r| → cutoff r = 0

def Search.angle (s : Search) (L t : ℝ) (n : Pattern) (j : Site) : ℝ :=
  let hot := fun b => s.c (count n b / L ^ (0.9702 : ℝ))
  let both := 1 - (1-hot true) * (1-hot false)
  let faint := fun i => s.c (n i / K L ^ (1.8 : ℝ))
  let strong := fun i => n i / L ^ (0.955 : ℝ)
  let radius := K L ^ (1/16 : ℝ)
  let near := (marks n).filter fun i => ‖i.1 - j.1‖ ≤ radius
  let shield := if ‖j.1‖ ≤ radius then 0 else ∏ i ∈ near, s.v (strong i)
  let bright := s.c (strong j)
  s.cutoff (L ^ 8 * (t - start)) * (Real.pi/2) *
    (bright + (1-bright) * both * s.u (∑ i ∈ marks n, faint i) * shield * faint j)

def reserve (L : ℝ) := Set.Ioo (K L ^ 2) (K L ^ 2 * (1 + Real.exp (-L^2)))
def searchBand (L : ℝ) := Set.Icc (K L ^ (-1/16 : ℝ)) (K L ^ (1/16 : ℝ))
def restrictTo (I : Set ℝ) (f : Amp) : Amp := fun k => if ‖k‖ ∈ I then f k else 0
def scalarBand (I : Set ℝ) (f : Amp) : Amp :=
  fun k b => if b = sc ∧ ‖k‖ ∈ I then f k b else 0

structure Slots (L : ℝ) where
  completion : Set ℝ
  flag : Site → Set ℝ
  within : MeasurableSet completion ∧ 0 < volume completion ∧ completion ⊆ reserve L
  pieces : ∀ j, retained j →
    (∃ r s, r < s ∧ flag j = Set.Ioo r s) ∧ flag j ⊆ reserve L ∧
    Disjoint completion (flag j) ∧ ∀ i, retained i → i ≠ j → Disjoint (flag i) (flag j)
  unmarked : ∀ j, ¬retained j → flag j = ∅

def rawSymmetric (g : Amp) :=
  (∀ b, MemLp (fun k => g k b) 2 volume) ∧ ∀ᵐ k ∂volume, ∀ i j, g k (tt i j) = g k (tt j i)

def inverseFourier (f : Amp) : Amp := fun y b =>
  ((2 * Real.pi) ^ (-1.5 : ℝ) : ℝ) * ∫ k, cis ⟪k,y⟫_ℝ * f k b

def Ortho (P : Amp → Amp) : Prop :=
  (∀ f, Amplitude f → Amplitude (P f) ∧ P (P f) =ᵐ[volume] P f) ∧
  ∀ f g, Amplitude f → Amplitude g → pairAmp (P f) g = pairAmp f (P g)

variable {L : ℝ}

structure Cubes (z : Slots L) where
  χ : ℝ → ℝ
  cosine : ℝ → ℝ
  stops : (∀ j : ℕ, ContDiff ℝ j χ ∧ ContDiff ℝ j cosine) ∧
    (∀ r, χ r ^ 2 + cosine r ^ 2 = 1 ∧ 0 ≤ cosine r) ∧
    tsupport χ ⊆ _root_.interior (searchBand L) ∧
    ∀ r ∈ Set.Icc (2*K L ^ (-1/16 : ℝ)) (K L ^ (1/16 : ℝ)/2), χ r = 1
  spatial : Amp → Amp
  partner : Amp → Amp
  band : ∀ f, Amplitude f → f =ᵐ[volume] restrictTo (searchBand L) f →
    spatial f =ᵐ[volume] inverseFourier (weightedAmp f (fun k => χ ‖k‖)) ∧
    partner f =ᵐ[volume] weightedAmp f (fun k => cosine ‖k‖)
  unitary : ∀ f g, Amplitude f → Amplitude g →
    rawSymmetric (spatial f) ∧ Amplitude (partner f) ∧
    restrictTo (searchBand L) (partner f) =ᵐ[volume] partner f ∧
    pairAmp (spatial f) (spatial g) + pairAmp (partner f) (partner g) =
      pairAmp (restrictTo (searchBand L) f + scalarBand z.completion f) g
  full : ∀ f g, rawSymmetric f → Amplitude g → restrictTo (searchBand L) g =ᵐ[volume] g →
    ∃ h, Amplitude h ∧ spatial h =ᵐ[volume] f ∧ partner h =ᵐ[volume] g
  project : Site → Amp → Amp
  orthogonal : ∀ j, Ortho (project j) ∧ ∀ f g, Amplitude f → Amplitude g →
    pairAmp (project j f) g = pairAmp
      (fun y b => if cube L j y ∧ species b = j.2 then spatial f y b else 0) (spatial g)

end DS

end QG.ScalarModel
