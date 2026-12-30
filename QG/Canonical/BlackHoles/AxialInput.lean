import QG.ScalarModel.BlackHoles.Axial
import QG.Canonical.BlackHoles.MassClock

/-! Volume IV · The occupied preparation uses one radial profile across the five odd
quadrupoles. The entrance comparison uses the same fitted Hamiltonian and native bandwidths
as the regular trajectory of each pulse. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology Classical

namespace QG.Canonical.BH.AxialInput

open ScalarModel ScalarModel.BH ScalarModel.Null

def harmonic (H : Harmonics) (l : ℕ) (j : Fin (2*l+1)) (hl : 2 ≤ l)
    (f : ℝ → ℂ) : Amp := fun k a =>
  let A := tensorHarmonic H ⟨.odd,l,j,fun _ => hl⟩ (‖k‖⁻¹ • k)
  Sum.elim (fun ij => f ‖k‖ * (A ij.1 ij.2 : ℂ)) (fun _ => 0) a

/-- There is a single radial function for the five standard Q modes. The
standard P modes use the complex structure already required by Columns. -/
def Standard (H : Harmonics) (S : Frame5) : Prop :=
  ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Set.Ioo (1 : ℝ) 2 ∧
    ∀ j, S j false =ᵐ[volume] harmonic H 2 j le_rfl f

theorem Standard.tensor {H : Harmonics} {S : Frame5} (h : Standard H S) (j : Fin 5) :
    TensorOnly (S j false) := by
  obtain ⟨f, _, _, hj⟩ := h
  filter_upwards [hj j] with k hk
  rw [hk]
  rfl

theorem Standard.outside {H : Harmonics} {S : Frame5} (h : Standard H S) (j : Fin 5) :
    ∀ᵐ k ∂volume, ‖k‖ ∉ Set.Ioo (1 : ℝ) 2 → S j false k = 0 := by
  obtain ⟨f, _, hf, hj⟩ := h
  filter_upwards [hj j] with k hk hout
  have hzero : f ‖k‖ = 0 := by
    by_contra hn
    exact hout (hf (subset_tsupport f hn))
  rw [hk]
  funext a
  cases a <;> simp [harmonic, hzero]

def annularAxial (H : Harmonics) : Set Amp :=
  {a | ∃ l, ∃ j : Fin (2*l+1), ∃ hl : 2 ≤ l, ∃ f : ℝ → ℂ,
    ContDiff ℝ ∞ f ∧ (∃ u v : ℝ, 0 < u ∧ tsupport f ⊆ Set.Ioo u v) ∧
      a = harmonic H l j hl f}

def axial (H : Harmonics) (a : Amp) : Prop :=
  ∃ u : ℕ → Amp, (∀ n, u n ∈ Submodule.span ℂ (annularAxial H)) ∧ L2Limit atTop u a

def complement (H : Harmonics) (b : Amp) : Prop :=
  Amplitude b ∧ ∀ a, axial H a → pairAmp a b = 0

/-- Ordinary Fock parity flips the axial part of a coherent amplitude and
fixes its orthogonal complement. The signed launch test is on the actual
three columns after applying the physical identification and load. -/
structure Parity {c : Constants} (x : Realized c) (H : Harmonics) where
  flip : Unitary x.H x.H
  decomposition : ∀ f, Amplitude f → ∃ a b, axial H a ∧ complement H b ∧ f =ᵐ[volume] a + b
  coherent : ∀ a b, axial H a → complement H b →
    flip (x.F.expVec (a+b)) = x.F.expVec (-a+b)

def Parity.launch {c : Constants} {x : Realized c} {H : Harmonics}
    (P : Parity x H) (change : Unitary x.H x.H) (enter : Iso Letters x.H) : Prop :=
  (∀ v, P.flip (change v) = change (P.flip v)) ∧
  P.flip (ordinary x (enter (ket 0))) = ordinary x (enter (ket 0)) ∧
  ∀ j : Fin 2, P.flip (ordinary x (enter (ket j.succ))) = -ordinary x (enter (ket j.succ))

variable {J : ℝ} {a : Pair J} {s : Schedule}

def slabEnd (a : Pair J) (i : Bool) : ℝ :=
  let e := (a.ref i).evolution
  e.launch (3/2) - e.launch 8

/-- Extrema are taken on the two classical slabs in set units,
before fitting and before choosing a dyadic frame. -/
def slabEnergies (a : Pair J) : Set ℝ :=
  {e | ∃ i, ∃ t ∈ Set.Icc 0 (slabEnd a i),
    let A := (a.ref i).evolution
    e = e₀ (A.y (A.launch 8 + t))}

def regularIndices (a : Pair J) (R : ℝ) : Set ℕ :=
  {j | r j/R ∈ Set.Icc (sInf (slabEnergies a)/3) (3*sSup (slabEnergies a))}

def lowPass (b : ℝ) (z : Amp) : Amp :=
  fun k => if ‖k‖ ≤ b then z k else 0

/-- The flat term uses the native smooth taper of width b_j. The correction
depends on data through 2 b_j on the actual fitted slab. These are native
amplitude frequencies. The b_j² cutoff is in RegularEnergy.Windows.low. -/
structure NativeBands (P : FittedPath s a) (first : ℝ) where
  taper : ℝ → ℝ
  smooth : ContDiff ℝ ∞ taper
  edges : (∀ t, t ≤ 1/2 → taper t = 1) ∧ (∀ t, 1 ≤ t → taper t = 0)
  correction : ℕ → Amp → ℝ
  extrema : IsLeast (slabEnergies a) (sInf (slabEnergies a)) ∧
    IsGreatest (slabEnergies a) (sSup (slabEnergies a)) ∧ 0 < sInf (slabEnergies a)
  minimum : ∀ R, first ≤ R →
    IsLeast (s.band '' regularIndices a R) (sInf (s.band '' regularIndices a R))
  covers : ∀ i R, first ≤ R → ∀ t ∈ Set.Icc 0 (slabEnd a i), ∀ j,
    s.χ j (R*e₀ (P.z i R t)) ≠ 0 → j ∈ regularIndices a R
  regularFloor : ∀ R, first ≤ R → ∀ j, j ∈ regularIndices a R → s.floor ≤ j
  uses : ∀ i R, first ≤ R → ∀ t ∈ Set.Icc 0 (slabEnd a i), ∀ j,
    s.floor ≤ j → j ∈ regularIndices a R → ∀ v w, Amplitude v → Amplitude w →
    ∀ᶠ u : ℝ × ℝ in 𝓝 0,
      let z := native R j (P.z i R t) + u.1 • v + u.2 • w
      P.symbols.energy j z =
        normAmp (toEnergy units (weightedAmp z (fun k => taper (‖k‖/s.band j))))^2 +
        correction j (lowPass (2*s.band j) z)

/-- Weak Hamiltonian equation for the two-sided tangent, differentiated
from the same fitted symbol used by FittedPath on the actual slab. -/
def Along (P : FittedPath s a) (i : Bool) (R : ℝ) (S : ℝ → Tangent) : Prop :=
  (∀ v, Amplitude v → (S 0).direct v =ᵐ[volume] v) ∧
  ∀ t ∈ Set.Icc 0 (slabEnd a i), ∀ v, Annular v → ∀ w, Annular w →
    let h := (S t).direct v
    let F := fun u : ℝ × ℝ => fitted s P.symbols R
      (P.z i R t + u.1 • toEnergy units h + u.2 • toEnergy units w)
    ContDiffAt ℝ 2 F 0 ∧
      HasDerivWithinAt (fun u => 2 * (pairAmp ((S u).direct v) w).im)
        (iteratedFDeriv ℝ 2 F 0 ![(1,0),(0,1)]) (Set.Icc 0 (slabEnd a i)) t

def synthesis (A : Frame5) (q : Fin 5 → Bool → ℝ) : Amp :=
  ∑ j, ∑ p, q j p • A j p

def transport (S : Tangent) (E₀ E₁ : Frame5) (ε : ℝ) : Prop :=
  canonical E₀ ∧ canonical E₁ ∧ ∀ q : Fin 5 → Bool → ℝ, (∑ j, ∑ p, q j p ^ 2) ≤ 1 →
    normAmp (S.direct (synthesis E₀ q) - synthesis E₁ q) +
      normAmp (S.inverse (synthesis E₁ q) - synthesis E₀ q) ≤ ε

end QG.Canonical.BH.AxialInput
